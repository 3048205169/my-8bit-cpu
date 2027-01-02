#!/usr/bin/env python3
"""Digital v0.31 的 CPU 顶层选测工具。需要 Python 3.9+ 和 Java。

在 Digital 项目根目录执行，测试前先在 Digital 里保存电路。
  py run_cpu_tests.py --list
  py run_cpu_tests.py CPU_SRL_SRA26
  py run_cpu_tests.py --fast CPU_SUB26 CPU_SRL_SRA26
  py run_cpu_tests.py --fast --all
  py run_cpu_tests.py --all

所有测试都来自已保存的 components/CPU_32bit.dig。选中的测试即使在 GUI
中禁用也会在临时副本中启用。--all 包含所有 CPU 顶层用例。
--fast 会在临时目录内将 register_32bit.dig 的内部换成 Digital Register。
快速模式跳过自制寄存器内部，适合日常功能调试。原版用于最终回归。
本工具不修改源电路、Git 暂存区或远程仓库。仅对自己信任的项目运行。
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import xml.etree.ElementTree as ET
from collections import Counter

TOP = Path("CPU_32bit.dig")
REG = Path("02_Registers/01_Storage/register_32bit.dig")


def attr(element, key, default=""):
    for item in element.findall("elementAttributes/entry"):
        if len(item) == 2 and item[0].text == key:
            return item[1].text or default
    return default


def cases(circuit):
    result = {}
    for e in circuit.findall("visualElements/visualElement"):
        if e.findtext("elementName") != "Testcase":
            continue
        label = attr(e, "Label").strip()
        if not label or label.casefold() in result or "\n" in label or "\r" in label:
            raise ValueError("请在 Digital 里给每个 CPU Test 设置唯一的单行名称。")
        result[label.casefold()] = (label, e)
    if not result:
        raise ValueError("顶层中没有 Test，请检查是否保存了 CPU_32bit.dig。")
    return result


def write_selection(items, path):
    # Digital 的 -tests 参数要求一份包含 Testcase 的 .dig 电路文件。
    c = ET.fromstring("<circuit><version>2</version><attributes/><visualElements/><wires/></circuit>")
    for label, test in items:
        if not (test.findtext(".//dataString") or "").strip():
            raise ValueError(f"{label} 没有可读的测试数据。")
        for e in test.findall("elementAttributes/entry"):
            if e[0].text == "enabled":
                e[1].text = "true"
            elif e[0].text == "Label":
                e[1].text = label
        c.find("visualElements").append(test)
    ET.ElementTree(c).write(path, encoding="utf-8", xml_declaration=True)


def use_native_register(path):
    # 保留原有输入、输出、顺序和符号宽度，只在临时副本中换掉内部实现。
    t = ET.parse(path)
    nodes, wires = t.find("visualElements"), t.find("wires")
    pins = [e for e in nodes if e.findtext("elementName") in ("In", "Clock", "Out", "InOut")]
    signature = [(p.findtext("elementName"), attr(p, "Label"), attr(p, "Bits", "1"))
                 for p in pins]
    expected = [("In", "Din", "32"), ("Clock", "clock", "1"),
                ("In", "WE", "1"), ("Out", "Q", "32")]
    if signature != expected:
        raise ValueError(f"寄存器接口已变化 {signature!r}。请去掉 --fast，运行原电路。")
    nodes[:] = pins
    wires.clear()
    # (外部引脚的坐标, Register 对应引脚的坐标)
    geometry = [(380, 200, 520, 200), (380, 220, 520, 220),
                (380, 240, 520, 240), (680, 220, 580, 220)]
    for pin, (x, y, rx, ry) in zip(pins, geometry):
        pin.find("pos").attrib.update(x=str(x), y=str(y))
        w = ET.SubElement(wires, "wire")
        ET.SubElement(w, "p1", x=str(x), y=str(y))
        ET.SubElement(w, "p2", x=str(rx), y=str(ry))
    nodes.append(ET.fromstring(
        '<visualElement><elementName>Register</elementName><elementAttributes>'
        '<entry><string>Bits</string><int>32</int></entry>'
        '</elementAttributes><pos x="520" y="200"/></visualElement>'))
    t.write(path, encoding="utf-8", xml_declaration=True)


def run(root, jar, java, fast, names, all_tests, listing):
    src = root / "components"
    top = src / TOP
    data = top.read_bytes()
    tests = cases(ET.fromstring(data))
    if listing or (not names and not all_tests):
        print(f"{top}  共 {len(tests)} 组，以下为保存在磁盘上的状态")
        for name, t in tests.values():
            flag = "已禁用" if attr(t, "enabled", "true") == "false" else "已启用"
            print(f"  {name:<25} {flag}")
        print("按名称选测，如 py run_cpu_tests.py --fast CPU_SRL_SRA26")
        print("全部快速测试用 --fast --all，全部原电路测试用 --all。")
        return 0
    keys = list(tests) if all_tests else list(dict.fromkeys(s.casefold() for s in names))
    for k in keys:
        if k not in tests:
            raise ValueError(f"没有名为 {k} 的测试。可用 --list 查看已保存的名称。")
    selection = [tests[k] for k in keys]
    if not jar.is_file():
        raise ValueError(f"未找到 {jar}，可用 --jar 指定项目的 Digital.jar。")
    engine = shutil.which(java)
    if not engine:
        raise ValueError("找不到 Java，请检查 PATH，或用 --java 指定 java.exe 位置。")
    start = time.perf_counter()
    mode = "快速模式（临时替换 32 位寄存器内部）" if fast else "原电路模式"
    print(f"{mode}，选中 {len(selection)} 组。", flush=True)
    inactive = [n for n, t in selection if attr(t, "enabled", "true") == "false"]
    if inactive:
        print("仅在副本中启用 " + "  ".join(inactive), flush=True)
    print("  " + "  ".join(label for label, _ in selection), flush=True)
    with tempfile.TemporaryDirectory(prefix="digital-cpu-") as tmp:
        folder = Path(tmp)
        dest = folder / "components"
        # 只在临时副本中工作，保留原目录布局，不改动源文件。
        for file in src.rglob("*.dig"):
            rel = file.relative_to(src)
            target = dest / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            if rel == TOP:
                target.write_bytes(data)
            else:
                shutil.copyfile(file, target)
        if fast:
            if not (dest / REG).is_file():
                raise ValueError(f"未找到 {REG}。请去掉 --fast 测试原电路。")
            use_native_register(dest / REG)
        external = folder / "selected.dig"
        write_selection(selection, external)
        cmd = [str(Path(engine).resolve()), "-Djava.awt.headless=true", "-Dfile.encoding=UTF-8",
               "-cp", str(jar), "CLI", "test", "-circ", str(dest / TOP),
               "-tests", str(external), "-verbose"]
        passed = Counter()
        with subprocess.Popen(cmd, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace") as proc:
            try:
                for line in proc.stdout:
                    print(line.rstrip(), flush=True)
                    if line.rstrip().endswith(": passed"):
                        passed[line.rstrip()[:-8]] += 1
                status = proc.wait()
            except KeyboardInterrupt:
                proc.kill()
                proc.wait()
                raise
    elapsed = time.perf_counter() - start
    expected = Counter(name for name, _ in selection)
    if status != 0 or passed != expected:
        print(f"未全部通过，耗时 {elapsed:.2f} 秒。请查看上面的 Digital 输出。")
        return 1
    print(f"通过 {len(selection)}/{len(selection)} 组，耗时 {elapsed:.2f} 秒。")
    return 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("names", nargs="*", help="要运行的一个或多个 Test 名称，不区分大小写")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--list", action="store_true", help="列出测试")
    g.add_argument("--all", action="store_true", help="运行所有顶层测试，包括在 GUI 中禁用的测试")
    p.add_argument("--fast", action="store_true", help="仅在临时副本里使用内置 32 位寄存器")
    p.add_argument("--root", type=Path, default=Path.cwd(), help="工程目录，默认当前目录")
    p.add_argument("--jar", type=Path, help="默认使用工程内 Digital/Digital.jar")
    p.add_argument("--java", default="java", help="java 或 java.exe 路径")
    a = p.parse_args()
    if (a.all or a.list) and a.names:
        p.error("按名称选测时，请去掉 --all 和 --list。")
    root = a.root.resolve()
    jar = (a.jar or root / "Digital/Digital.jar").resolve()
    return run(root, jar, a.java, a.fast, a.names, a.all, a.list)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, ET.ParseError) as exc:
        print(f"测试未完成。{exc}", file=sys.stderr)
        sys.exit(2)
    except KeyboardInterrupt:
        print("测试已中断。", file=sys.stderr)
        sys.exit(130)
