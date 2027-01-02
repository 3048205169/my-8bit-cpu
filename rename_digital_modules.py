#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Digital 电路改名工具（Python 3.9+，只用标准库）。在 Git 仓库根目录运行。

  py rename_digital_modules.py                   只预览
  py rename_digital_modules.py --apply           改名、更新引用并暂存
  py rename_digital_modules.py --check           只检查 XML 和依赖
  py rename_digital_modules.py --test            运行当前 CPU、译码器、FSM 的 Digital Test
  py rename_digital_modules.py --test-all        运行所有含 Test 的电路，包括旧架构
  py rename_digital_modules.py --undo            撤销最近一次尚未提交且未再修改的改名

默认只扫描 components/。CPU_32bit_v1 改为 CPU_32bit_Manual，v2 改为 CPU_32bit。
其余只去掉文件名末尾的 _v数字，目标重名时整组保留。扫描目录须覆盖全部父子电路。
自定义时只处理指定的文件，可多次传 --rename "旧名.dig=新名.dig"。
例：py rename_digital_modules.py --rename "Memory_4Bank_v2.dig=Memory_4Bank.dig"
同样的命令加 --apply 才会执行。改名前请保存并关闭 Digital。
执行前请提交当前 .dig。改名只改文件名和 elementName 引用，不改引脚、测试或注释。
自动暂存但不会提交或推送。--undo 可在提交前且电路与暂存状态未改变时使用。
--test 和 --test-all 需要 java 和可信的 Digital.jar，测试失败会返回非零状态。
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from xml.parsers import expat
from xml.sax.saxutils import escape

CPU_NAMES = {
    "CPU_32bit_v1.dig": "CPU_32bit_Manual.dig",
    "CPU_32bit_v2.dig": "CPU_32bit.dig",
}
CORE = (("Instruction_Decoder.dig", "Instruction_Decoder_v1.dig"),
        ("Control_FSM.dig", "Control_FSM_v1.dig"),
        ("CPU_32bit.dig", "CPU_32bit_v2.dig"))
VERSION = re.compile(r"(.+)_v[0-9]+(\.dig)", re.I)
INVALID = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
RESERVED = re.compile(r'CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9]', re.I)


class Problem(Exception):
    """带给使用者的错误说明。"""


def need(ok, msg):
    if not ok:
        raise Problem(msg)


def key(s):
    return unicodedata.normalize("NFC", s).casefold()


def git(*args, cwd=None):
    env = dict(os.environ, GIT_LITERAL_PATHSPECS="1", GIT_OPTIONAL_LOCKS="0")
    p = subprocess.run(["git", *args], cwd=cwd, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise Problem("git " + args[0] + " 失败。 " +
                      p.stderr.decode("utf-8", "replace").strip())
    return p.stdout.decode("utf-8").rstrip("\r\n")


def paths(*args):
    return {Path(s) for s in git(*args).split("\0") if s}


def is_dig(p):
    return p.suffix.lower() == ".dig"


def valid_name(name):
    return (is_dig(Path(name)) and name == name.strip() and
            not INVALID.search(name) and
            not RESERVED.fullmatch(name.split(".")[0].rstrip()) and
            name.lower() != ".dig")


def linklike(p):
    return p.is_symlink() or bool(getattr(p.lstat(), "st_file_attributes", 0)
                                 & stat.FILE_ATTRIBUTE_REPARSE_POINT)


def files(folder):
    def problem(e):
        raise e
    need(folder.is_dir() and not linklike(folder), f"找不到普通目录 {folder}。请检查 --repo 和 --folder。")
    result = {}
    for base, dirs, names in os.walk(folder, onerror=problem):
        base = Path(base)
        need(".git" not in dirs + names, f"发现嵌套 Git 仓库，停止扫描 {base}。")
        for name in dirs:
            need(not linklike(base / name), f"请移出目录链接再运行 {base / name}")
        for name in names:
            path = base / name
            if not is_dig(path):
                continue
            need(not linklike(path) and path.is_file(), f"不支持链接或特殊文件 {path}")
            result[path] = path.read_bytes()
    need(result, f"{folder} 内没有 .dig 文件。")
    return dict(sorted(result.items()))


@dataclass
class Ref:
    name: str
    start: int
    end: int
    line: int


@dataclass
class Circuit:
    refs: list[Ref]
    tests: int = 0


def inspect_xml(path, data):
    # Expat 给出原始字节偏移。只替换真实 elementName 的文本，保留 BOM、
    # CRLF、注释、Test 数据、标签、坐标及其余 XML 的原始字节。
    parser = expat.ParserCreate()
    result = Circuit([])
    stack, chunks = [], []
    start = line = 0
    target = ["circuit", "visualElements", "visualElement", "elementName"]

    def reject(*_):
        raise Problem(f"{path} 使用了不支持的 DTD。")

    def declaration(version, encoding, standalone):
        need(not encoding or encoding.lower().replace("-", "") == "utf8",
             f"{path} 需要 UTF-8 编码。")

    def begin(tag, attrs):
        nonlocal start, line
        if not stack:
            need(tag == "circuit", f"{path} 不是 Digital 电路。")
        need(stack != target, f"{path} 的 elementName 含有子标签。")
        stack.append(tag)
        if stack == target:
            i = parser.CurrentByteIndex
            m = re.compile(br"<elementName\s*>").match(data, i)
            need(m, f"{path} 第 {parser.CurrentLineNumber} 行的 elementName 格式不支持。")
            start, line = m.end(), parser.CurrentLineNumber
            chunks.clear()

    def chars(s):
        if stack == target:
            chunks.append(s)

    def end(tag):
        if stack == target:
            name = "".join(chunks).strip()
            if name == "Testcase":
                result.tests += 1
            if name.lower().endswith(".dig"):
                stop = parser.CurrentByteIndex
                raw = data[start:stop]
                need(b"<" not in raw, f"{path} 第 {line} 行引用带特殊标记，请手动检查。")
                need("/" not in name and "\\" not in name,
                     f"{path} 第 {line} 行使用路径 {name}，本工具只处理按文件名引用的电路。")
                a = start + len(raw) - len(raw.lstrip())
                result.refs.append(Ref(name, a, start + len(raw.rstrip()), line))
        stack.pop()

    parser.StartDoctypeDeclHandler = reject
    parser.XmlDeclHandler = declaration
    parser.StartElementHandler, parser.EndElementHandler = begin, end
    parser.CharacterDataHandler = chars
    try:
        need(b"\0" not in data, f"{path} 需要 UTF-8 编码。")
        parser.Parse(data, True)
    except expat.ExpatError as e:
        raise Problem(f"无法读取 XML {path}，{e}") from e
    return result


def inspect_all(raw, announce=False):
    names = {}
    for path in raw:
        k = key(path.name)
        need(k not in names, f"模块文件同名或只差大小写，无法唯一定位。{names.get(k)} 与 {path}")
        names[k] = path
    circuits = {p: inspect_xml(p, data) for p, data in raw.items()}
    bad = []
    for path, info in circuits.items():
        for ref in info.refs:
            found = names.get(key(ref.name))
            if found is None or found.name != ref.name:
                why = f"实际为 {found.name}" if found else "未找到"
                bad.append(f"{path}:{ref.line}  {ref.name}（{why}）")
    need(not bad, "子电路引用检查未通过。\n" + "\n".join(bad))
    if announce:
        n = sum(len(c.refs) for c in circuits.values())
        print(f"检查通过，共 {len(raw)} 个电路，{n} 处子电路引用，"
              f"{sum(c.tests for c in circuits.values())} 组 Test。")
    return circuits


def propose(raw, rules):
    by_name = {p.name: p for p in raw}
    taken = {key(p.name): p for p in raw}
    proposed = {}
    if rules:
        for rule in rules:
            old, sep, new = rule.partition("=")
            need(sep and old in by_name, f"请使用现有文件的精确名称，格式 旧名.dig=新名.dig。收到 {rule}")
            need(by_name[old] not in proposed, f"重复指定 {old}")
            proposed[by_name[old]] = new
    else:
        for path in raw:
            match = VERSION.fullmatch(path.name)
            if match:
                proposed[path] = CPU_NAMES.get(path.name, match[1] + match[2])
    counts = Counter(key(name) for name in proposed.values())
    moves, skipped = {}, []
    for old, name in proposed.items():
        new = old.with_name(name) if valid_name(name) else None
        reason = ""
        if new is None:
            reason = "目标文件名不适用于 Windows"
        elif key(name) in taken:
            reason = f"已存在 {taken[key(name)]}"
        elif counts[key(name)] > 1:
            reason = "多个版本指向同一文件名"
        elif os.path.lexists(new):
            reason = "目标已占用"
        if reason:
            skipped.append(f"{old} -> {name}（{reason}）")
        else:
            moves[old] = new
    if skipped:
        need(not rules, "指定的改名存在冲突。\n" + "\n".join(skipped))
        print(f"保留原名，共 {len(skipped)} 个。可用 --rename 单独指定。")
        for item in skipped:
            print("  " + item)
    return moves


def build(raw, circuits, moves):
    rename = {p.name: q.name for p, q in moves.items()}
    parents = defaultdict(Counter)
    after = {}
    for path, info in circuits.items():
        data = raw[path]
        parts, i = [], 0
        for ref in info.refs:
            if ref.name in rename:
                parents[ref.name][path] += 1
                parts.extend((data[i:ref.start], escape(rename[ref.name]).encode("utf-8")))
                i = ref.end
        parts.append(data[i:])
        after[moves.get(path, path)] = b"".join(parts)
    check = inspect_all(after)
    for path, original in circuits.items():
        updated = check[moves.get(path, path)]
        expected = [rename.get(r.name, r.name) for r in original.refs]
        need(expected == [r.name for r in updated.refs] and original.tests == updated.tests,
             f"改名后的依赖或测试数量不符 {path}")
    changed = {p for group in parents.values() for p in group}
    print(f"计划改名 {len(moves)} 个文件，修改 {len(changed)} 个上层电路的 "
          f"{sum(sum(group.values()) for group in parents.values())} 处引用。")
    for p, q in moves.items():
        print(f"  {p} -> {q.name}")
        if parents[p.name]:
            print("    被引用于 " + "，".join(f"{f.name} × {n}" for f, n in parents[p.name].items()))
    return after, changed


def digest(data):
    return hashlib.sha256(data).hexdigest()


def signature(raw):
    return {p.as_posix(): digest(data) for p, data in raw.items()}


def index_signature(folder):
    return digest(git("ls-files", "-s", "-z", "--", str(folder)).encode("utf-8"))


def check_clean(folder, raw):
    for item in git("ls-files", "-v", "-z", "--", str(folder)).split("\0"):
        if item and is_dig(Path(item[2:])):
            need(item[:2] == "H ", f"请先检查 Git 索引标记或合并冲突 {item!r}。"
                 "不处理 assume-unchanged 或 skip-worktree 文件。")
    tracked = {p for p in paths("ls-files", "-z", "--", str(folder)) if is_dig(p)}
    differences = tracked.symmetric_difference(raw)
    for opts in ([], ["--cached"]):
        changes = paths("diff", *opts, "--name-only", "-z", "--no-renames", "--", str(folder))
        differences.update(p for p in changes if is_dig(p))
    if differences:
        raise Problem("请先保存、核实并提交下面的 .dig 变动，或移出未跟踪的副本，再执行 --apply。\n"
                      + "\n".join(f"  {p}" for p in sorted(differences)))


def write_atomic(path, data):
    """同目录临时文件加原子替换，避免写到一半留下截断的 XML。"""
    fd, tmp = tempfile.mkstemp(prefix=".rename-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as fp:
            fp.write(data)
            fp.flush()
            os.fsync(fp.fileno())
        if path.exists():
            shutil.copymode(path, tmp)
        os.replace(tmp, path)
    finally:
        if os.path.lexists(tmp):
            os.unlink(tmp)


def state_path():
    return Path(git("rev-parse", "--absolute-git-dir")) / "digital-module-rename.json"


def save_state(state):
    write_atomic(state_path(), json.dumps(state, ensure_ascii=False, indent=1).encode("utf-8"))


def git_for(command, selected):
    # 每批限制参数长度，避免 Windows 的命令行长度限制。
    chunk = []
    for path in sorted(selected):
        chunk.append(str(path))
        if sum(len(x) + 3 for x in chunk) > 12000:
            git(*command, "--", *chunk)
            chunk = []
    if chunk:
        git(*command, "--", *chunk)


def restore(state, folder, strict=True):
    """仅恢复本次涉及的路径。禁止回退其他提交，或覆盖执行后的手工改动。"""
    need(state.get("version") == 1 and state.get("folder") == folder.as_posix(),
         "没有对应目录的恢复记录。")
    need(git("rev-parse", "HEAD") == state["head"], "HEAD 已变化，不能用 --undo 撤销一个已提交的版本。")
    live = files(folder)
    if strict:
        need(state.get("finished"), "上次操作没有正常完成。请核对 git status 和备份后再恢复。")
        need(signature(live) == state["after"] and
             index_signature(folder) == state["index"],
             "改名后电路文件或暂存区已变化，为避免覆盖新工作，已停止撤销。")
    recover, reset = [], set()
    for item in state["entries"]:
        src, dst = Path(item["old"]), Path(item["new"])
        need(src.parent == dst.parent and folder in src.parents and
             ".." not in src.parts and not src.is_absolute() and is_dig(src) and is_dig(dst),
             "恢复记录的路径不合法。")
        original = base64.b64decode(item["data"], validate=True)
        need(digest(original) == state["before"][src.as_posix()], f"备份校验失败 {src}")
        present = [p for p in {src, dst} if p in live]
        need(len(present) == 1, f"{src} 与 {dst} 的状态不明确，停止恢复。")
        cur = present[0]
        need(live[cur] == original or digest(live[cur]) == state["after"][dst.as_posix()],
             f"{cur} 的内容已变化，停止恢复。")
        need(cur == src or not os.path.lexists(src), f"旧路径已被占用 {src}")
        recover.append((src, cur, original))
        reset.update([src, dst])
    for src, cur, original in recover:
        if cur != src:
            need(not os.path.lexists(src), f"旧路径已被占用 {src}")
            cur.rename(src)
        if live[cur] != original:
            write_atomic(src, original)
    # 只恢复这些文件的暂存状态。它们在执行前均已核实与 HEAD 一致。
    git_for(["reset", "--quiet", "HEAD"], reset)
    need(signature(files(folder)) == state["before"], "目录状态与备份不一致，请检查 git status。")
    state_path().unlink()
    print("已恢复原文件名、原始 XML 和相关文件的暂存状态。")


def apply(folder, raw, after, moves, changed):
    if not moves:
        print("本次没有需要执行的改名。")
        return
    head = git("rev-parse", "--verify", "HEAD")
    check_clean(folder, raw)
    state = {"version": 1, "head": head, "folder": folder.as_posix(),
             "before": signature(raw), "after": signature(after),
             "finished": False, "entries": []}
    for old in sorted(set(moves) | changed):
        state["entries"].append({"old": old.as_posix(), "new": moves.get(old, old).as_posix(),
                                 "data": base64.b64encode(raw[old]).decode("ascii")})
    if state_path().exists():
        prev = json.loads(state_path().read_text(encoding="utf-8"))
        need(prev.get("head") != head or
             (prev.get("folder") == folder.as_posix() and prev.get("before") == state["before"]),
             "已有一次未完成的改名。请先检查上次操作或使用 --undo。")
    need(files(folder) == raw, "扫描后电路内容发生变化，请重新预览。")
    save_state(state)
    print(f"撤销备份已写入 {state_path()}", flush=True)
    try:
        for old, new in moves.items():
            need(not os.path.lexists(new), f"跳过已被占用的路径 {new}")
            git("mv", "--", str(old), str(new))
        edited = set()
        for old in sorted(changed):
            path = moves.get(old, old)
            need(path.read_bytes() == raw[old], f"写入前发现文件已变化 {path}")
            write_atomic(path, after[path])
            edited.add(path)
        git_for(["add"], edited)
        actual = files(folder)
        need(actual == after, "实际改动偏离了预览。")
        inspect_all(actual, announce=True)
        need(not any(is_dig(p) for p in paths("diff", "--name-only", "-z", "--", str(folder))),
             "电路还有未暂存的变动。")
        need(git("rev-parse", "HEAD") == head, "操作中 HEAD 发生变化。")
        state.update(finished=True, index=index_signature(folder))
        save_state(state)
    except (Exception, KeyboardInterrupt) as error:
        print("执行未完成，正在恢复原文件。", file=sys.stderr)
        try:
            restore(state, folder, strict=False)
        except (Exception, KeyboardInterrupt) as recovery:
            raise Problem(f"改名失败 {error}。恢复未完成 {recovery}。请保留备份 {state_path()}") from error
        raise
    print("已完成改名并暂存。没有 commit 或 push。")
    print("查看改动  git diff --cached -M --name-status")
    print("提交前可运行 --test，或在文件未再次修改时使用 --undo 撤销。")


def run_tests(circuits, jar, all_tests):
    need(jar.is_file(), f"找不到 {jar}。请用 --jar 指定你信任的 Digital.jar。")
    need(shutil.which("java"), "找不到 java，请检查 Java 环境变量 PATH。")
    if all_tests:
        tests = [p for p, c in circuits.items() if c.tests]
    else:
        names = {p.name: p for p in circuits}
        tests = []
        for group in CORE:
            matches = [names[n] for n in group if n in names]
            need(len(matches) == 1 and circuits[matches[0]].tests,
                 f"无法确定唯一带 Test 的 {group[0]}。可使用 --test-all。")
            tests.append(matches[0])
    need(tests, "扫描范围内没有内置 Test。")
    # CLI 直接打开子目录中的电路时，可能无法自动发现兄弟目录下的子模块。
    # 已验证所有模块名唯一，将 .dig 原样复制到同一临时目录再测。
    with tempfile.TemporaryDirectory(prefix="digital-tests-") as tmp:
        for p in circuits:
            shutil.copyfile(p, Path(tmp) / p.name)
        test_copy(circuits, jar, tests, Path(tmp))


def test_copy(circuits, jar, tests, tmp):
    failed, count = [], 0
    for path in tests:
        print(f"测试 {path}（{circuits[path].tests} 组）…", flush=True)
        cmd = ["java", "-Djava.awt.headless=true", "-cp", str(jar.resolve()),
               "CLI", "test", "-circ", str(tmp / path.name), "-verbose"]
        passed = 0
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
            try:
                for raw in proc.stdout:
                    line = raw.decode("utf-8", "replace").rstrip()
                    print(line, flush=True)
                    if re.search(r":\s*passed$", line, re.I):
                        passed += 1
                code = proc.wait()
            except KeyboardInterrupt:
                proc.terminate()
                raise
        if code or passed != circuits[path].tests:
            failed.append(path.name)
        else:
            count += passed
    if failed:
        raise Problem("Digital 测试未通过或输出无法确认，涉及 " + "、".join(failed) +
                      "。请对照改名前结果排查。测试本身不会撤销改名。")
    print(f"Digital 验证通过，{len(tests)} 个电路，共 {count} 组 Test。")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                 allow_abbrev=False)
    ap.add_argument("--repo", type=Path, default=Path.cwd(), help="Git 仓库路径，默认当前目录")
    ap.add_argument("--folder", default="components", help="包含全部父子电路的仓库一级目录，默认 components")
    ap.add_argument("--rename", metavar="OLD.dig=NEW.dig", action="append",
                    help="只处理指定改名，可重复传入。不接受路径。")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="只预览改名和引用变化（默认）")
    mode.add_argument("--apply", action="store_true", help="改名、修改引用并暂存，默认仅预览")
    mode.add_argument("--check", action="store_true", help="只检查当前文件的 XML 和引用")
    mode.add_argument("--undo", action="store_true", help="恢复最近一次尚未提交且未修改的改名")
    t = ap.add_mutually_exclusive_group()
    t.add_argument("--test", action="store_true", help="运行译码器、FSM 和自动版 CPU 回归测试")
    t.add_argument("--test-all", action="store_true", help="运行当前目录树中所有带 Test 的电路，包括旧版")
    ap.add_argument("--jar", type=Path, help="指定 Digital.jar，默认使用仓库 Digital/Digital.jar")
    args = ap.parse_args()
    testing = args.test or args.test_all
    if (args.undo or args.dry_run) and testing:
        ap.error("--undo 或 --dry-run 请与测试分开运行。")
    if args.rename and (args.undo or args.check or (testing and not args.apply)):
        ap.error("--rename 用于预览或 --apply。")
    if args.jar and not testing:
        ap.error("--jar 需搭配 --test 或 --test-all。")
    need(shutil.which("git"), "找不到 git，请先安装 Git 并检查 PATH。")
    jar = args.jar.resolve() if args.jar else Path("Digital/Digital.jar")
    os.chdir(git("rev-parse", "--show-toplevel", cwd=args.repo))
    folder = Path(args.folder)
    need(len(folder.parts) == 1 and not folder.anchor and key(folder.name) not in ("..", ".git"),
         "请指定覆盖全部父子电路的仓库一级目录，不能只扫描局部子目录。")
    for parent in [*reversed(folder.parents), folder]:
        need(parent.is_dir() and not linklike(parent), f"目录不存在或是链接 {parent}")
    print(f"项目目录 {Path.cwd()}  |  扫描范围 {folder}")
    if args.undo:
        need(state_path().is_file(), "未找到改名备份。")
        restore(json.loads(state_path().read_text(encoding="utf-8")), folder)
        return
    raw = files(folder)
    circuits = inspect_all(raw, announce=True)
    if args.apply or not (args.check or testing):
        print("执行模式" if args.apply else "预览模式，不会修改任何电路或暂存区。")
        moves = propose(raw, args.rename)
        after, changed = build(raw, circuits, moves)
        if args.apply:
            if testing:
                need(jar.is_file() and shutil.which("java"), "请检查 Java 和 Digital.jar 后再运行。")
            apply(folder, raw, after, moves, changed)
            circuits = inspect_all(after)
        elif moves:
            print("核对计划后，使用同一命令加 --apply 执行。")
    if testing:
        run_tests(circuits, jar, args.test_all)


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    try:
        main()
    except KeyboardInterrupt:
        print("已中断，请核对 git status。", file=sys.stderr)
        sys.exit(130)
    except (Problem, OSError, ValueError, KeyError, TypeError) as exc:
        print(f"停止执行。{exc}", file=sys.stderr)
        sys.exit(1)
