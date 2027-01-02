#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""自制 RV32I CPU 的汇编器与程序加载器。Python 3.9+，仅标准库。

在 Digital 工程根目录执行
  py load_program.py --open
  py load_program.py mycode.txt --fast --check --open
  py load_program.py mycode.s --watch x3,x4,x5 --hz 2
  py load_program.py mycode.txt --asm-only

省略文件时读取 program.txt，首次缺失时新建示例。明确给出的输入文件只读。
每次在用户目录 DigitalRuns 下生成独立副本。支持 RISC-V 的 19 条 OP/OP-IMM，
以及 li、mv、neg、nop。也可逐行输入 8 位 hex 或 32 位二进制指令字。
自动追加全零字，由本项目现有的 Blocked 机制停住。无须手工拨 Prog_*。
"""
import argparse
from datetime import datetime
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

EXAMPLE = """# (-2 * 3 - 87 + 196) / 1000
# x1 = -2, x2 = -6, x3 = 103
addi x1, x0, -2
slli x2, x1, 1       # -2 * 2
add  x2, x2, x1      # -2 * 3
addi x3, x2, -87
addi x3, x3, 196

# 仅用于 0 <= x3 < 2000。此范围内商只有 0 或 1。
# x4 = 整数商，x5 = 余数。此例 0 余 103，即 0.103。
sltiu x4, x3, 1000
xori  x4, x4, 1
sub   x5, x0, x4     # 商为 1 时生成全 1 掩码
andi  x5, x5, 1000   # 选择 0 或 1000
sub   x5, x3, x5
"""
MASK = 0xFFFFFFFF
# (funct3, funct7)；普通 I 型的高 7 位属于立即数。
R = {'add':(0,0),'sub':(0,32),'sll':(1,0),'slt':(2,0),'sltu':(3,0),
     'xor':(4,0),'srl':(5,0),'sra':(5,32),'or':(6,0),'and':(7,0)}
I = {'addi':0,'slti':2,'sltiu':3,'xori':4,'ori':6,'andi':7}
SHIFT = {'slli':(1,0),'srli':(5,0),'srai':(5,32)}
TOP = 'CPU_32bit.dig'
RF = 'Register_File_32x32bit.dig'
REG = 'register_32bit.dig'
LOADER = 'Program_Loader.dig'
AUTO = 'CPU_Auto.dig'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def signed(n, bits=32):
    return (n ^ (1 << (bits-1))) - (1 << (bits-1))


def reg(token):
    check(re.fullmatch(r'x(?:[0-9]|[12][0-9]|3[01])',token), f'寄存器应为 x0～x31，收到 {token!r}')
    return int(token[1:])


def integer(token, lo, hi):
    try:
        n = int(token, 0 if token.lstrip('+-').startswith(('0x','0b')) else 10)
    except ValueError:
        raise ValueError(f'无法识别数字 {token!r}，可写 -2、0x64、0b101。') from None
    check(lo <= n <= hi, f'{token} 超出允许范围 {lo}～{hi}。')
    return n


def encode(op, rd, ra, val):
    if op in R:
        f, high = R[op]
        field = (high << 5) | val
    elif op in SHIFT:
        f, high = SHIFT[op]
        field = (high << 5) | val
    else:
        f, field = I[op], val & 4095
    return (field << 20) | (ra << 15) | (f << 12) | (rd << 7) | (51 if op in R else 19)


def decode(w):
    op, f, h = w & 127, (w >> 12) & 7, w >> 25
    rd, ra, rb = (w >> 7) & 31, (w >> 15) & 31, (w >> 20) & 31
    if op == 19:
        for name, func in I.items():
            if f == func:
                return name, rd, ra, signed(w >> 20, 12)
    for name, fields in (R if op == 51 else SHIFT if op == 19 else {}).items():
        if fields == (f,h):
            return name, rd, ra, rb
    raise ValueError(f'当前 19 条指令不支持机器码 0x{w:08X}。')


def expand_li(rd, val):
    # 用带符号的低 12 位分解任意 32 位常量，完全不依赖 LUI。
    if -2048 <= val <= 2047:
        return [encode('addi',rd,0,val)]
    low = signed(val & 4095,12)
    out = expand_li(rd,(val-low) >> 12)
    out.append(encode('slli',rd,rd,12))
    if low:
        out.append(encode('addi',rd,rd,low))
    return out


def assemble_line(line):
    s = line.strip().lower()
    raw = s.replace('_','')
    if re.fullmatch(r'(0x)?[0-9a-f]{8}',raw) or re.fullmatch(r'(0b)?[01]{32}',raw):
        w = int(raw, 16 if len(raw)<=10 else 2)
        if w:
            decode(w)
        return [w]
    pieces = s.split(maxsplit=1)
    op = pieces[0]
    check(op not in ('mul','div','rem','divu','remu','mulh','mulhu','mulhsu'),
          f'{op.upper()} 属于 M 扩展，当前 CPU 尚未实现。')
    check(op in R or op in SHIFT or op in I or op in ('li','mv','neg','nop'),
          f'暂不支持 {op!r}。可使用 19 条 OP / OP-IMM、li、mv、neg、nop。')
    operands = pieces[1].strip() if len(pieces)>1 else ''
    args = [w.strip() for w in operands.split(',')] if ',' in operands else operands.split()
    want = 0 if op=='nop' else 2 if op in ('li','mv','neg') else 3
    check(len(args)==want and all(args), f'{op} 需要 {want} 个操作数。')
    if op == 'nop':
        return [encode('addi',0,0,0)]
    rd = reg(args[0])
    if op == 'li':
        return expand_li(rd,signed(integer(args[1],-(1<<31),MASK)&MASK))
    a = reg(args[1])
    if op == 'mv':
        return [encode('addi',rd,a,0)]
    if op == 'neg':
        return [encode('sub',rd,0,a)]
    b = reg(args[2]) if op in R else integer(args[2], *( (0,31) if op in SHIFT else (-2048,2047) ))
    return [encode(op,rd,a,b)]


def assemble(text):
    rows = []
    end = False
    for line_no, line in enumerate(text.splitlines(),1):
        code = re.split(r'#|//|;',line,1)[0].strip()
        if not code:
            continue
        try:
            check(not end, '全零结束字只能出现在程序末尾。')
            for w in assemble_line(code):
                if not w:
                    end = True
                    continue
                check(len(rows)<16383, '64 KiB RAM 最多放 16383 条指令和一个全零结束字。')
                rows.append((w,line_no))
        except ValueError as err:
            raise ValueError(f'第 {line_no} 行  {code}\n{err}') from None
    check(rows,'没有可执行指令。')
    return rows


def execute(decoded, regs):
    op,d,ra,v = decoded
    a = regs[ra]
    b = regs[v] if op in R else v & MASK
    if a is None or b is None:
        # RESET 不保证清空寄存器堆。未知值用 X，仍允许装载并检查其他已知信号。
        if d:
            regs[d] = None
        return None
    typ = op if op in R else 'sltu' if op=='sltiu' else op[:-1]
    val = {'add':a+b,'sub':a-b,'or':a|b,'and':a&b,'xor':a^b,
           'sll':a << (b&31),'srl':a >> (b&31),'sra':signed(a) >> (b&31),
           'slt':int(signed(a)<signed(b)),'sltu':int(a<b)}[typ] & MASK
    if d:
        regs[d]=val
    return val


def simulate(rows, watch):
    regs=[0]+[None]*31
    trace=[]
    listing=['地址        机器码      二进制                              展开后的指令              源码行    预计写回（有符号）']
    for i,(w,line_no) in enumerate(rows):
        name,d,a,b = ins = decode(w)
        asm = f"{name} x{d}, x{a}, {'x' if name in R else ''}{b}"
        result = execute(ins,regs)
        trace.append((w,d,result,[regs[j] for j in watch]))
        saved = f'x{d} = {signed(result) if result is not None else "X"}' if d else 'x0 保持 0'
        listing.append(f'0x{i*4:08X}  {w:08X}    {w:032b}    {asm:25s} {line_no:4}     {saved}')
    listing.append(f'0x{len(rows)*4:08X}  00000000    {"0"*32}    Blocked')
    return trace,regs,'\n'.join(listing)+'\n'


# Digital XML 操作，原工程只读。
def attr(el,k,kind,v):
    for old in list(el):
        if old[0].text == k:
            el.remove(old)
    a = ET.SubElement(el,'entry')
    ET.SubElement(a,'string').text=k
    node=ET.SubElement(a,kind)
    if isinstance(v,dict):
        node.attrib=v
    else:
        node.text=str(v)
    return node


def get(el,k,default=''):
    for a in el.findall('elementAttributes/entry'):
        if a[0].text==k:
            return a[1].text or default
    return default


def xy(el):
    p=el.find('pos')
    return int(p.get('x')),int(p.get('y'))


class Circuit:
    def __init__(self, src=None):
        self.doc=ET.parse(src) if src else ET.ElementTree(ET.fromstring(
            '<circuit><version>2</version><attributes/><visualElements/><wires/><measurementOrdering/></circuit>'))
        self.elements=self.doc.find('visualElements')
        self.wires=self.doc.find('wires')

    def items(self,name):
        return [v for v in self.elements if v.findtext('elementName')==name]

    def put(self,name,x,y,**kwargs):
        e=ET.SubElement(self.elements,'visualElement')
        ET.SubElement(e,'elementName').text=name
        p=ET.SubElement(e,'elementAttributes')
        types={'Bits':'int','AddrBits':'int','Value':'long','Data':'data','intFormat':'intFormat',
               'rotation':'rotation','wideShape':'boolean','Frequency':'int','runRealTime':'boolean'}
        for k,v in kwargs.items():
            attr(p,k,types.get(k,'string'),v)
        ET.SubElement(e,'pos',x=str(x),y=str(y))
        return e

    def wire(self,*pts):
        for a,b in zip(pts,pts[1:]):
            check((a[0]==b[0]) != (a[1]==b[1]),f'连线坐标错误 {a} {b}')
            w=ET.SubElement(self.wires,'wire')
            for i,(x,y) in enumerate((a,b),1):
                ET.SubElement(w,'p'+str(i),x=str(x),y=str(y))

    def tap(self,x,y,signal,source=False):
        self.put('Tunnel',x,y,NetName=signal,**({'rotation':{'rotation':'2'}} if source else {}))

    def test(self,x,y,name,lines):
        e=self.put('Testcase',x,y,Label=name)
        data=attr(e.find('elementAttributes'),'Testdata','testData',{})
        ET.SubElement(data,'dataString').text='\n'.join(lines)+'\n'

    def save(self,path):
        ET.indent(self.doc)
        self.doc.write(path,encoding='utf-8',xml_declaration=True)


def make_loader(words,path):
    # 用一个状态寄存器及三片 ROM。第 0 拍复位，状态 1..N 写程序和结尾字，
    # 最后一个状态无限自循环，撤销写使能，CPU 以自己的时钟连续取指。
    stop=len(words)+1
    k=stop.bit_length()
    c=Circuit()
    attr(c.doc.find('attributes'),'Width','int',10)
    c.put('Clock',180,200,Label='CLK')
    c.wire((180,200),(320,200))
    c.tap(240,180,'Next',True)
    c.wire((240,180),(320,180))
    c.put('Const',280,220,Value=1)
    c.wire((280,220),(320,220))
    c.put('Register',320,180,Bits=k)
    c.wire((380,200),(440,200),(440,120),(600,120))
    c.wire((440,200),(440,340),(600,340))
    c.wire((440,340),(440,560),(600,560))
    control=[(1<<k)|1]+[(2<<k)|(i+1) for i in range(1,stop)]+[stop]
    addresses=[0]+[4*i for i in range(len(words))]+[0]
    for y,name,bits,vals in [(120,'NextControl',k+2,control),(340,'ByteAddress',32,addresses),
                             (560,'Program',32,[0]+words+[0])]:
        c.put('ROM',600,y,Label=name,Bits=bits,AddrBits=k,intFormat='hex',Data=','.join(f'{v:x}' for v in vals))
        c.put('Const',540,y+40,Value=1)
        c.wire((540,y+40),(600,y+40))
    c.wire((660,140),(740,140))
    c.put('Splitter',740,140,**{'Input Splitting':str(k+2),'Output Splitting':f'{k},1,1'})
    c.wire((760,140),(820,140),(820,60),(940,60))
    c.tap(940,60,'Next')
    c.wire((760,180),(860,180),(860,260),(1120,260))
    c.wire((760,160),(980,160),(980,720),(1120,720))
    c.wire((660,360),(1120,360))
    c.wire((660,580),(1120,580))
    for name,y,b in [('Load',260,1),('Addr',360,32),('Data',580,32),('Boot',720,1)]:
        c.put('Out',1120,y,Label=name,Bits=b,intFormat='hex')
    c.test(220,680,'Loader_Check',['CLK Load Addr Data Boot','0 0 0 0 1']+
           [f'C 1 {i*4} 0x{v:08X} 0' for i,v in enumerate(words)]+['C 0 0 0 0']*2)
    c.save(path)


def copy_tree(src,out):
    files={}
    for p in src.rglob('*.dig'):
        files.setdefault(p.name,[]).append(p)
    todo=[TOP]
    copied=set()
    while todo:
        name=todo.pop()
        if name in copied:
            continue
        hits=files.get(name,[])
        check(len(hits)==1,f'components 中应有且仅有一个 {name}，找到 {len(hits)} 个。')
        f=hits[0]
        check(f.resolve().is_relative_to(src.resolve()),f'子电路不在工程目录内 {f}')
        dest=out/f.relative_to(src)
        dest.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(f,dest)
        copied.add(name)
        for tag in ET.parse(dest).findall('visualElements/visualElement/elementName'):
            if tag.text and tag.text.lower().endswith('.dig'):
                todo.append(tag.text)
    check(TOP in copied and RF in copied and REG in copied, 'CPU 或寄存器文件已改名，请核对工程版本。')
    check(AUTO not in copied and LOADER not in copied,'原电路已有同名自动加载模块。')
    return {n:out/files[n][0].relative_to(src) for n in copied}


def native_register(path):
    c=Circuit(path)
    pins=[p for p in c.elements if p.findtext('elementName') in ('Clock','In','InOut','Out')]
    sig=[(p.findtext('elementName'),get(p,'Label'),get(p,'Bits','1')) for p in pins]
    check(sig==[('In','Din','32'),('Clock','clock','1'),('In','WE','1'),('Out','Q','32')],
          '寄存器接口已更改，去掉 --fast 可使用原电路。')
    c.elements[:]=pins
    c.wires.clear()
    c.put('Register',520,200,Bits=32)
    for p,(x,y,u) in zip(pins,[(380,200,520),(380,220,520),(380,240,520),(680,220,580)]):
        p.find('pos').attrib.update(x=str(x),y=str(y))
        c.wire((x,y),(u,y))
    c.save(path)


def wire_watch(c,rf_path,watch):
    # 真实寄存器 Q 端只读引出。保持原有两个读口位置及次序。
    if not watch:
        return
    rf=Circuit(rf_path)
    width=rf.doc.findtext('attributes/entry[string="Width"]/int')
    check(len(c.items(RF))==1 and width and [get(e,'Label') for e in rf.items('Out')]==['read_out1','read_out2'],
          '寄存器堆接口有变化。加 --watch none 可跳过寄存器观察口。')
    rx,ry=xy(c.items(RF)[0])
    rx+=20*int(width)
    nets={get(e,'NetName') for e in rf.items('Tunnel')}
    ymax=max(xy(p)[1] for p in rf.elements)+140
    for i,r in enumerate(watch):
        name=f'x{r}'
        check(name in nets,f'寄存器堆里未找到 {name}。可加 --watch none 跳过。')
        y=ymax+i*100
        rf.tap(1920,y,name,True)
        rf.wire((1920,y),(2120,y))
        rf.put('Out',2120,y,Label='Tap'+str(r),Bits=32)
        py=ry+40+i*20
        for w in c.wires:
            (x1,y1),(x2,y2)=[(int(p.get('x')),int(p.get('y'))) for p in w]
            check(not (min(x1,x2)<=rx<=max(x1,x2) and min(y1,y2)<=py<=max(y1,y2)),
                  '寄存器观察端与原接线重叠。请加 --watch none，或减少寄存器数量。')
        c.tap(rx,py,'Dbg'+str(r))
    rf.save(rf_path)


def test_program(trace,watch):
    # CLK=C 后读节点。取指后的上升沿检查组合 ALU，下一拍只查写回后的寄存器。
    tests=['Run RESET CLK Loading PC_Value IR_Value Phase Fetch_EN Exec_EN Blocked RF_WE rd ALU_Result'+
           ''.join(f' x{r}' for r in watch)]
    def hx(x):
        return 'X' if x is None else f'0x{x:08X}'
    def row(vals,watched):
        tests.append(' '.join(map(str,[1,0,'C']+vals+[hx(q) for q in watched])))
    last=[None]*len(watch)
    for _ in range(len(trace)+1):
        row([1,0,'X',0,0,0,0,0,'X','X'],last)
    row([0,0,'X',0,1,0,0,0,'X','X'],last)
    for i,(word,dst,val,actual) in enumerate(trace,1):
        row([0,i*4,hx(word),1,0,1,0,1,dst,hx(val)],last)
        row([0,i*4,hx(word),0,1,0,0,0,dst,'X'],actual)
        last=actual
    for _ in range(2):
        row([0,(len(trace)+1)*4,0,1,0,0,1,0,0,0],last)
    return tests


def build_cpu(src,out,trace,watch,hz,fast):
    files=copy_tree(src,out)
    if fast:
        native_register(files[REG])
    c=Circuit(files[TOP])
    for t in c.items('Testcase'):
        c.elements.remove(t)
    pins={get(p,'Label'):p for p in c.items('In')}
    required={'Prog_Mode':1,'Prog_Address':32,'Prog_Data':32,'Prog_WE':1,'Run':1,'RESET':1}
    check(set(pins)==set(required) and all(int(get(pins[n],'Bits','1'))==b for n,b in required.items()),
          'CPU 顶层输入名称或位宽不匹配。本工具适用于已有 Run、RESET 和四个 Prog_* 输入的工程。')
    check(len(c.items('Clock'))==1 and get(c.items('Clock')[0],'Label')=='CLK','顶层需要唯一的 CLK 时钟。')
    must={'PC_Value','IR_Value','Phase','Fetch_EN','Exec_EN','Blocked','RF_WE','rd','ALU_Result'}
    missing=must-{get(p,'Label') for p in c.items('Out')}
    check(not missing,'CPU 缺少观察输出 '+', '.join(sorted(missing)))
    wire_watch(c,files[RF],watch)
    # 使用独立的隧道名将装载器接回原 CPU 输入，保留 CPU 内部布局。
    left=min([xy(p)[0] for p in c.elements]+[int(p.get('x')) for w in c.wires for p in w])
    base=left-940
    clk=c.items('Clock')[0]
    attr(clk.find('elementAttributes'),'runRealTime','boolean','true' if hz else 'false')
    attr(clk.find('elementAttributes'),'Frequency','int',max(hz,1))
    attr(pins['Run'].find('elementAttributes'),'InDefault','value',{'v':'1','z':'false'})
    check('CLK' in {get(p,'NetName') for p in c.items('Tunnel') if xy(p)==xy(clk)},'顶层 CLK 旁需要同名 CLK 隧道。')
    for label,net in [('Prog_Mode','AutoLoad'),('Prog_WE','AutoLoad'),('Prog_Address','AutoAddr'),
                      ('Prog_Data','AutoData'),('RESET','AutoReset')]:
        p=pins[label]
        c.tap(*xy(p),net,True)
        c.elements.remove(p)
    c.put(LOADER,base,100)
    c.tap(base,100,'CLK',True)
    for i,(label,yy) in enumerate([('AutoLoad',0),('AutoAddr',80),('AutoData',180),('AutoBoot',260)]):
        j=base+[280,340,460,400][i]
        y=100+i*20
        c.wire((base+200,y),(j,y),(j,yy),(base+540,yy))
        c.tap(base+540,yy,label)
    c.tap(base+180,380,'AutoBoot',True)
    c.put('In',base+180,420,Label='RESET')
    c.wire((base+180,380),(base+300,380))
    c.wire((base+180,420),(base+300,420))
    c.put('Or',base+300,380,wideShape='true')
    c.wire((base+380,400),(base+540,400))
    c.tap(base+540,400,'AutoReset')
    for i,(label,net,bits) in enumerate([('Loading','AutoLoad',1),('Load_Address','AutoAddr',32),
                                        ('Load_Data','AutoData',32)]):
        y=560+i*100
        c.tap(base+180,y,net,True)
        c.wire((base+180,y),(base+360,y))
        c.put('Out',base+360,y,Label=label,Bits=bits,intFormat='hex')
    for i,r in enumerate(watch):
        y=940+i*100
        c.tap(base+180,y,'Dbg'+str(r),True)
        c.wire((base+180,y),(base+360,y))
        c.put('Out',base+360,y,Label='x'+str(r),Bits=32,intFormat='decSigned')
    c.test(base+60,-160,'Program_Check',test_program(trace,watch))
    make_loader([t[0] for t in trace]+[0],out/LOADER)
    c.save(out/AUTO)
    # 保留子模块和自动顶层，避免误点同目录中的未接加载器版本。
    files[TOP].unlink()
    return out/AUTO


def verify(java,jar,top):
    for name,case in [(LOADER,'Loader_Check'),(AUTO,'Program_Check')]:
        print(f'Digital 正在验证 {case} ...',flush=True)
        run=subprocess.run([java,'-Djava.awt.headless=true','-Dfile.encoding=UTF-8','-cp',str(jar),
                            'CLI','test','-circ',str(top.parent/name),'-verbose'],cwd=top.parent,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        print(run.stdout.rstrip(),flush=True)
        check(run.returncode==0 and case+': passed' in run.stdout.splitlines(),f'{case} 未通过。请核对上面的 Digital 输出。')


def read_input(p):
    data=p.read_bytes()
    if data.startswith((b'\xff\xfe',b'\xfe\xff')):
        return data.decode('utf-16')
    try:
        return data.decode('utf-8-sig')
    except UnicodeDecodeError:
        return data.decode('gb18030')


def main():
    a=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('source',type=Path,nargs='?',help='汇编或逐行机器码文本，默认 program.txt')
    a.add_argument('--root',type=Path,default=Path.cwd(),help='包含 components 的工程根目录')
    a.add_argument('--out',type=Path,default=Path.home()/'DigitalRuns',help='在此目录下创建全新运行目录')
    a.add_argument('--open',action='store_true',help='生成后启动 Digital 并打开运行副本')
    a.add_argument('--check',action='store_true',help='使用 Digital 实际仿真，核对装载与 CPU')
    a.add_argument('--fast',action='store_true',help='只在运行副本里将自制 32 位寄存器换成 Digital Register')
    a.add_argument('--watch',default='x1,x2,x3,x4,x5',help='显示 1 到 5 个寄存器，用逗号隔开，或 none 关闭')
    a.add_argument('--hz',type=int,default=2,help='实时时钟频率，默认 2 Hz，0 为手动时钟')
    a.add_argument('--asm-only',action='store_true',help='只输出机器码和对照表，不需要 Digital 工程')
    a.add_argument('--jar',type=Path,help='Digital.jar 所在位置，默认工程的 Digital/Digital.jar')
    a.add_argument('--java',default='java',help='Java 程序或绝对路径')
    args=a.parse_args()
    if args.asm_only and (args.open or args.check or args.fast):
        a.error('--asm-only 不能与 --open、--fast、--check 同时使用。')
    root=args.root.resolve()
    if not args.asm_only:
        check((root/'components'/TOP).is_file(),f'没有找到 {root/"components"/TOP}。请先进入项目根目录。')
    check(0<=args.hz<=1000000,'时钟频率需要在 0 和 1000000 之间。')
    watch=[] if args.watch.lower()=='none' else [reg(r.strip().lower()) for r in args.watch.split(',')]
    check(len(watch)<=5 and 0 not in watch and len(set(watch))==len(watch),'--watch 可填 1～5 个不同的 x1～x31，或 none。')
    jar=(args.jar or root/'Digital'/'Digital.jar').resolve()
    java=shutil.which(args.java)
    if args.check or args.open:
        check(jar.is_file(),f'找不到 {jar}，可用 --jar 手动指定。')
        check(java is not None,'找不到 Java，请用 --java 指定 java.exe。')
        java=str(Path(java).resolve())
    p=args.source or root/'program.txt'
    if args.source is None and not p.exists():
        with p.open('x',encoding='utf-8-sig') as f:
            f.write(EXAMPLE)
        print(f'首次运行，已创建示例文件 {p}')
    check(p.is_file(),f'没有找到源程序 {p}')
    source=read_input(p)
    rows=assemble(source)
    trace,regs,listing=simulate(rows,watch)
    unknown=[rows[i][1] for i,t in enumerate(trace) if t[2] is None]
    if unknown:
        print(f'注意：从第 {unknown[0]} 行起存在未初始化的寄存器。相关结果用 X 跳过比较。可先用 li 或 addi 初始化。')
    words=[w for w,_ in rows]+[0]
    target=args.out.expanduser().resolve()
    check(not target.is_relative_to(root/'components'),'请将输出放在 components 之外，避免重名电路。')
    target.mkdir(parents=True,exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix=datetime.now().strftime('CPU_%Y%m%d_%H%M%S_'),dir=str(target)))
    print(f'独立运行目录  {out}',flush=True)
    (out/'source.txt').write_text(source,encoding='utf-8-sig')
    (out/'listing.txt').write_text(listing,encoding='utf-8-sig')
    (out/'program.bin').write_bytes(b''.join(struct.pack('<I',v) for v in words))
    (out/'program.hex').write_text(''.join(f'{v:08X}\n' for v in words),encoding='ascii')
    print(f'汇编完成，{len(rows)} 条指令，另附一个全零结束字。')
    summary='  '.join(f'x{r}={signed(v)}' for r,v in enumerate(regs) if r and v is not None)
    if summary:
        print('汇编器预计  '+summary)
    if args.asm_only:
        return
    top=build_cpu(root/'components',out,trace,watch,args.hz,args.fast)
    print('电路模式  '+('快速（仅副本使用内置 32 位寄存器）' if args.fast else '保留自制寄存器'))
    print(f'打开电路  {top}')
    print('启动仿真后，先复位 1 拍，再装载 '+str(len(words))+' 拍，Loading 变 0 后自动取指，最后 Blocked = 1。')
    if args.hz==0:
        print('已选择手动时钟，每次 0 → 1 前进一步。')
    if args.check:
        verify(java,jar,top)
    if args.open:
        gui=Path(java).with_name('javaw.exe')
        subprocess.Popen([str(gui) if gui.exists() else java,'-jar',str(jar),str(top)],cwd=top.parent)
        print('已请求打开 Digital，在新窗口点击播放三角即可。')


if __name__=='__main__':
    try:
        main()
    except (ValueError,OSError,ET.ParseError) as exc:
        sys.exit(f'未完成。{exc}')
    except KeyboardInterrupt:
        sys.exit('已取消。')
