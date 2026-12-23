"""Independent static sanity checks for Model16.maximum_146. Pair with recheck.py."""
from pathlib import Path
import ast, re, hashlib, collections
root = Path(__file__).resolve().parent
def read(name): return (root/name).read_text(encoding="utf-8-sig")
def verify(test,msg):
    if not test: raise ValueError(msg)
def source_only(s):
    # Mask nested block and line comments. Leave strings visible for a conservative scan.
    a=list(s)
    i=depth=0
    while i<len(s):
        if not depth and s.startswith("--",i):
            j=s.find("\n",i)
            if j<0: j=len(s)
            a[i:j]=" "*(j-i)
            i=j
        elif s.startswith("/-",i):
            a[i:i+2]="  "
            depth+=1
            i+=2
        elif depth and s.startswith("-/",i):
            a[i:i+2]="  "
            depth-=1
            i+=2
        else:
            if depth and s[i]!="\n": a[i]=" "
            i+=1
    verify(not depth,"Open block comment")
    return "".join(a)
tree=ast.parse(read("recheck.py"))
orders=[ast.literal_eval(node.iter) for node in ast.walk(tree) if isinstance(node,ast.For)
        and isinstance(node.target,ast.Name) and node.target.id=="name"]
order,=orders
verify(len(order)==len(set(order))==19 and order[-1]=="Maximum","Unexpected module list")
pattern=re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|run_tac|run_cmd|macro|elab|trustCompiler|ofReduceBool|ofReduceNat|decreasing_by)\b|\bset_option\s+(?:debug|warningAsError|linter)")
deps={}
artifact=hashlib.sha256()
for module in order:
    raw=read(module+".lean")
    artifact.update((module+"\0"+raw+"\0").encode())
    body=source_only(raw)
    hits=[(i,s) for i,s in enumerate(body.splitlines(),1) if pattern.search(s)]
    verify(not hits,(module,hits))
    deps[module]=set(re.findall(r"^import\s+(\S+)",body,re.M))
    verify(deps[module]<=set(deps)|{"Std"},("unlisted import",module))
seen=set()
def visit(name):
    if name=="Std" or name in seen:return
    seen.add(name)
    for dep in deps[name]:visit(dep)
visit("Maximum")
verify(seen==set(order),"Rebuild and source dependency closure differ")
print(len(order),"modules reachable from Maximum, only Std external. No proof placeholders, added axioms, native_decide or flagged bypasses in code.")
print("Source SHA-256, UTF-8 normalized LF:",artifact.hexdigest())
field=source_only(read("Field16.lean"))
mul,inv=(int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+',field))
def times(x,y):
    # Multiply binary polynomials, then reduce by X^4+X+1.
    v=0
    for i in range(4):
        if y>>i&1: v^=x<<i
    for i in range(6,3,-1):
        if v>>i&1: v^=19<<(i-4)
    return v
for a in range(16):
    for b in range(16):
        verify(times(a,b)==(mul>>(4*(16*a+b)))&15,(a,b))
    if a:verify(times(a,(inv>>(4*a))&15)==1,"inverse")
points=[(1,x,y) for x in range(16) for y in range(16)]+[(0,1,x) for x in range(16)]+[(0,0,1)]
lower=source_only(read("Lower.lean")).split("def example146",1)[1].split("]",1)[0]
coords=[]
for a,b,c in re.findall(r'\b(?:aff\s+(\d+)\s+(\d+)|inf\s+(\d+)|tip)\b',lower):
    coords.append((1,int(a),int(b)) if a else (0,1,int(c)) if c else (0,0,1))
input_data=(root/"arc146_spec_points.txt").read_text(encoding="utf-8-sig")
original=[tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+),(\d+)\)',input_data)]
verify(coords==original and len(coords)==len(set(coords))==146 and set(coords)<=set(points),"example mismatch")
def dot(p,l):return times(p[0],l[2])^times(p[1],l[1])^times(p[2],l[0])
def inc(p,l):
    if p[0] and l[0]:return times(l[1],p[1])^l[2]==p[2]
    if p[0] and l[1]:return p[1]==l[2]
    if p[1] and not p[0] and l[0]:return p[2]==l[1]
    if p[0] or l[0] or p[1] and l[1]:return False
    return True
for p in points:
    for l in points:
        verify(inc(p,l)==(dot(p,l)==0),(p,l))
counts=collections.Counter(sum(dot(p,l)==0 for p in coords) for l in points)
verify(counts=={2:10,6:42,10:221},"line counts")
print("256 products, 15 inverses, 74529 incidences, original list of 146 points and 273 intersections match.",dict(sorted(counts.items())))


