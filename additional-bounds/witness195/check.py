"""Independently verify the coordinates by classifying all lines via slope."""
from pathlib import Path
from collections import Counter

powers=[1]
for i in range(14):
    x=powers[-1]
    powers.append((x<<1) ^ (19 if x&8 else 0))
assert set(powers)==set(range(1,16))
def mul(s,x):
    if s*x==0:return 0
    return powers[(powers.index(s)+powers.index(x))%15]
def arc():
    points=[tuple(map(int,row.split())) for row in Path(__file__).with_name('points.txt').read_text('ascii').splitlines()]
    assert len(set(points))==len(points)==195
    assert all(len(p)==3 and all(0<=v<16 for v in p) and next(v for v in p if v)==1 for p in points)
    # affine chart [1:X:Y], line infinity plus 16 slopes and the vertical class
    affine=[(x,y) for t,x,y in points if t==1]
    vals=[195-len(affine)]
    for c in range(16):
        vals.append(sum(x==c for x,y in affine)+int((0,0,1) in points))
        for s in range(16):
            vals.append(sum(y==(mul(s,x)^c) for x,y in affine)+int((0,1,s) in points))
    assert Counter(vals)=={5:13,11:65,13:195}
    print(len(points),len(vals),Counter(vals))
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions.")
    arc()
