"""Independent verifier via cross products of every unordered pair."""
from collections import Counter
from itertools import combinations
from pathlib import Path
exp=[1,2,4,8,3,6,12,11,5,10,7,14,15,13,9]
log={x:i for i,x in enumerate(exp)}
def times(a,b):
    if not (a and b):return 0
    return exp[(log[a]+log[b])%15]

def through(P,Q):
    a,b,c=P
    d,e,f=Q
    v=times(b,f)^times(c,e),times(c,d)^times(a,f),times(a,e)^times(b,d)
    u=next(x for x in v if x)
    return tuple(times(x,exp[-log[u]]) for x in v)

A=[tuple(map(int,s.split())) for s in Path(__file__).with_name('points.txt').read_text('ascii').splitlines()]
assert len(A)==len(set(A))==129
assert all(len(p)==3 and all(0<=x<16 for x in p) and next(x for x in p if x)==1 for p in A)
C=Counter(through(p,q) for p,q in combinations(A,2))
print('pair multiplicities',Counter(C.values()))
assert Counter(C.values())=={36:216,10:48}
# Remaining nine lines contain at most one point. Their incidence sum is 129*17-216*9-48*5=9.
assert 129*17-216*9-48*5==273-len(C)==9
