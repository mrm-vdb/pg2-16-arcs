"""Exact finite certificate for the nonexistence of a size-60 triple blocking set.
Run with standard Python 3, without -O. No external dependencies or data files.
"""
from itertools import combinations_with_replacement

# A row scores a pencil. The columns count two point types (in, out), then
# 7 positive excess multiplicities for each point type, then 28 unordered
# distinct-line pairs by excesses (1,1),(1,2),...,(1,7),(2,2),...,(7,7).
SCORE = {
 5: (0,0, 4,3,-1,0,0,0,0, 0,0,0,0,0,0,0,
     1,1,2,0,-1,0,0, 2,0,0,-1,0,0, 0,1,-1,0,0, 0,0,0,0, 0,0,0, 0,0, 0),
 6: (0,0, -2,0,0,0,2,0,0, -1,0,1,0,0,0,0,
     1,1,1,0,0,0,0, 1,1,-1,0,0,0, 0,-1,-1,-1,0, 1,0,0,0, -1,-1,0, 0,0, 0),
 7: (-5,-2, -4,-2,-2,3,-1,0,-2, -2,-2,4,2,0,-1,3,
     1,2,1,0,1,2,1, 4,-1,-1,1,3,1, 4,0,0,-1,0, 0,0,-1,0, 1,1,1, 2,1, -1),
}
indices = range(7)

def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(1, min(n,top)+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def pencils(m):
    # Apply the derivative inequality of size77.md to primitive multiplicities.
    patterns = set()
    for v in (1,2,4,8):
        for k in range(1, 9//v+1):
            if k*(v+1) < 16//v+1:
                continue
            base = set()
            for roots in partitions(16//v+k, m//v):
                if len(roots) > v*k+1:
                    continue
                if sum(n-1+(n%2 == 0) for n in roots) > 2*k-2:
                    continue
                if v == 2 and k == 4 and roots == (3,3,3,1,1,1):
                    continue # impossible by section 2 of hand-proof.md
                base.add(tuple(v*n for n in roots))
            for _ in range(9-v*k):
                base = {tuple(sorted(r[:i]+(r[i]+1,)+r[i+1:],reverse=True))
                        for old in base for r in [old+(0,)]
                        for i in range(len(r)) if r[i] < m}
                base = {tuple(t for t in r if t) for r in base}
            patterns.update(base)
    return patterns, set(partitions(9,m))

def counts(pattern):
    return tuple(pattern.count(i+1) for i in indices)

def pairs(t):
    return tuple(t[i]*(t[j]-(i==j))//(1+(i==j))
                 for i,j in combinations_with_replacement(indices,2))

def score(m,row):
    assert len(SCORE[m]) == len(row) == 44
    return sum(a*b for a,b in zip(SCORE[m],row))

def local(m,pattern,inside):
    t = counts(pattern)
    zero = (0,)*7
    return score(m, (1,0)+t+zero+pairs(t) if inside else (0,1)+zero+t+pairs(t))

def total(m,t):
    b = tuple((4+i)*t[i] for i in indices)
    a = tuple((13-i)*t[i] for i in indices)
    return score(m, (60,213)+b+a+pairs(t))

def weight(t):
    return sum((i+1)*(i-3)*t[i] for i in indices)

def spectra(m,B,A):
    # Choose one line of maximal excess m. All other lines are partitioned by
    # their intersection point with this line. Add their multiplicities.
    def choices(patterns):
        return {counts(tuple(sorted(q,reverse=True)[1:])) for q in patterns if m in q}
    slots = [choices(B)]*(3+m) + [choices(A)]*(14-m)
    partial = {counts((m,))}
    for j,options in enumerate(slots):
        lo = 93-sum(max(map(weight,q)) for q in slots[j+1:])
        hi = 93-sum(min(map(weight,q)) for q in slots[j+1:])
        partial = {s for t in partial for r in options
                    for s in [tuple(a+b for a,b in zip(t,r))] if lo<=weight(s)<=hi}
    return partial

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for m in (5,6,7):
        B,A = pencils(m)
        minimum = min(local(m,q,inside) for inside,S in [(True,B),(False,A)] for q in S)
        assert minimum >= 0
        all_spectra = spectra(m,B,A)
        remaining = {t for t in all_spectra if sum(t[::2]) > 17}
        maximum = max(total(m,t) for t in remaining)
        assert maximum < 0
        print(m,len(B),len(A),len(all_spectra),len(remaining),minimum,maximum)
