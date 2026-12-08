from itertools import permutations
from collections import Counter, defaultdict
from random import Random

N=6
ID=tuple(range(N))

def partitions(n,m=1):
    if n==0:
        yield ()
    else:
        for k in range(m,n+1):
            for t in partitions(n-k,k):
                yield (k,)+t

def cycle_type(p):
    seen=set(); sizes=[]
    for i in range(N):
        if i in seen: continue
        j=i; l=0
        while j not in seen:
            seen.add(j);l+=1;j=p[j]
        sizes.append(l)
    return tuple(sorted(sizes))

def mul(p,q): return tuple(p[q[i]] for i in range(N))
def inv(p): return tuple(p.index(i) for i in range(N))
def transitive(gs):
    seen={0}; queue=[0]
    for i in queue:
        for p in gs:
            j=p[i]
            if j not in seen: seen.add(j);queue.append(j)
    return len(seen)==N

def patterns():
    P=list(partitions(6))
    A=(1,)*6; B=(1,1,2,2); C=(3,3)
    finite=[p for p in P if all(v%2==0 for v in Counter(p).values())]
    assert set(finite)=={A,B,C}
    for g in (0,1):
        for na,nb,nc in [(0,4,0),(1,3,0),(0,3,1)]:
            rem=10+2*g-2*nb-4*nc
            for inf in P:
                cost=N-len(inf)
                if cost>rem or (na+nc and inf in (A,C)): continue
                yield (g,na,nb,nc,inf,rem-cost)

def audit():
    classes=defaultdict(list)
    for p in permutations(range(N)):
        classes[cycle_type(p)].append(p)
    rng=Random(20261208)
    summary=Counter(); witnesses=[]
    for row in patterns():
        g,na,nb,nc,inf,rem=row
        types=[(1,1,2,2)]*nb+[(3,3)]*nc
        if inf!=(1,)*6: types.append(inf)
        types += [(1,1,1,1,2)]*rem
        assert sum(N-len(p) for p in types)==10+2*g
        # Largest conjugacy class last to improve probability. All resulting
        # branch cycles are explicitly verified; random search is only discovery.
        types.sort(key=lambda t:len(classes[t]))
        for _ in range(100000):
            gs=[rng.choice(classes[t]) for t in types[:-1]]
            p=ID
            for q in gs: p=mul(p,q)
            gs.append(inv(p))
            if cycle_type(gs[-1])!=types[-1] or not transitive(gs): continue
            p=ID
            for q in gs:p=mul(p,q)
            assert p==ID and [cycle_type(q) for q in gs]==types
            summary[g,na,nb,nc]+=1
            witnesses.append((row,gs));break
        else:
            raise AssertionError(('no witness discovered',row))
    assert len(witnesses)==34
    assert sum(v for k,v in summary.items() if k[0]==0)==12
    assert sum(v for k,v in summary.items() if k[0]==1)==22
    print('verified single-cover monodromy witnesses:',len(witnesses))
    for k,v in sorted(summary.items()): print(k,v)
    for row,gs in witnesses: print(row,gs)

if __name__=='__main__':audit()
