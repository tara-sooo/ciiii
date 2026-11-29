"""Prime-power local tests for linked congruent-number squareclasses.
Requires congruent_class_sieve.py and congruent_linked_local.py.
All tests necessary, no bounds on Q,s,t. Run: python congruent_prime_power.py
"""
from itertools import product
from collections import Counter
from argparse import ArgumentParser
from congruent_linked_local import run as previous

def table(p,k):
    m=p**k
    ns=next(i for i in range(1,p) if pow(i,(p-1)//2,p)==p-1)
    cls=(1,ns,p,p*ns)
    # Bit 0: nonsquare unit; bit 1: odd valuation; multiplication is XOR.
    types=[(B,D,c) for B,D,c in product(range(4),repeat=3) if not (B&2 and D&2) and (p%8 in (1,7) or not ((B|D|c)&2)) and (not c&2 or (B|D)&2)]
    want=[(B,B,D,D,c,B^D^c,D^c,B^c) for B,D,c in types]
    roots=[[] for _ in range(m)]
    for x in range(m):roots[x*x%m].append(x)
    sq=[i for i in range(m) if roots[i]]
    mask=[[0]*m for _ in range(8)]
    for j in range(8):
        for i,w in enumerate(want):
            for x in sq:mask[j][cls[w[j]]*x%m]|=1<<i
    todo=(1<<len(types))-1
    inv2=pow(2,-1,m)
    def charts():
        for q in range(m):
            for t in range(m):yield q,1,t
        if p%8 in (1,7):
            for s in range(0,m,p):
                for q in range(m):yield q,s,1
            for s in range(0,m,p):
                for t in range(0,m,p):yield 1,s,t
    for q,s,t in charts():
        if p==3 and q%3:continue
        if p%8 in (3,5) and not all(x%p for x in (s,t,q-s,q+s,q-t,q+t)):continue
        A,D,B,C=[roots[v*inv2%m] for v in ((q-s)**2+t*t,(q+s)**2+t*t,(q-t)**2+s*s,(q+t)**2+s*s)]
        if not all((A,D,B,C)):continue
        bs={(s*s-2*((v-u)*inv2%m)**2)%m for u,v in product(A,D)}
        ds={(t*t-2*((v-u)*inv2%m)**2)%m for u,v in product(B,C)}
        for b,d in product(bs,ds):
            a=(b+q*q-s*s+t*t)%m;e=(d+q*q+s*s-t*t)%m
            vals=(a,b,e,d,(b+d)*inv2%m,(a+e)*inv2%m,(a-d)%m,(e-b)%m)
            match=todo
            for j,v in enumerate(vals):
                match &= mask[j][v]
                if not match:break
            todo &= ~match
            if not todo:return set(types)
    return {typ for i,typ in enumerate(types) if not (todo>>i)&1}

def local_class(a,p):
    v=0
    while a%p==0:a//=p;v^=2
    return v | int(pow(a%p,(p-1)//2,p)!=1)

def run(N):
    _,remaining=previous(N)
    counts=Counter();examples={}
    for p,k in ((3,3),(5,3),(7,2),(11,2),(13,2),(17,2),(19,2),(23,2),(29,2),(31,2)):
        T=table(p,k);print('table',p,k,len(T),sorted(T),flush=True)
        new=[]
        for B,D,r,cs in remaining:
            cc=[c for c in cs if tuple(local_class(a,p) for a in (B,D,c)) in T]
            if cc:new.append((B,D,r,cc))
            else:
                counts[p,B==1]+=1;examples.setdefault((p,B==1),(B,D,cs))
        remaining=new
        print('remain',len(remaining),'removed',dict(counts),flush=True)
    print('examples',examples,'first',remaining[:20],flush=True)
    return remaining
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('--max-n',type=int,default=20000);run(ap.parse_args().max_n)
