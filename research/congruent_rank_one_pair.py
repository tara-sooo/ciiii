from congruent_linked_local import run, character
from congruent_class_sieve import sf_product
from itertools import product
from functools import lru_cache
from math import isqrt

def primes(N):
 return [p for p in range(3,N+1,2) if all(p%d for d in range(2,isqrt(p)+1))]

@lru_cache(None)
def local_geometry(p):
 roots=[[] for _ in range(p)]
 for x in range(p):roots[x*x%p].append(x)
 inv2=pow(2,-1,p);out=[];chi=[character(x,p) for x in range(p)]
 for q,s,t in [(q,1,t) for q in range(p) for t in range(p)]+[(q,0,1) for q in range(p)]+[(1,0,0)]:
  if p==3 and q:continue
  if p%8 in (3,5) and not all(x%p for x in (s,t,q-s,q+s,q-t,q+t)):continue
  A,D,B,C=[roots[v*inv2%p] for v in ((q-s)**2+t*t,(q+s)**2+t*t,(q-t)**2+s*s,(q+t)**2+s*s)]
  if not all((A,D,B,C)):continue
  bs={(s*s-2*((v-u)*inv2%p)**2)%p for u,v in product(A,D)}
  ds={(t*t-2*((v-u)*inv2%p)**2)%p for u,v in product(B,C)}
  for b,d in product(bs,ds):
   a=(b+q*q-s*s+t*t)%p;e=(d+q*q+s*s-t*t)%p
   actual=tuple(chi[x%p] for x in (a,b,e,d,(b+d)*inv2,(a+e)*inv2,a-d,e-b))
   out.append((actual,b,d,(b+t*t)%p,(t*t-d)%p,(d+s*s)%p,(s*s-b)%p))
 return out

@lru_cache(None)
def ec(p,n):
 roots=[[] for _ in range(p)]
 for x in range(p):roots[x*x%p].append(x)
 group=[None]+[(x,y) for x in range(p) for y in roots[x*(x*x-n*n)%p]]
 def add(P,R):
  if P is None:return R
  if R is None:return P
  x,y=P;z,w=R
  if x==z:
   if (y+w)%p==0:return None
   a=(3*x*x-n*n)*pow(2*y,-1,p)%p
  else:a=(w-y)*pow(z-x,-1,p)%p
  X=(a*a-x-z)%p;return X,(a*(x-X)-y)%p
 def mul(k,P):
  R=None
  while k:
   if k&1:R=add(R,P)
   P=add(P,P);k//=2
  return R
 def cl(P):
  if P is None:return (1,1,1)
  x,y=P
  if y:return tuple(character(a,p) for a in (x,x-n,x+n))
  if x==0:return tuple(character(a,p) for a in (-n*n,-n,n))
  if x==n:return tuple(character(a,p) for a in (n,2*n*n,2*n))
  return tuple(character(a,p) for a in (-n,-2*n,2*n*n))
 odd=len(group)
 while odd%2==0:odd//=2
 proj={P:mul(odd,P) for P in group}
 return group,add,mul,cl,proj

def allowed_ratio(n,c,p):
 group,add,mul,cl,proj=ec(p,n%p)
 def chis(a):return tuple(character(v,p) for v in a)
 cp=chis((n,n*c,c));cq=chis((1,n*c,n*c))
 # B=1 D=n; P torsion class when c=2n, P' when c=n.
 swap=c==n
 T=None if swap else (n%p,0)
 PP=[P for P in group if cl(P)==cp];QQ=[P for P in group if cl(P)==cq]
 mod=(len(group)&-len(group))//2
 allowed=set()
 def pair(P,Q):
  E,O=(Q,P) if swap else (P,Q)
  X=add(proj[E],proj[T]);step=mul(2,proj[O]);r=None;k=0;hit=[]
  while True:
   if r==X:hit.append(k)
   r=add(r,step);k+=1
   if r is None:break
  for a in hit:allowed.update(range(a,mod,k))
 def points(L,num,den):
  if not den and not num:return L
  if not den:return [P for P in L if P is None]
  x=n*num*pow(den,-1,p)%p
  return [P for P in L if P is not None and P[0]==x]
 B0,D0,C0=chis((1,n,c));want=(B0,B0,D0,D0,C0,B0*D0*C0,D0*C0,B0*C0)
 for actual,b,d,u,v,w,z in local_geometry(p):
  if not all(a==0 or a==r for a,r in zip(actual,want)):continue
  for P,Q in product(points(PP,u,v),points(QQ,w,z)):
   pair(P,Q)
   if len(allowed)==mod:return mod,allowed
 return mod,allowed

if __name__=='__main__':
 _,rem=run(20000)
 cases=[(D,c) for B,D,r,cs in rem if B==1 and r==1 for c in cs]
 print('rank1 cases',len(cases),flush=True)
 exc=[];narrow=[]
 for n,c in cases:
  M=1;R={0};restrict=[]
  for p in primes(151):
   if n%p==0:continue
   m,A=allowed_ratio(n,c,p)
   if len(A)<m:restrict.append((p,m,sorted(A)))
   Mnew=max(M,m)
   R={k for k in range(Mnew) if k%M in R and k%m in A};M=Mnew
   if not R:exc.append((n,c,p,restrict));print('excluded',exc[-1],flush=True);break
  else:
   if len(R)<M:narrow.append((n,c,M,sorted(R),restrict))
 print('exclusions',exc,'narrow',len(narrow), 'first',narrow[:10])
