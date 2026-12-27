"""Integer data of the system for Lean."""
from lib import *
from a2f import trunc_rows
import store
D,P,A=mat('D'),mat('P'),mat('A'); lam=[r(x) for x in J['lam']]; C=mat('C')
G=[f for x in D for y in x.values() for f,_ in y.m.factor()[1] if len(f)>20][0]
def pos(f): return f
FAC=[t,s,s+1,s+2,s+4,s+16]
for rows in (D,P):
    for v in rows:
        for x in v.values():
            for f,_ in x.m.factor()[1]:
                if f not in FAC and -f not in FAC and f!=G: FAC.append(f)
FAC.append(G)
def ent(x):
    """x = n/(con*prod FAC^e), con>0"""
    m=x.m; e=[]
    for f in FAC:
        k=0
        while m//f*f==m: m=m//f;k+=1
        e.append(k)
    c=int(m.leading_coefficient()); assert m==c*one
    n=x.n
    if c<0: n,c=-n,-c
    while e and e[-1]==0: e.pop()
    return (n,c,e)
def dense(p):
    m={}
    for (a,b),c in p.to_dict().items(): m.setdefault(a,{})[b]=int(c)
    if not m: return []
    return [[m.get(a,{}).get(b,0) for b in range(max(m.get(a,{-1:0}))+1)] for a in range(max(m)+1)]
dE=[{b:ent(x) for b,x in v.items()} for v in D]; pE=[{b:ent(x) for b,x in v.items()} for v in P]
aE=[]
for i in range(29):
    m=one
    for x in list(A[i].values())+([lam[i]] if lam[i].n else []): m=lcm(m,x.m)
    e=ent(R(one,m)); 
    assert e[0]==one; aE.append((e[1],(e[2]+[0]*6)[:6],{j:x.n*(m//x.m) for j,x in A[i].items()},(lam[i].n*(m//lam[i].m))))
    assert len(e[2])<=6
Ct,q=trunc_rows(D,C)
U=[{a:x.n*(t**4*q//x.m) for a,x in Ct[i].items()} for i in range(3)]
T4q=t**4*q; qE=ent(R(one,T4q)); assert qE[0]==one
for i in range(3,29):
    U.append({a:x.n*(T4q//x.m) for a,x in C[i].items()})
KM=[m['k'] for m in J['masters']]+[0,0]; ORD=KM[:36]+[3,3]
if __name__=='__main__':
    print('factors',[str(f)[:60] for f in FAC]); print('q',q.factor()); 
    print('qE',qE[1:]); print('A rows',[(a[0],a[1]) for a in aE][:6]); print('lam',[i for i in range(29) if aE[i][3]]); print('k',KM)
