"""The value of one word as a combination of integrals (E_WORD.json)."""
import sys,json,math,itertools
from fractions import Fraction as Fr
from collections import defaultdict
import importlib.util
sp=importlib.util.spec_from_file_location('chk','@W@/id/dec/word/check.py'); chk=importlib.util.module_from_spec(sp); sp.loader.exec_module(chk)
H,R0,R1,LINES,DEN=chk.H,chk.R0,chk.R1,chk.LINES,chk.DEN
WORD=chk.WORD
M=[[1,0,0],[0,1,0],[0,0,1]]
sg=lambda v:tuple(v) if next(c for c in v if c)>0 else tuple(-c for c in v)
def merged():
    V=[]
    for m,v in LINES:
        x=[m,list(sg(v[:3]+[0]))]
        if x not in V: V.append(x)
    det=lambda a,b,c:a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    U=lambda L:{t:det(*[L[i][1][:3] for i in t])**2 for t in itertools.combinations(range(len(L)),3)}
    for s in chk.D['sectors']:
        T=s['lines']
        if len(T)!=len(V) or any(l[1][3] for l in T): continue
        for p in itertools.permutations(V):
            if [m for m,_ in p]==[m for m,_ in T] and U(p)==U(T): return list(p),s['k']
VAC,RK=merged()
F=[]
for m,v in LINES:
    w=[sum(v[a]*M[a][b] for a in range(3)) for b in range(3)]+[0]
    F.append(VAC.index([m,list(sg(w))]))
DS=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(0,3),(1,3),(2,3)]
def tr(m):
    po={():Fr(1)}
    for a,b in m:
        r=defaultdict(Fr)
        for k,x in po.items():
            for i in range(3):
                for j in range(3):
                    if M[a][i]*M[b][j]: r[tuple(sorted(k+((min(i,j),max(i,j)),)))]+=x*M[a][i]*M[b][j]
        po={k:x for k,x in r.items() if x}
    return po
def conv(R,sh):
    o=defaultdict(lambda:defaultdict(Fr))
    for (r,m),c in R.items():
        for k,x in tr(m).items():
            for a,y in c.items(): o[r,k][a+sh]+=2*x*y if sh else x*y
    o={k:{a:x for a,x in v.items() if x} for k,v in o.items()}; o={k:v for k,v in o.items() if v}
    assert all(x.denominator==1 and a>=0 for v in o.values() for a,x in v.items()); return o
Z0,Z1=conv(R0,0),conv(R1,1)
cnt=lambda m,D:[m.count(x) for x in D]
E=[]; g=defaultdict(dict)
for (m,k),c in H.items():
    for a,x in c.items(): assert x.denominator==1; g[m][a,k]=int(x)
Es=[['s',DEN,cnt(m,DS),[[a,b,x] for (a,b),x in sorted(c.items())],[[0,1]]] for m,c in sorted(g.items(),key=lambda t:(len(t[0]),t[0]))]
def lab(Z):
    o=defaultdict(lambda:defaultdict(Fr))
    for (r,m),c in Z.items():
        f=math.prod(Fr(math.factorial(DEN[i]-1+r[i]),math.factorial(DEN[i]-1)) for i in range(len(r)))
        den=tuple(sum(DEN[i]+r[i] for i in range(len(r)) if F[i]==j) for j in range(len(VAC)))
        for a,x in c.items(): o[den,m][a]+=x*f
    return {k:{a:int(x) for a,x in v.items() if x} for k,v in o.items() if any(v.values())}
L0,L1=lab(Z0),lab(Z1)
if __name__=='__main__':
    ro=lambda L,dn:[['rest',list(k[0]),cnt(k[1],DS[:6]),[[a,x] for a,x in sorted(c.items())],dn] for k,c in sorted(L.items())]
    J=dict(about='s*tableInt = H(s) - H(0) - s H\'(0); coefficients of H; value = coefficient numerator/denominator times the value of the label (dots p_a.p_b without factor 2)',
        word=WORD,sector_s=dict(lines=LINES,dots=DS),sector_rest=dict(lines=VAC,dots=DS[:6]),Hs=Es,H0=ro(L0,[[0,1]]),H1=ro(L1,[[1,2]]))
    J['sector']=chk.W['sector']; J['sector_at_rest']=RK
    assert WORD!='011022'
    json.dump(J,open('@W@/id/dec/word/E_%s.json'%WORD,'w'))
    print(WORD,'merge',F,'rest sector',RK,'| s:',len(Es),'| rest data',len(Z0),len(Z1),'| labels',len(L0),len(L1),'together',len(set(L0)|set(L1)))
