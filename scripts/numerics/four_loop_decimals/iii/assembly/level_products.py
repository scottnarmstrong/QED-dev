"""FinStep/LevProd.lean: the reductions of the products of integrals, from ProductRows.lean and FinStep/Lev.lean."""
import sys,re,math
from level import *
nrm=lambda p: sum(abs(c)<<i for r in p for i,c in enumerate(r)); deg=lambda p: max((len(r) for r in p),default=0)
def padd(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
def pmul(a,b):
    if not a or not b: return []
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): o[i+j]+=x*y
    return o
def pack(p):
    if not p or not any(any(r) for r in p): return None
    n=max(max((i+1 for i,c in enumerate(r) if c),default=1) for r in p); m=max(abs(c) for r in p for c in r); b=m.bit_length()+1; assert b<256 and n<256 and len(p)<256
    x=0; h=1<<(b-1); i=0
    for r in p:
        for c in (list(r)+[0]*n)[:n]: x|=(c+h)<<(b*i); i+=1
    return '0x%x'%(b|n<<8|len(p)<<16|x<<24)
def shape(p):
    """bound and length that loadN finds for a packed polynomial"""
    if not p or not any(any(r) for r in p): return None
    n=max(max((i+1 for i,c in enumerate(r) if c),default=1) for r in p); b=max(abs(c) for r in p for c in r).bit_length()+1
    return len(p)*(1<<(b-1+n))+(1<<31),n
FL=[[[0],[1]],[[0,1]],[[-1,1]],[[-2,1]],[[-4,1]],[[-16,1]],[[1],[2]],[[-6,1]],[[-10,3]],[[-4,3]],[[2,1]],[[4,1]],[[1,2]],[[6,-1,1]],[[-4,5]],[[8,-4,1]]]
FL=FL+[[[2],[1]],[[1],[1]],[[-1],[1]],[[4],[3]],[[2],[3]],[[-2],[-2,1]]]
assert len(FL)==22
FX={'fd 2':16,'fd 3':17,'fd 5':18,'f3 8':19,'f3 10':20,'fm':21,'fd 4':0,'ft 0':1,'ft 1':2,'ft 2':3,'ft 4':4,'ft 16':5}
def unpackp(x):
    w,n,k=x&255,x>>8&255,x>>16&255; y=x>>24; o=[]
    for i in range(k):
        r=[]
        for j in range(n): r.append((y&(1<<w)-1)-(1<<w-1) if w else 0); y>>=w
        o.append(r)
    return o
def to_t(p):
    """{(i,j):c} in d,T -> outer list in t=d-4"""
    n=max(i for i,_ in p)+1; m=max(j for _,j in p)+1; o=[[0]*m for _ in range(n)]
    for (i,j),c in p.items():
        for k in range(i+1): o[k][j]+=c*math.comb(i,k)*4**(i-k)
    return o
class PR:
    def __init__(s,con,exp,num): s.con,s.exp,s.num=con,exp,num     # num {col: outer list}
def fromcls(c): (con,exp),num=cls[c][:2],cls[c][2]; return PR(con,exp,{m:unpackp(x) for m,x in enumerate(num) if x})
def exact(q,R):
    """q list of factor names, R [(label,{(i,j):c})] -> PR with 22 factors"""
    con=1; E=[0]*22
    for f in q:
        if f.startswith('fc'): con*=int(f[3:].strip('()'))
        else: E[FX[f]]+=1
    if con<0: con=-con; R=[(l,{k:-c for k,c in p.items()}) for l,p in R]; raise Exception('sign')
    while E and E[-1]==0: E.pop()
    return PR(con,E,{cols.index(l):to_t(p) for l,p in R})
def ptx(p): return '⟨%d, %s, [%s]⟩'%(p.con,p.exp,', '.join((pack(p.num[m]) or '0') if m in p.num else '0' for m in range(87)))
def sizes(l,w):
    """l: [((con,exp,num),PR)]"""
    K=1; E=[0]*22
    for (c,e,p),r in l:
        K=math.lcm(K,c*r.con)
        for i in range(22): E[i]=max(E[i],(e[i] if i<len(e) else 0)+(r.exp[i] if i<len(r.exp) else 0))
    while E and E[-1]==0: E.pop()
    lo=max(max(len(e),len(r.exp)) for (c,e,p),r in l); E+= [0]*(lo-len(E))
    n=[0]*87; D=0
    for (c,e,p),r in l:
        u,dg=shape(p); u*=K//(c*r.con)
        for i in range(len(E)):
            x=E[i]-(e[i] if i<len(e) else 0)-(r.exp[i] if i<len(r.exp) else 0); u*=nrm(FL[i])**x; dg+=deg(FL[i])*x
        for m,q in r.num.items():
            s=shape(q)
            if s: n[m]+=u*s[0]; D=max(D,dg+s[1])
    J=max(ords)+w+(E[0] if E else 0); return (2*max(n)).bit_length(),D+1,J,K,E
def test(l,w,K,E):
    """largest order of the sum: the failure list"""
    pm=pmul
    def mul(a,b):
        o=[[] for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            for j,y in enumerate(b): o[i+j]=padd(o[i+j],pm(x,y))
        return o
    tot={}
    for (c,e,p),r in l:
        z=[[v*(K//(c*r.con)) for v in x] for x in p]
        for i in range(len(E)):
            for _ in range(E[i]-(e[i] if i<len(e) else 0)-(r.exp[i] if i<len(r.exp) else 0)): z=mul(z,FL[i])
        for m,q in r.num.items():
            s=mul(z,q); t=tot.setdefault(m,[]); t+=[[] for _ in range(len(s)-len(t))]
            for i,x in enumerate(s): t[i]=padd(t[i],x)
    bad=[]
    for m,t in tot.items():
        for i,x in enumerate(t):
            if any(x) and i<ords[m]+w+(E[0] if E else 0): bad.append((m,i)); break
    return bad
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def wrap(s,n=100):
    o=[]; line=''
    for w in re.split(r'(?<=[ ])',s):
        if len((line+w).rstrip())>n: o.append(line.rstrip()); line='  '
        line+=w
    o.append(line.rstrip()); return '\n'.join(o).replace('~',' ')
def products():
    t=open(W+'ProductRows.lean').read(); t1=re.sub(r'\s+',' ',t); o=[]
    for m in re.finditer(r'theorem product(\S+) \{d t : ℝ\} \(h : Gen d t\) : .*? prob.value d t (\d+) =',t1):
        s,k=m[1],int(m[2]); q=re.search(r'def prD%s : List PolyXY := \[(.*?)\]'%s,t1)[1].split(', ')
        R=eval(re.search(r'def prR%s : CombL := (\[.*?\]) /--'%s,t1)[1]); o.append((s,k,q,[(l,{(i,j):c for i,j,c in p}) for l,p in R]))
    return o
if __name__=='__main__':
    P=products(); print(len(P)); by={}
    for k,w,c in lev: by.setdefault(eq.get(k,k),set()).add((w,c))
    body=[]; 
    for s,k,q,R in P:
        (w,c),=by[k]; r=exact(q,R); r2=fromcls(c); l=[((1,[],[[1]]),r),((1,[],[[-1]]),r2)]
        W_,D,J,K,E=sizes(l,w); print(s,k,w,c,W_,D,J,K,E,'bad',test(l,w,K,E))
        body.append(f'/-- The exact reduction of the product `{s}`, in `t = d - 4`. -/\n'+wrap(f'def ex{s} : PRow := {ptx(r)}')+'\n\n'+f'/-- The reduction of the class {c} of labels. -/\n'+wrap(f'theorem red{s} : LabHolds {k} {w} cls{c} := LabHolds.of_exact product{s} (by unfold prD{s}; isFacs) (r := ex{s}) (by~decide~+kernel) (W := {W_}) (D := {D}) (J := {J}) (K := {K}) (E := {E}) (by~decide~+kernel)'))
    txt=HEAD+'''public import QED.FourLoop.SetThree.Num.FinStep.ExactBase
public import QED.FourLoop.SetThree.Num.FinStep.Lev
public import QED.FourLoop.SetThree.Num.ProductRows

/-!
# The reductions of the products of integrals

Generated file. For each of the fifteen products of `ProductRows` the exact relation with its
coefficients in `t = d - 4`, and the check that the reduction in the table `lev` agrees with it up
to the order in the table.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.FinStep

open CtRed

'''+'\n\n'.join(body)+'\n\nend QED.FourLoop.SetThree.Num.FinStep\n\nend\n'
    for l in txt.split('\n'): assert len(l)<=100,l
    open(OUT+'FinStep/LevProd.lean','w').write(txt)
