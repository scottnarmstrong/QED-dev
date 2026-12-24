"""Soft faces with a one-loop inner block, d=4: inner factor integrated with the model regulators, against F2_1 and the on-shell mass shift m1."""
from softC import *
from res2 import onel,EV_md,P1,S1,Den,mp
import res2
from dens import Den as DD
labs1=[(a,b) for a in (1,0,-1) for b in (2,1,0,-1)]
Dl={}
def J(l,ev):   # regulated value of the label with parent (1,2)
    if l not in Dl: Dl[l]=DD('1a',{l:sp1.Integer(1),(1,2):sp1.Integer(0)}) if l!=(1,2) else DD('1a',{l:sp1.Integer(1)})
    return Dl[l]
import sympy as sp1
from sympy.polys.rings import ring as rg
from sympy import QQ
def Jval(l,ev):
    # E-mean density with parent (1,2): build directly
    if l not in Dl:
        a0,a1=sp1.symbols('a0 a1'); W=a0+a1; g=sp1.Integer(1)
        for v,n in ((a0,1-l[0]),(a1,2-l[1])):
            for _ in range(n): g=sp1.together(-sp1.diff(g,v)+g*(2/W+sp1.diff(a1**2/W,v)))
        k=12; Dl[l]=(sp1.Poly(sp1.expand(sp1.cancel(g*W**k)),a0,a1),k)
    Pl,k=Dl[l]; return sum(mp.mpf(int(c.p))/int(c.q)*ev(i,[j+1],0,k,False) for (i,j),c in Pl.terms())
def rat(v):
    for q in range(1,4000):
        z=v*q%PP; z=z-PP if z>PP//2 else z
        if abs(z)<10**8: return mp.mpf(z)/q
    raise ValueError
def run(x,k,blk):
    f=F_.setdefault(x,Fam(x)); e=els(f)[k]; M,pr,pb,rest=table(f,e,blk,16,5,seed=9); r=rank(M); cols=[list(c) for c in zip(*M)]; out=[]
    # independent columns
    base=[]
    for c in cols:
        if rank(base+[c])>len(base): base.append(c)
    # normalise: combinations with rational label coefficients: reduce the base
    B=[]
    for c in base:
        rows=[]
        for v,p_ in zip(c,pb):
            E_,U=means('1a',(1,2),[p_[blk[0]],p_[blk[1]]],4); rows.append([E_(l) for l in labs1]+[v*U%PP*U%PP])
        s,ok,rk=lsolve(rows); assert ok,(x,k); B.append([s.get(i,0) for i in range(len(labs1))])
    E=[r_[:] for r_ in B]; q=0
    for c in range(len(labs1)):     # echelon -> rational entries
        p_=next((i for i in range(q,len(E)) if E[i][c]),None)
        if p_ is None: continue
        E[q],E[p_]=E[p_],E[q]; w=iv(E[q][c]); E[q]=[z*w%PP for z in E[q]]
        for i in range(len(E)):
            if i!=q: z=E[i][c]; E[i]=[(a-z*b)%PP for a,b in zip(E[i],E[q])]
        q+=1
        if q==len(E): break
    print('f3'+x,k,'inner',blk,'rank',r,flush=True)
    regs=[(mp.mpf('.09'),mp.mpf(49)),(mp.mpf('1e-4'),mp.mpf(10)**6),(mp.mpf('.5'),mp.mpf(30)),(mp.mpf('.01'),mp.mpf(1000))]; evs=[EV_md(g) for g in regs]
    FF=[onel('',P1,ev,4) for ev in evs]; MM_=[onel('',S1,ev,4)/2 for ev in evs]
    for row in E:
        L={labs1[i]:rat(v) for i,v in enumerate(row) if v}; vals=[sum(c*Jval(l,ev) for l,c in L.items()) for ev in evs]
        A=mp.matrix([[FF[0],MM_[0]],[FF[1],MM_[1]]]); s=mp.lu_solve(A,mp.matrix(vals[:2])); err=max(abs(vals[i]-s[0]*FF[i]-s[1]*MM_[i]) for i in (2,3))
        print('   inner row = a F2_1 + b m1: a',mp.nstr(s[0],10),'b',mp.nstr(s[1],10),'defect at two further regulators',mp.nstr(err,3),flush=True)
if __name__=='__main__':
    print('check F2_1 via labels:',[mp.nstr(sum(int(c)*Jval(l,EV_md((mp.mpf('.09'),mp.mpf(49)))) for l,c in {(0,1):128,(1,1):96,(-1,2):-64,(0,2):-160,(1,0):-64}.items())-onel('',P1,EV_md((mp.mpf('.09'),mp.mpf(49))),4),5)])
    for a in (('j','D',(2,5)),('g','D',(2,5)),('b','D',(2,6)),('b','E',(2,6)),('h','D',(2,5)),('h','C',(1,4))):
        try: run(*a)
        except Exception as x_: print(a,'failed',type(x_).__name__,x_)
