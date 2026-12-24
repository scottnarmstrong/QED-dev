"""Absolute coefficients: three-loop D faces = kappa * J(label) * F2_1 ; F1_2 two-soft faces = sum kappa' J(label) ; one-soft ones too."""
from eik import *
from softC import means
from math import factorial
labs1=[(a,b) for a in (1,0,-1) for b in (2,1,0,-1)]
A96={(0,1):128,(1,1):96,(-1,2):-64,(0,2):-160,(1,0):-64}   # F2_1 raw labels, d=4
def kappa(x,k,inner,vg,lab):
    f=F_.setdefault(x,Fam(x)); M,pr,pb,rest=table(f,els(f)[k],inner,16,1,seed=9); nu={e:f.nu[e] for e in vg}; rows=[]; e0=eik(lab,nu,vg,pr[0]); G=1
    for e in vg: G*=factorial(nu[e]-1)
    for v,p_ in zip(M,pb):
        E_,U=means('1a',(1,2),[p_[inner[0]],p_[inner[1]]],4); rows.append([E_(l) for l in labs1]+[v[0]*U%PP*U%PP*iv(e0)%PP])
    s,ok,r=lsolve(rows); L={labs1[i]:rr(v) for i,v in s.items() if v}; return ok,L
for a in (('j','D',(2,5),{3:(0,),4:(0,1)},{3:2,4:2}),('g','D',(2,5),{3:(0,),4:(0,1),6:(1,)},{3:1,4:2,6:1}),('b','D',(2,6),{3:(0,),4:(0,1),5:(1,)},{3:1,4:1,5:2}),('h','D',(2,5),{3:(0,),4:(0,1)},{3:3,4:1}),('h','E',(1,4),{3:(0,),5:(0,2)},{3:3,5:1})):
    ok,L=kappa(*a); print('f3'+a[0],a[1],'label',a[4],'inner = kappa*J*[',L,']',ok,flush=True)
# F1 side: two-loop families embedded (lines: 0,1 photons, 3,4,5 electrons, 2 tadpole with nu 3)
src_=open('low_m.py').read(); K_=dict(b=({3:(0,),4:(0,1)},[{3:2,4:2},{3:3,4:1},{3:1,4:3}],(3,4)),a=({3:(0,),4:(0,1),5:(1,)},[{3:1,4:2,5:1},{3:2,4:1,5:1},{3:1,4:1,5:2}],(3,4,5)))
exec(src_[:src_.index('c,k=sys.argv')])
for c in 'ba':
    f=F2x(c,'t'); vg,labs,el=K_[c]; e=IRel(f,(0,1),el); M,pr,pb,rest=table(f,e,(2,),1,10,seed=4); nu={q:f.nu[q] for q in vg}; G=1
    for q in vg: G*=factorial(nu[q]-1)
    t2=pb[0][2]; rows=[[eik(l,nu,vg,p_) for l in labs]+[v*t2%PP*t2%PP*iv(8)%PP] for p_,v in zip(pr,M[0])]
    s,ok,r=lsolve(rows); print('F1[f2'+c+'] two-soft face: parent',nu,'ok',ok,[(labs[i],rr(v)) for i,v in s.items()])
from softIn import Jval,EV_md,onel,P1,mp
from fractions import Fraction as Fr_
v0=[((1,1),1536),((1,0),-512),((0,2),-3584),((0,1),1792),((-1,2),-1280)]
for g in ((mp.mpf('.09'),mp.mpf(49)),(mp.mpf('1e-4'),mp.mpf(10)**6),(mp.mpf('.5'),mp.mpf(30))):
    ev=EV_md(g); print('int(v0)/F2_1raw',mp.nstr(sum(c*Jval(l,ev) for l,c in v0)/onel('',P1,ev,4),18))
