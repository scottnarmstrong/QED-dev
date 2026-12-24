"""f3b E (soft photon 1): F2_1 component of the hard block (2,6), its remaining function of (0,3,4) against the C1 face of F1[f2a]."""
from eik import *
from softC import means
from softIn import Jval,EV_md,onel,P1,S1,mp,rat,labs1
from fractions import Fraction as Fr
def md(x): x=Fr(x).limit_denominator(5000); return x.numerator*iv(x.denominator)%PP,x
def comp():
    f=F_.setdefault('b',Fam('b')); M,pr,pb,rest=table(f,els(f)['E'],(2,6),16,8,seed=9); cols=[]
    for j in range(len(pr)):
        rows=[]
        for i,p_ in enumerate(pb):
            E_,U=means('1a',(1,2),[p_[2],p_[6]],4); rows.append([E_(l) for l in labs1]+[M[i][j]*U%PP*U%PP])
        s,ok,_=lsolve(rows); assert ok; cols.append([s.get(i,0) for i in range(len(labs1))])
    E=[r[:] for r in cols]; q=0; piv=[]
    for c in range(len(labs1)):
        p_=next((i for i in range(q,len(E)) if E[i][c]),None)
        if p_ is None: continue
        E[q],E[p_]=E[p_],E[q]; w=iv(E[q][c]); E[q]=[z*w%PP for z in E[q]]
        for i in range(len(E)):
            if i!=q: z=E[i][c]; E[i]=[(a-z*b)%PP for a,b in zip(E[i],E[q])]
        piv.append(c); q+=1
    E=E[:q]; evs=[EV_md(g) for g in ((mp.mpf('.09'),mp.mpf(49)),(mp.mpf('1e-4'),mp.mpf(10)**6),(mp.mpf('.5'),mp.mpf(30)))]; ab=[]
    for r in E:
        v=[sum(rat(x)*Jval(labs1[i],ev) for i,x in enumerate(r) if x) for ev in evs]; F=[onel('',P1,ev,4) for ev in evs]; m=[onel('',S1,ev,4)/2 for ev in evs]
        s=mp.lu_solve(mp.matrix([[F[0],m[0]],[F[1],m[1]]]),mp.matrix(v[:2])); print('row -> F2,m',mp.nstr(s[0],15),mp.nstr(s[1],15),'defect',mp.nstr(v[2]-s[0]*F[2]-s[1]*m[2],3)); ab.append((md(str(mp.nstr(s[0],18)))[0],md(str(mp.nstr(s[1],18)))[0]))
    return f,rest,pr,[(sum(c[p_]*a for p_,(a,b) in zip(piv,ab))%PP,sum(c[p_]*b for p_,(a,b) in zip(piv,ab))%PP) for c in cols]
f,rest,pr,uv_=comp(); print('f3b nu',f.nu,'rest',rest)
src_=open('low_m.py').read(); exec(src_[:src_.index('c,k=sys.argv')])
g=F2x('a','t'); print('f2a nu',g.nu)
from forest import raw as raw_
al0=g.eng([0]*9,1)[3]; C1=IRel(g,(1,),(5,))
for p_,(uF,um) in zip(pr,uv_):
    mu=[1]*9
    for l in (0,1,3,4,5): mu[l]=p_[l]*iv(al0[l])%PP
    v,_,_=raw_(g,(C1,),[0]*9,1,2,mu); t2=al0[2]; w=v[1][0]*t2%PP*t2%PP
    e3=eik({5:2},{5:f.nu[5]},{5:(1,)},p_); e2=eik({5:2},{5:g.nu[5]},{5:(1,)},p_)
    print('ratio F2 component / (F1[f2a] C1):',rr(uF*iv(e3)%PP*iv(w)%PP*e2%PP),' mass comp/F2 comp',rr(um*iv(uF)%PP))
