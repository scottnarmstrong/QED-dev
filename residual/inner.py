"""Is the integrated inner factor of the f2b soft face D exactly F2_1 (all d; all regulators)?  And the A-face rest?"""
from rb import *
q=lead(b.N,[{0:-2,2:-1}]) if False else fb['D'].N
def inner(blkmono,ev,dv,other,li):  # integrate over lines li=(photon,electron), group by monomial of the other lines
    g={}
    for e,c in q_.items():
        k=tuple(e[1+i] for i in other); t=mp.mpf(int(c.numerator))/int(c.denominator)*dv**e[0]
        g[k]=g.get(k,0)+t*ev(e[1+li[0]]+b.nu[li[0]]-1,[e[1+li[1]]+b.nu[li[1]]-1],0,b.mm,False)
    return g
q_=fb['D'].N
for dv in (mp.mpf('3.5'),mp.mpf('3.7'),mp.mpf('4.3')):
    g=inner(None,EV_dr(dv),dv,(0,2),(1,3)); f=onel('',P1,EV_dr(dv),dv)
    print('DR d',dv,{k:mp.nstr(v/f,15) for k,v in g.items()})
for r in ((1e-2,1e3),(0.3,7.0)):
    ev=EV_md((mp.mpf(r[0])**2,mp.mpf(r[1])**2)); g=inner(None,ev,4,(0,2),(1,3)); f=onel('',P1,ev,4); print('model',r,{k:mp.nstr(v/f,15) for k,v in g.items()})
# A-face: rest functions integrated; compare with F2_1, F2_1m
q_=fb['A'].N
for name,ev,dv in (('DR3.7',EV_dr(mp.mpf('3.7')),mp.mpf('3.7')),('DR3.9',EV_dr(mp.mpf('3.9')),mp.mpf('3.9')),('model .3,7',EV_md((mp.mpf('.09'),mp.mpf(49))),4),('model .01,1000',EV_md((mp.mpf('1e-4'),mp.mpf(10)**6)),4)):
    fA=face(fb['A'],ev,dv); f=onel('',P1,ev,dv); fm=onel('',P1m,ev,dv); m1=onel('',S1,ev,dv)/2; F1=onel('',Tt,ev,dv)/8
    # block constants: group by rest monomial after dividing
    print(name,'A/F2_1',mp.nstr(fA/f,12),'F2_1m/F2_1',mp.nstr(fm/f,12),'m1',mp.nstr(m1,12),'F1',mp.nstr(F1,12))
