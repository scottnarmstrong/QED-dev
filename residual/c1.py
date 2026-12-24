"""One-photon soft constant: soft factor of the F2 ladder face minus soft factor of F1_1, both schemes (same damping, power 4)."""
from rb import *
from dens import lead
q=lead(Tt.N,[{0:-2,1:-1}]); print('F1_1 soft lead',{k:int(v) for k,v in q.items()},'mm',Tt.mm)
def s1(ev,dv):
    t=mp.mpf(0)
    for e,c in q.items(): t+=mp.mpf(int(c))*dv**e[0]*ev(e[1]+4,[e[2]+Tt.nu[1]-1],4,Tt.mm,True)
    return t/Tt.g/8
def s2(ev,dv): return face(fb['D'],ev,dv)/onel('',P1,ev,dv)
for ep in ('1e-6','1e-9'):
    dv=4-2*mp.mpf(ep); ev=EV_dr(dv); print('DR eps',ep,'s(F1)',mp.nstr(s1(ev,dv),12),"s(F2 face)",mp.nstr(s2(ev,dv),12),'c1 =',mp.nstr(s2(ev,dv)-s1(ev,dv),12),'F1_1-s: ',mp.nstr(oneloop(ev,dv)['F1']-s1(ev,dv),8))
for l in ('1e-3','1e-5','1e-8'):
    ev=EV_md((mp.mpf(l)**2,mp.mpf(10)**24)); print('model lambda',l,'c1 =',mp.nstr(s2(ev,4)-s1(ev,4),12),' s',mp.nstr(s1(ev,4),10))
