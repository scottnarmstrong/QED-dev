from rb import *
import pickle
from sympy.polys.rings import ring as rg
from sympy import QQ
class TF: pass
def lf(blk0,blocks):
    q,mm,g,nu,L=pickle.load(open(f'lead2a_{blk0}.pkl','rb')); R=rg(['d']+[f'a{i}' for i in range(5)],QQ)[0]; t=TF(); x=TF()
    t.N=R.from_dict({k:QQ(*v) for k,v in q[0].items()}); x.mm,x.g,x.nu,x.L=mm,g,nu,L; t.x=x; t.blocks=blocks; t.soft=None; t.k=0; return t
P_=lf(3,[(1,3,4),(0,2)]); Q_=lf(2,[(0,2,3),(1,4)]); print('P lead',P_.N.as_expr().factor())
def alla(ev,dv):
    n=8*(dv-1)*(dv-2); return {'P':face(P_,ev,dv)/n,'Q':face(Q_,ev,dv)/n}
a2b=mp.mpf(4); 

if __name__=='__main__':
    print('--- DR')
    for e in ('1e-8','1e-10'):
        ep=mp.mpf(e); dv=4-2*ep; g2=mp.gamma(1+ep)**2; ev=EV_dr(dv); fa=sum(alla(ev,dv).values()); fb_=sum(allb(ev,dv).values()); q=oneloop(ev,dv); ct=q['m1']*q['F2m']-q['F1']*q['F2']
        print('eps',e,'eps*faces_a',mp.nstr(ep*fa,12),'J_a = bare-faces:',mp.nstr(4/ep+mp.mpf('15.49333780098726')-fa/g2,12),'| residual faces+CT:',mp.nstr((fa+fb_+ct)/g2,14))
    print('--- model (photon mass l, PV mass L)')
    for l,L in ((1e-2,1e3),(1e-3,1e4),(1e-4,1e5),(1e-5,1e6),(1e-6,1e7),(1e-7,1e6),(1e-5,1e9)):
        ev=EV_md((mp.mpf(l)**2,mp.mpf(L)**2)); fa=sum(alla(ev,4).values()); fb_=sum(allb(ev,4).values()); q=oneloop(ev,4); ct=q['m1']*q['F2m']-q['F1']*q['F2']
        print(l,L,'faces a',mp.nstr(fa,10),'faces b',mp.nstr(fb_,10),'CT',mp.nstr(ct,10),'| residual:',mp.nstr(fa+fb_+ct,12))
    print('a2*16 =',mp.nstr(16*(mp.mpf(197)/144+mp.pi**2/12-mp.pi**2/2*mp.log(2)+3*mp.zeta(3)/4-(mp.mpf(119)/36-mp.pi**2/3)),14))
