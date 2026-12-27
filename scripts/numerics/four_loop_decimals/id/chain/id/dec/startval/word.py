"""Start values of the sum of the words."""
from masters import *
import re
H=t['loops']['3'] if isinstance(t['loops'],dict) else t['loops']
def ent3(V,k):
    m=H[V] if V in H else None; 
    if m is None: return P([0]),P([1])
    n_,d_=(P([int(x) for x in y]) for y in m[k]); d_=d_*e**H_p
    if n_==0: return P([0]),P([1])
    g=n_.gcd(d_); n_,d_=n_//g,d_//g
    return (-n_,-d_) if d_.leading_coefficient()<0 else (n_,d_)
H_p=H['p']; H=H['coeff']
wqe={j-wq:x for j,x in ine(Wq).items()}
wl=sorted([(new[i],v(m),{k-v(m):x for k,x in ine(m).items()}) for i,m in Wm.items()],key=lambda z:z[0])
Un={}
for vv,V in enumerate(('V0','V2','V7')):
    for n in range(10):
        x,y=ent3(V,n); z=x*Dn[n]; assert (z%y)==0,(V,n); Un[vv,n]=z//y
KAPPA=64
if __name__=='__main__':
    print('wq',wq,'orders',min(u+nd[b] for b,u,_ in wl)); cof=[Dn[TOP]//Dn[k] for k in range(TOP+1)]
    for vv in range(3):
        for m in range(13):
            x=P([0])
            for b,u,c in wl:
                for j,y in c.items():
                    k=m-u-j
                    if 0<=k<=nd[b]: x+=y*nn[b,vv,k]*cof[k]
            for j,y in wqe.items():
                k=m-wq-j
                if 0<=k<=9: x-=KAPPA*y*Un[vv,k]*cof[k]
            if x!=0: print('fails',vv,m)
    print('q(0)',wqe[0]); 
    src=open('@W@/repo/QED/FourLoop/SetOneD/Num/StartLimitData.lean').read(); print(src[600:1500])
