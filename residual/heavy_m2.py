from heavy2 import *
m2c=mp.mpf(199)/8-5*mp.pi**2+8*mp.pi**2*mp.log(2)-12*mp.zeta(3); print('two-loop on-shell Zm const (textbook)',mp.nstr(m2c,12),' certificate: 15.831')
def ratio(ep,L):
    dv=4-2*ep; o=heavy(dv); n=G(1+ep); s=mp.exp(-ep*L)
    W1,Q1=[o[k].real*s/n for k in('W1','Q1')]; W2,Q2=[o[k].real*s*s/n**2 for k in('W2','Q2')]
    m1=(3-2*ep)/(ep*(1-2*ep)); m2=-(mp.mpf(9)/2/ep**2+mp.mpf(45)/4/ep+m2c)
    return -m1+W1-Q1, -m2-m1*(W1-Q1)+W2-Q2-Q1*W1+Q1**2
res={}
for L in (0,1,2,3):
    # finite part by Richardson on eps
    f=[ratio(mp.mpf(10)**(-6)*2**(-k),mp.mpf(L)) for k in range(4)]
    print('L',L,'1loop',mp.nstr(f[-1][0],10),'2loop at eps=1e-6,5e-7,..',[mp.nstr(x[1],10) for x in f])
    r=[x[1] for x in f]
    for j in range(1,4): r=[(2**j*r[i+1]-r[i])/(2**j-1) for i in range(len(r)-1)]
    res[L]=r[0]
a=(res[2]-2*res[1]+res[0])/2; print('model Zm2 = %s L^2 + %s L + %s ; cubic check %s'%(mp.nstr(a,10),mp.nstr(res[1]-res[0]-a,10),mp.nstr(res[0],12),mp.nstr(res[3]-3*res[2]+3*res[1]-res[0],3)))
