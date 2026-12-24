# WARNING (2026-12-24): the f2a entries are not converged (p1 uses at most 41 nodes). Values of the laptop session: p0 1.6179976187, p1 0.3720134738, ctCoeff 0.542335844. See totm_ct.py.
"""(TOT-M) at p10d's point m=1.3, mg=1.1, La=4, e=0.9: every factor against plans/p10d; then the actual ctCoeff (on-shell level 1 computed here)."""
from model_point import *
l2,L2=121/169,1600/169; e=.9; x=e*e/(16*math.pi**2); n=int(sys.argv[1]) if len(sys.argv)>1 else 49
if __name__=='__main__':
    o={k:one(k,l2,L2)/NORM[k[0]] for k in ('p0','p1','p2','t0','t1','S0','S1')}
    b={k:twob(k,l2,L2,81)/NORM[k[0]] for k in ('p0','p1','t0','S0')}; a={k:twoa(k,l2,L2,n if k!='p1' else min(n,41),16)/NORM[k[0]] for k in ('p0','p1','t0','S0')}
    F21,dF21,hF21=o['p0'],o['p1'],o['p2']; F11,dF11=o['t0'],o['t1']; m1,S1=o['S0']/2,o['S1']/2
    print('F21,dF21,ddF21/2,F11,dF11,m1,dm1',F21,dF21,hF21,F11,dF11,m1,S1); print('2a',a); print('2b',b)
    print('pi factor: (64 pi^6/e^6) x^3 * 64 =',64*math.pi**6/e**6*x**3*64)
    cmp=lambda nm,v,w: print('%-34s mine %.9e   p10d %.9e   rel %.1e'%(nm,v,w,abs(v/w-1)))
    cmp('m^4 onePv(1,0,0)/(i e) = x F21',x*F21,2.044498289350928e-3); cmp('m^4 onePv(0,1,0)/(i e) = x dF21',x*dF21,4.91961308999197e-3); cmp('m^4 onePv(0,0,1)/(i e) = x ddF21/2',x*hF21,-9.2496048899572e-3)
    cmp('m^8 twoPv s=1 (1,0)/i = e x^2 F22b',e*x*x*b['p0'],6.27071023715452e-05); cmp('  the same, p10d independent',e*x*x*b['p0'],6.27066336627317e-05)
    cmp('m^8 twoPv s=1 (0,1)/i = e x^2 dF22b',e*x*x*b['p1'],-0.0003389332271695794); cmp('  the same, p10d independent',e*x*x*b['p1'],-0.00033893212025452337)
    cmp('m^8 twoPv s=0 (1,0)/i = e x^2 F22a',e*x*x*a['p0'],3.8310691160232444e-05); cmp('  the same, p10d independent',e*x*x*a['p0'],3.8312118949342484e-05)
    cmp('m^8 twoPv s=0 (0,1)/i = e x^2 dF22a',e*x*x*a['p1'],8.802529103328718e-06); cmp('  the same, p10d independent',e*x*x*a['p1'],8.807774140985774e-06)
    d=-x*F11; mu=-x*m1; cmp('delta (level 0) = -x F11',d,-0.00503344); cmp('delta_m (level 0) = -x(F11+m1)',d+mu,-0.03156977)
    F22=a['p0']+b['p0']; dF22=a['p1']+b['p1']
    W=lambda d,mu,dp,mup: x*x*(d*F22+mu*dF22)+x*(mu*mu*hF21+dp*F21+mup*dF21)
    cmp('W/(i), trial level 1',e*W(d,mu,.031,-.047-.031),-2.8592537e-4); cmp('  the same, p10d independent',e*W(d,mu,.031,-.078),-2.8592554e-4)
    # on-shell level 1
    F12=a['t0']+b['t0']; S2=(a['S0']+b['S0'])/2; h1=-m1; h2=-S2-h1*S1; dl=F11**2-F12-h1*dF11; mul=h2-h1*F11
    a3c=-F11*F22+h1*dF22+h1**2*hF21+h2*dF21-F11*(0)+(F11**2-F12-h1*dF11)*F21-F11*h1*dF21
    v=W(d,mu,x*x*dl,x*x*mul); print("level 1: delta'/x^2",dl," mu'/x^2",mul,' h2',h2); print('ctCoeff =',64*math.pi**6/e**6*v,'  (1/64)(a3 - F23) =',a3c/64); print('a2 at this point',F22+h1*dF21-F11*F21)
