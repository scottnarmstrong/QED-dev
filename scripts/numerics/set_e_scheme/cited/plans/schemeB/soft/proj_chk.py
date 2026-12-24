"""(H3) by hand-size computation: the F2 projector of lower.py/trace2b.py in the symmetric frame p_in=p-q/2, p_out=p+q/2 (p.q=0) on the
covariant basis gamma^mu, p^mu, q^mu (between the on-shell projectors). Exact in d."""
import sys; sys.path.insert(0,'QED-he6/plans/f3jcoef')
import trace2b as T
from trace2b import El,G,E,H,MU,AL,mul,d,h,R
Z=El({})
# V = V0 + q_a V1(a);   index atom MU contracted with the projector; p^mu -> replace gamma_mu in projector by p
def P2(V0,V1,mu):
    r=mul(H,mu,H,V0).tr()*(-1)*(d-1)**2
    for A,sg in ((AL,-1),('p',1)):
        ga=G(A); B=mu*ga-ga*mu
        r+=mul(mul(H,B,ga)-mul(ga,B,H),V0).tr()*(-h)*sg
        if V1 is not None: r+=mul(H,B,H,V1(ga)).tr()*(-1)*sg
    return r
print('P2[gamma^mu] =',P2(G(MU),None,G(MU)).factor())
print('P2[p^mu 1]   =',P2(E,None,G('p')).factor())
# q^mu 1: V1(a)=delta^{mu a}: contract mu with a (transverse): B -> gamma_a gamma_a - gamma_a gamma_a = 0
print('P2[q^mu 1]   = 0 (B=[gamma_a,gamma_a]=0)')
# scalar x gamma^mu with transverse derivative s_a: needs s_a=0 by covariance
