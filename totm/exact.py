"""EXACT proof (no tolerance) that Lean's integrand of onePv/twoPv is the F2 projection of the bare graphs with n unit insertions.
Step A. Numerators N_dp of my own trace (explicit gamma matrices) are determined exactly as polynomials.
  * rotation invariance -> enough on the frame k1=(a,b,0,0), k2=(c,d,e,0);
  * N_dp has total degree <= D = number of propagators in the word; the lattice {x in N^5, |x|<=D} is unisolvent for that degree;
  * all matrix entries are Gaussian integers (x scale 96); a norm bound shows every float64 operation is exact (< 2^53).
  A candidate in the invariants (from the fit) is compared at every lattice point with ==. Equality there is equality of polynomials.
Step B. sum_dp N_dp prod D^(mx-dp) = Lean numerator: identity in Q[s11,s22,s12,t1,t2], sympy, exact."""
import sys,time
from pointwise import *
from fractions import Fraction
def lattice(nv,D):
    if nv==1: return [(i,) for i in range(D+1)]
    return [(i,)+r for i in range(D+1) for r in lattice(nv-1,D-i)]
nops=lambda t:sum(x[0]=='S' for x in t)
def numer(sk,ins):
    L=1 if sk==1 else 2; nl=len(ROWS[sk]); groups={}
    for m in 'VT':
        for c,t in words(sk,m,ins): groups.setdefault(denpow(t,nl),[]).append((m,c,t))
    out={}
    for dp,ws in groups.items():
        D=max(nops(t) for _,_,t in ws)
        X=np.array(lattice(2 if L==1 else 5,D),float)
        k1=np.stack([X[:,0],X[:,1],0*X[:,0],0*X[:,0]],1)
        ks=[k1] if L==1 else [k1,np.stack([X[:,2],X[:,3],X[:,4],0*X[:,0]],1)]
        # scale: 2 (halves from d/dq and the pair factor give 1/4) ... use 96*4
        SC=96*4
        bound=(2+D)**D*8*4*4**L*12*len(ws)*SC*4
        assert bound<2**53,bound
        qs=[sl(P0+sum(r[i]*ks[i] for i in range(L))) for r in ROWS[sk]]
        val=np.zeros(len(X),complex)
        for m,c,t in ws:
            v=0
            for idx in itertools.product(L4,repeat=L):
                pv=lambda:{'seen':set(),**dict(enumerate(idx))}
                if m=='V':       # 48*(Tzero/48 - 72/48*Tr[PP V0]/4)
                    V=[chain(t,qs,pv(),mu,0,1.) for mu in L4]; v=v+Tzero(V)-18*np.einsum('ab,nba->n',PP,V[0])
                else:
                    for mu in L4:
                        for n in (1,2,3):
                            if mu!=n: v=v+np.einsum('ab,nba->n',Tone(mu,n),chain(t,qs,pv(),mu,n,1.))
            val+=(c*SC/48)*v
        assert np.all(val.imag==0)
        val=val.real; assert np.all(val==np.round(val))
        # candidate polynomial in the invariants, rational fit then exact check
        mon=monos(L,D); i=[dot(ks[0],ks[0]),dot(ks[-1],ks[-1]),dot(ks[0],ks[-1]),ks[0][:,0],ks[-1][:,0]]
        B=np.stack([np.prod([i[q]**e[q] for q in range(5)],axis=0) for e in mon],1); sc=np.abs(B).max(0); sc[sc==0]=1
        co=np.linalg.lstsq(B/sc,val,rcond=1e-13)[0]/sc; ci=[int(round(z)) for z in co]
        Bi=[[int(z) for z in row] for row in B]
        bad=sum(sum(p*q for p,q in zip(row,ci))!=int(w) for row,w in zip(Bi,val)); 
        assert bad==0,('step A fails',dp,bad)
        f=R(0)
        for e,z in zip(mon,ci):
            if z: f+=QQ(z,SC)*s11**e[0]*s22**e[1]*s12**e[2]*t1**e[3]*t2**e[4]
        out[dp]=f; print('   A ok: denominators',dp,'degree',D,'lattice points',len(X),'bound 2^%.1f'%math.log2(bound),flush=True)
    return out
def main(sk,n):
    t0=time.time(); ins=('1',)*n; N=numer(sk,ins)
    q1=s11-2*t1            # q^2-1 for q=p-k1 (mostly minus)
    if sk==1:
        y=-q1; x=-s11; u=x-y; mx=(4,)
        lean={0:y*y*(-64*u*u+96*y-160*x),1:y*(192*x*u+64*u*u+640*x),2:128*y*u*u-192*y*y+1088*x*y-384*y-768*x*x-1920*x}[n]
        lhs=-lean                                    # one photon: mostly-plus denominator = - mostly-minus one
        den=[q1]; ex=max(0,max(dp[0] for dp in N)-4); lhs=lhs*q1**ex; rhs=sum(f*den[0]**(4+ex-dp[0]) for dp,f in N.items())*48
        D=None
    else:
        q2=s22-2*t2; q12=s11+s22+2*s12-2*t1-2*t2
        den=[q1,q12,q2] if sk=='a' else [q1,q12]
        D=[-s11,-s22,-q1,-q12,(-q2 if sk=='a' else -(s11+s22+2*s12))]; mx=(1,1,3,3,3) if sk=='a' else (1,1,4,3,0)
        nm={'a':'F2a','b':'F2b'}[sk]; _,T,rem=target(nm+'V%d'%n); T=T+rem
        lhs=R(0)
        for l,c in T:
            l=list(l)+[0]*(5-len(l)); assert all(li<=m for li,m in zip(l,mx))
            t=R(int(sum(ci*4**i for i,ci in enumerate(c)))*(-1)**(sum(abs(z) for z in l)%2))
            for i in range(5): t*=D[i]**(mx[i]-l[i])
            lhs+=t                                    # = target * prod D^mx
        # Lean integrand/photons = D0*D1*target/48 ; multiply by 48*prod_{el} D^mx ; D0 D1 cancels mx=1
        ex=[max(0,max(dp[i] for dp in N)-mx[2+i]) for i in range(len(den))]   # both sides times den^ex
        for i in range(len(den)): lhs*=den[i]**ex[i]
        rhs=sum(f*math.prod((den[i]**(mx[2+i]+ex[i]-dp[i]) for i in range(len(den))),start=R(1)) for dp,f in N.items())*48*(-1)**sum(mx[2:2+len(den)])
    d=lhs-rhs
    print('sk',sk,'insertions',n,': terms Lean',len(lhs.terms()),'mine',len(rhs.terms()),' difference ==0:',d==0,' control (one coefficient changed) ==0:',lhs+s11-rhs==0,' %.0fs'%(time.time()-t0),flush=True)
for a in sys.argv[1:]:
    sk,n=a.split(','); main(1 if sk=='1' else sk,int(n))
