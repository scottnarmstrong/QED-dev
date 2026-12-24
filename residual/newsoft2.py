"""f2b with the new soft term: soft factor = lift of the plain label 1/(D0 D2^2) (undamped), inner factor unchanged."""
import two_k
from two_k import *
def setup():
    b=load('2b','F2bV0p',SC2b); uA={1:1,3:1}; uD={0:-2,2:-1}
    return None,b,None,[Term(b,1,[],None),Term(b,-1,[uA],[(1,3),(0,2)]),Term(b,-1,[uD],[(1,3),(0,2)],soft=1),Term(b,1,[uA,uD],[(1,3),(0,2)],soft=1)]
two_k.setup=setup
src=open('two_int.py').read(); src=src[:src.index("if __name__=='__main__':")]; exec(src)
_,b,_,fb=setup(); fo=fb; x=b
def softsplit(T):   # inner numerator: divide a0^5 a2
    r={}
    for e,c in T.N.items(): assert e[1]==5 and e[3]==1; r[(e[0],0,e[2],0,e[4],0)]=c
    return T.N.ring.from_dict(r)
inn=[softsplit(fo[2]),softsplit(fo[3])]
def value(al):
    # bare and A as before
    s,h0=integrand(b,fo[:2],prep_(b,fo[:2]),al)
    a0,a1,a2,a3=al[:4]; W=a0+a2; V=a1+a3; Phi=a2**2/W+a3**2/V; pre=al[2]**2*al[3]/b.g; h=0
    soft={-3:W**-2.0*(2/W)/2, -2:W**-2.0*((2*a2*W-a2**2)/W**2)/2}       # homogeneous degrees -3, -2 ... in alpha
    for sg,I in zip((-1,1),inn):
        by={}
        for e,c in I.items(): by.setdefault(e[2]+e[4],{})[e]=c
        for dg,P_ in by.items():
            v=num(P_,al)*V**(-2.0-b.mm)
            for ds,S in soft.items():
                q=dg-8+ds+3+4     # inner degree - 8, soft degree, prod alpha^(nu-1) degree 3, four parameters
                if q==0: h=h+sg*pre*v*S; s=s-sg*pre*v*S*np.log(Phi)
                elif q>0: s=s+sg*pre*v*S*G_(q)*Phi**(-q)
                else: h=h+1e9*abs(v)
    return s,h
for n in (61,81,101):
    X,Xc,wX=de(n,2.9); p,y,r=np.meshgrid(range(n),range(n),range(n),indexing='ij')
    al=[Xc[r]*Xc[y],X[r]*Xc[p],Xc[r]*X[y],X[r]*X[p],None]; J=X[r]*Xc[r]*wX[p]*wX[y]*wX[r]
    with np.errstate(all='ignore'): v,h=value(al)
    print('J_b new, quadrature',n,np.nansum(v*J)/48,'scale-invariant part (must vanish)',np.nanmax(abs(h*J)))
# faces in DR
from rb import *
def J12(dv): return mp.gamma(3-dv/2)*mp.gamma(dv-4)/mp.gamma(dv-3)
def innerint(I,ev,dv): return sum(mp.mpf(int(c.numerator))/int(c.denominator)*dv**e[0]*ev(e[2]+b.nu[1]-1,[e[4]+b.nu[3]-1],0,b.mm,False) for e,c in I.items())
def newfaces(ev,dv,J):
    n=8*(dv-1)*(dv-2); k=J/2*2/b.g   # integral of soft function = J(1,2)*Gamma(3)/2 ; 1/g outside
    return k*innerint(inn[0],ev,dv)/n,-k*innerint(inn[1],ev,dv)/n
for ep in (mp.mpf('1e-8'),mp.mpf('1e-10')):
    dv=4-2*ep; ev=EV_dr(dv); g2=mp.gamma(1+ep)**2; D,AD=newfaces(ev,dv,J12(dv)); F=face(fb['A'],ev,dv)/(8*(dv-1)*(dv-2)); F=F if True else 0
    old=allb(ev,dv); q=oneloop(ev,dv); print('DR: D face/(J12*F2_1) =',mp.nstr(D/J12(dv)/q['F2'],15),' J_b new = bare - faces:',mp.nstr((14/ep+39)-(old['A']+D+AD)/g2,12))
for l in ('1e-4','1e-6'):
    reg=(mp.mpf(l)**2,mp.mpf(10)**14); ev=EV_md(reg); Jm=sum(c*ev(i,[j+2-1],0,k,False) for i,j,k,c in ((0,0,2,1),)) ; D,AD=newfaces(ev,4,Jm); old=allb(ev,4); print('model',l,'D face/(J12 F2_1)',mp.nstr(D/Jm/oneloop(ev,4)['F2'],15),'old faces D+AD minus new:',mp.nstr(old['D']+old['AD']-D-AD,12))
dv=4-2*mp.mpf('1e-9'); ev=EV_dr(dv); D,AD=newfaces(ev,dv,J12(dv)); old=allb(ev,dv); print('DR same difference',mp.nstr(old['D']+old['AD']-D-AD,12))
