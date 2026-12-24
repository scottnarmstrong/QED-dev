"""(DR1) facet rays of the bare family density. Run inside a copy of sharp/ (422fb2d): dr1_fan.py fam d
For the parent sector L of the merged density (lines with positive parent power), U, F exact (fan.UF), rays of the normal fan of
Newt(U)+Newt(F) modulo (1..1) (fan.rays), each normalized so that trop F = trop U =: h. Candidate pole hyperplanes of
  int prod a^(nu+delta-1) N U^(-d/2-m) e^(-F/U):   <w,nu> + trop N(w) - m h  -  (d/2) h  +  <w_photons, delta>  =  -k,  k = 0,1,...
d-coefficient -h/2, delta-coefficients w on the photons, integer part at (4,0) = engine order o(w) of the bare merged density
(numerators included, counted at d = 4). A pole hyperplane through (4,0) with d-coefficient 0 needs h = 0 and o(w) <= 0."""
import sys,os,itertools; sys.path.insert(0,'.'); x,d=sys.argv[1:3]; os.environ['DIMD']=d; sys.argv=['scan.py',x,'0','0/1']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import scan_h as Z
from fan import UF,rays,order
f=Z.f; V,m2,nu=f.pr[0],f.pr[1],f.nu; L=f.L; n=len(L)
U,F=UF(V,m2,L)
print('f3'+x,'d',d,'parent lines',L,'nu',[nu[i] for i in L],'photons',[i for i in L if i<3],'|U|',len(U),'|F|',len(F),'min coeff U',min(U.values()),'F',min(F.values()))
R,rk=rays([U,F],n)
def full(w):
    v=[0]*9
    for i,z in zip(L,w): v[i]=z
    return v
out=[]
for w in R:
    o=order(F,w)-order(U,w); w=tuple(z-o for z in w); h=order(U,w); assert order(F,w)==h
    r=Z.tseries(f,(),full(w),1); ob=None if r is None else r[0]
    out.append((h,w,ob))
out.sort()
print('rays',len(R),'(rank',rk,')')
for h,w,ob in out:
    crit=(ob is not None and ob<=0)
    print('  h %3d  dcoef %5s  w %-34s delta-coef %-12s order %4s %s'%(h,str(-h/2),str(w),str(tuple(w[L.index(i)] for i in L if i<3)),ob,
          ('<-- d-COEFFICIENT 0 AND CRITICAL' if h==0 and crit else ('critical' if crit else ''))))
z=[t for t in out if t[0]==0]
print('SUMMARY f3%s d %s: rays %d, with h = 0: %d, of which critical (order <= 0): %d'%(x,d,len(out),len(z),sum(1 for t in z if t[2] is not None and t[2]<=0)))
