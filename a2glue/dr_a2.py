"""a2(d,0,oo) in ordinary dimensional regularization from IBP + masters (he6 programs dr_red.py, masters of j2_dr.py), against the d-dimensional integral of the glued density."""
import sys; from dr_red import *; from polys_b import table1; from objs import geo,tokens,numer; import mpmath as mp
from mpmath import gamma,mpf,quad; mp.mp.dps=25
def F221(d):
    def f(x,y): a2=x*(1-y);a3=x*y;a4=1-x;U=a2*a3+a2*a4+a3*a4;P=(a2+a3)*(a3+a4)*(a2+a4)/U; return x*a2*a3*U**(-d/2)*P**(d-5)
    return gamma(5-d)*quad(f,[0,.5,1],[0,.5,1])
J1=lambda a,b,d:gamma(a+b-d/2)*gamma(d-2*a-b)/(gamma(b)*gamma(d-a-b)); G1=lambda d:gamma(d/2-1)**2*gamma(2-d/2)/gamma(d-2)
def labels(x,d):
    V,m2=geo(x); out={}
    for l,c in numer('p',tokens(x),V,m2):
        f=sum(Q(v)*d**i for i,v in enumerate(c))*(-1)**(sum(l)%2)
        if x=='2a': out[(l[0],l[1],l[3],l[4],l[5])]=out.get((l[0],l[1],l[3],l[4],l[5]),Q(0))+f; continue
        # geometry: line5=(k2+p)^2 massless = D2-1 as Euclid (k2+p)^2+1-1 -> numerator power -l5 of (P4-1)
        assert l[5]<=0; poly={(l[0],l[1],l[3],l[4],0):f}
        for _ in range(-l[5]):
            q={}
            for m,z in poly.items(): k=(*m[:4],m[4]-1); q[k]=q.get(k,Q(0))+z; q[m]=q.get(m,Q(0))-z
            poly=q
        for m,z in poly.items(): out[m]=out.get(m,Q(0))+z
    return {l:v for l,v in out.items() if v}
fl=lambda q:mpf(q.numerator)/q.denominator
for e in map(Q,sys.argv[1:]):
    d=4-2*e; T={x:labels(x,d) for x in ('2a','2b')}; T['F']={(0,0,2,2,1):Q(1)}; R=reduce(sorted({l for t in T.values() for l in t}),d); D=fl(d); g=gamma(1+fl(e))
    cls=lambda m:'T2' if m[:2]==(0,0) and sorted(m[2:])==[0,1,1] else 'S' if m==(1,1,0,2,0) else 'S1' if m==(1,1,0,1,0) else 'M' if m[:2]==(0,0) and sorted(m[2:])==[1,1,2] else 'N' if m==(0,0,1,1,1) else m
    def comb(t):
        r={}
        for l,x in t.items():
            for m,y in R[l].items(): c=cls(m); r[c]=r.get(c,mpf(0))+fl(x)*fl(y)
        return r
    T2=gamma(1-D/2)**2; f=comb(T['F']); mk=[k for k in f if k!='T2']; assert len(mk)==1,f; mk=mk[0]; M=(F221(D)-f['T2']*T2)/f[mk]; vals={'T2':T2,'S':G1(D)*J1(2-D/2,2,D),'S1':G1(D)*J1(2-D/2,1,D),mk:M}
    def val(n): r=comb(T[n]); assert all(k in vals or abs(v)<1e-15 for k,v in r.items()),r; return sum(v*vals[k] for k,v in r.items() if k in vals)
    N=8*(D-1)*(D-2); one=lambda t,k,par:sum(mpf(int(z.numerator))/int(z.denominator)*D**ee[0]*J1(par[0]-i,par[1]-j,D) for (i,j),c in table1(t,par,k).items() for ee,z in c.terms() if par[1]-j>0)
    F21=one(['a0',3,'a0'],'p',(1,2))/N; Fp=one(['a0',3,'m',3,'a0'],'p',(1,3))/N; F11=one(['a0',3,'a0'],'t',(1,2))/8; m1=one(['a0',3,'a0'],'S',(1,1))/4
    a2=(val('2a')+val('2b'))/N-m1*Fp-F11*F21; V=2*(D-2)/D*gamma(2-D/2); S1=-4*J1(1,2,D); j1=F11-V-S1
    print('d',d,'F2a',mp.nstr(val('2a')/N,10),'F2b',mp.nstr(val('2b')/N,10),"F,F',F11,m1",*[mp.nstr(z,10) for z in (F21,Fp,F11,m1)],'\n   a2(d) =',mp.nstr(a2,12),' j1 F =',mp.nstr(j1*F21,12),' so interior must be',mp.nstr(a2+j1*F21,12),flush=True)
