"""low-precision values at d=4 by scale integration and the trapezoidal rule (long double)"""
import sys,numpy as np,math; from dens import *
LD=np.longdouble
def comp(P,ctxnames):   # polynomial -> function at d=4
    r={}
    for e,c in P.to_dict().items():
        e=list(map(int,e)); k=e.pop(); r[tuple(e)]=r.get(tuple(e),0)+c*4**k
    items=[(e,LD(int(c.p))/LD(int(c.q))) for e,c in r.items() if c!=0]
    def f(vals):
        pw={}
        def p(i,k):
            if (i,k) not in pw: pw[i,k]=vals[i] if k==1 else p(i,k-1)*vals[i]
            return pw[i,k]
        s=LD(0)
        for e,c in items:
            t=c
            for i,k in enumerate(e):
                if k: t=t*p(i,k)
            s=s+t
        return s
    return f
def bydeg(z,Sn):
    """split M by scale degree q = sum nu - 4 - (r-degree) + (deg of K1=delta)"""
    ix={n:names.index(n) for n in('r00','r01','r11','K1')}; r={}
    for e,c in z['M'].to_dict().items():
        q=Sn-4-sum(int(e[ix[n]]) for n in('r00','r01','r11'))+int(e[ix['K1']]); r.setdefault(q,{})[e]=c
    return {q:C.from_dict(v) for q,v in r.items()}
def prep(ts):
    out=[]
    for z in ts:
        Sn=sum(z['nu'].values()); dg=bydeg(z,Sn); assert min(dg)>=0,(z['name'],sorted(dg))
        out.append((z,{q:comp(P,names) for q,P in dg.items()},{n:(comp(a,AN),comp(b,AN)) for n,(a,b) in z['v'].items()},[comp(U,AN) for U in z['Us']],[(comp(a,AN),comp(b,AN)) for a,b in z['E']]))
    return out
def dens_scale(pr,al):   # al: 5 arrays (weights alpha^nu included); returns scale-integrated density, sum of degree-0 parts, abs sum
    S=0;c0=0;mag=0
    for z,dg,vs,Us,E in pr:
        w=LD(z['sign'])*(LD(1)/LD(2) if z['c']!=1 else 1)
        for n,k in z['nu'].items(): w=w*al[AN.index(n)]**k
        for Uf in Us: w=w/Uf(al)**2
        vals=[LD(0)]*len(names)
        for n,(a,b) in vs.items(): vals[names.index(n)]=a(al)/b(al)
        En=sum(a(al)/b(al) for a,b in E)
        for q,f in dg.items():
            c=w*f(vals)
            if q==0: c0=c0+c; t=-c*np.log(En)
            else: t=c*math.gamma(q)/En**q
            S=S+t; mag=mag+abs(t)
    return S,c0,mag
def integrate(ts,lines,h,Rb,m=1):
    pr=prep(ts); n=len(lines); xs=np.arange(-Rb,Rb+h/2,h).astype(LD); tot=0; bad=0
    g=np.meshgrid(*[xs]*(n-2),indexing='ij') if n>2 else []
    for x0 in xs:
        l=[np.full(g[0].shape,x0)]+list(g); al=[LD(0)]*5; al[AN.index(lines[0])]=np.ones_like(g[0]); 
        for i,q in enumerate(lines[1:]): al[AN.index(q)]=np.exp(l[i])
        with np.errstate(all='ignore'): S,c0,mag=dens_scale(pr,al)
        ok=np.isfinite(S)&(abs(S)>1e-16*mag); tot+=np.sum(np.where(ok,S,0)); 
    return float(tot*h**(n-1))
def job(a):
    k,f,h,Rb=a; ts=globals()[f](k); ln=['a0','a1','a3','a4']+(['a5'] if f=='f2a' else []); return a,integrate(ts,ln,h,Rb)
if __name__=='__main__':
    import multiprocessing; mp=multiprocessing.get_context('fork')
    J=[('t','f2b',h,R) for h in(1.,.7,.5) for R in(20,28)]+[('S','f2b',h,R) for h in(1.,.7) for R in (20,28)]+[(k,'f2a',h,R) for k in 'tS' for h,R in ((1.,18),(1.,24),(.8,20))]
    with mp.Pool(12) as p:
        for r in p.imap_unordered(job,J): print(r,flush=True)
