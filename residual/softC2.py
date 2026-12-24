"""f3j soft face C: is the inner on-shell factor (integrated) proportional to F2 of the two-loop rainbow f2b, at generic d?  labels by linear solve, zero test by a small Laporta reduction mod 2^61-1."""
from fac import *
import itertools,time
def means(fam,nu,al,dv):
    V,m2,z,nl=g2(fam); NV=len(V); import sympy as sp
    al=[a if n else 0 for a,n in zip(al,nu)]
    inv_=[(a,b) for a in range(nl) for b in range(a,nl)]+[(a,nl) for a in range(nl)]
    def form(u,v): return [u[p]*v[q]+(u[q]*v[p] if p!=q else 0) for p,q in inv_],-u[nl]*v[nl]
    global _c
    try: RR,YY=_c[fam]
    except (NameError,KeyError):
        Mx=sp.Matrix([form(v,v)[0] for v in V]).inv().T; cc=[form(v,v)[1]+m for v,m in zip(V,m2)]; md=lambda x:int(x.p)*iv(int(x.q))%PP
        def toD(u,v):
            o,c=form(u,v); r=[md(x) for x in Mx*sp.Matrix(o)]; return r,(c-sum(x*y for x,y in zip(r,cc)))%PP
        RR=[[toD(V[i],V[j]) for j in range(NV)] for i in range(NV)]; YY=[toD(V[i],[0]*nl+[1]) for i in range(NV)]
        try: _c[fam]=(RR,YY)
        except NameError: _c={fam:(RR,YY)}
    A=[[sum(al[i]*V[i][p]*V[i][q] for i in range(NV))%PP for q in range(nl)] for p in range(nl)]; b=[sum(al[i]*V[i][p]*V[i][nl] for i in range(NV))%PP for p in range(nl)]
    if nl==1: U=A[0][0]; Ai=[[iv(U)]]
    else: U=(A[0][0]*A[1][1]-A[0][1]**2)%PP; w=iv(U); Ai=[[A[1][1]*w,-A[0][1]*w],[-A[0][1]*w,A[0][0]*w]]
    mu=[(V[i][nl]-sum(V[i][p]*Ai[p][q]*b[q] for p in range(nl) for q in range(nl)))%PP for i in range(NV)]; h2=iv(2)
    G=[[sum(V[i][p]*Ai[p][q]*V[j][q] for p in range(nl) for q in range(nl))*h2%PP for j in range(NV)] for i in range(NV)]; memo={}
    def E(k):
        if not any(k): return 1
        if k in memo: return memo[k]
        i=next(i for i in range(NV) if k[i]); f=list(k); f[i]-=1; r=(m2[i]-mu[i]**2+dv*G[i][i])*E(tuple(f))
        for j in range(NV):
            if f[j]:
                h=list(f); h[j]-=1; e0=E(tuple(h)); s1=YY[j][1]*e0; s2=RR[i][j][1]*e0
                for l in range(NV):
                    if YY[j][0][l] or RR[i][j][0][l]: h[l]+=1; e=E(tuple(h)); h[l]-=1; s1+=YY[j][0][l]*e; s2+=RR[i][j][0][l]*e
                r+=2*f[j]*G[i][j]*(mu[i]*s1+s2)
        memo[k]=r%PP; return memo[k]
    return lambda l:E(tuple(n-x for n,x in zip(nu,l))), U
def lsolve(rows):
    """rows of [A|b] mod P; returns solution (free->0), consistent flag, rank"""
    M=[r[:] for r in rows]; n=len(M[0])-1; r=0; pv=[]
    for c in range(n):
        q=next((i for i in range(r,len(M)) if M[i][c]),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; w=iv(M[r][c]); R=M[r]=[x*w%PP for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: z=M[i][c]; Mi=M[i]; M[i]=[(x-z*y)%PP for x,y in zip(Mi,R)]
        pv.append(c); r+=1
    return {c:M[i][n] for i,c in enumerate(pv)},not any(M[i][n] for i in range(r,len(M))),r
def ibp_reduce(fam,targets,dv,rng=(-3,4),smax=8,dots=5):
    """Laporta with Euclidean labels; returns target vectors in masters"""
    V,m2,z,nl=g2(fam); NV=len(V); import sympy as sp
    inv_=[(a,b) for a in range(nl) for b in range(a,nl)]+[(a,nl) for a in range(nl)]
    form=lambda u,v:([u[p]*v[q]+(u[q]*v[p] if p!=q else 0) for p,q in inv_],-u[nl]*v[nl])
    Mx=sp.Matrix([form(v,v)[0] for v in V]).inv().T; cc=[form(v,v)[1]+m for v,m in zip(V,m2)]; md=lambda x:int(x.p)*iv(int(x.q))%PP
    def toD(u,v):
        o,c=form(u,v); r=[md(x) for x in Mx*sp.Matrix(o)]; return r,(c-sum(x*y for x,y in zip(r,cc)))%PP
    tab={}
    for a in range(nl):
        for bq in range(nl+1):
            q=[int(i==bq) for i in range(nl+1)]; tab[a,bq]=[(j,2*V[j][a],toD(V[j],q)) for j in range(NV) if V[j][a]]
    zero=lambda l:any(all(l[i]<=0 for i in S) for S in z)
    def rel(l,a,bq):
        r={}
        if a==bq: r[l]=dv
        for j,c,(co,c0) in tab[a,bq]:
            if l[j]:
                f=-l[j]*c; h=list(l); h[j]+=1; r[tuple(h)]=(r.get(tuple(h),0)+f*c0)%PP
                for i,x in enumerate(co):
                    if x: h[i]-=1; r[tuple(h)]=(r.get(tuple(h),0)+f*x)%PP; h[i]+=1
        return {k:v%PP for k,v in r.items() if v%PP and not zero(k)}
    def key(l): pos=[i for i in range(NV) if l[i]>0]; return (len(pos),pos,sum(max(0,x) for x in l),-sum(min(0,x) for x in l),l)
    basis={}
    def red(r):
        r=dict(r)
        while True:
            c=[k for k in r if k in basis]
            if not c: return r
            k=max(c,key=key); w=r.pop(k)
            for q,x in basis[k].items():
                y=(r.get(q,0)+w*x)%PP
                if y: r[q]=y
                else: r.pop(q,None)
    pos_need=max(sum(max(0,x) for x in l) for l in targets); neg=max(-sum(min(0,x) for x in l) for l in targets); hi=[max(l[i] for l in targets)+1 for i in range(NV)]
    seeds=[l for l in itertools.product(*[range(-neg if True else 0,h+1) for h in hi]) if not zero(l) and sum(max(0,x) for x in l)<=pos_need and -sum(min(0,x) for x in l)<=neg]
    seeds.sort(key=key)
    for l in seeds:
        for a in range(nl):
            for bq in range(nl+1):
                r=red(rel(l,a,bq))
                if r:
                    k=max(r,key=key); w=PP-iv(r.pop(k)); basis[k]={q:x*w%PP for q,x in r.items()}
    out={}
    for l,c in targets.items():
        if zero(l): continue
        for k,x in red({l:c%PP}).items(): out[k]=(out.get(k,0)+x)%PP
    return {k:v for k,v in out.items() if v},len(seeds)
if __name__=='__main__':
    t=time.time(); nu=(1,1,3,2,0); T2=mg('2b','F2bV0p',SC2b)
    for dv in (987654321987,55555555557):
        f=Fam('j',dv); e=els(f)['C']; blk=(1,2,4,5)
        ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in __import__('sympy').Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T2.items()}
        unk=[l for l in itertools.product(range(-1,2),range(-1,2),range(-1,4),range(-1,3),range(-3,1)) if 2<=sum(l)<=6 and sum(min(0,x) for x in l)>=-3]
        n=len(unk)+4; M,pr,pb,rest=table(f,e,blk,n,1,seed=5); rows=[]
        for (v,),p_ in zip(M,pb):
            E_,U=means('2b',nu,[p_[1],p_[2],p_[4],p_[5],0],dv); rows.append([E_(l)%PP for l in unk]+[v*U%PP*U%PP])
        s,ok,r=lsolve(rows); s={unk[c]:x for c,x in s.items() if x}; print('d',dv,'unknown',len(unk),'rank',r,'consistent',ok,'labels',len(s),round(time.time()-t),flush=True)
        if not ok: continue
        A,_=ibp_reduce('2b',s,dv); B,ns=ibp_reduce('2b',ex,dv); print('  masters inner C',A,'\n  masters F2[f2b]',B,'\n ratios',{(A.get(k,0)*iv(B[k]))%PP for k in B},'seeds',ns,round(time.time()-t),flush=True)
