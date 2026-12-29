"""nphead.py: heads of local solutions in the original functions, pairings, kernels over Q"""
from locq import *
S=lambda M:(M.nrows(),M.ncols(),{(i,j):(int(M[i,j].p),int(M[i,j].q)) for i in range(M.nrows()) for j in range(M.ncols()) if M[i,j]!=0})
def heads(O,kmax):
    """for each class of exponents ({(k,l): {(i,column): value}}, number of columns) of the kept solutions"""
    out={}
    for sg,g,w,KS in O.keep:
        H={}; nz={m:[[(j,[(a,x[j,a]) for a in range(w) if x[j,a]!=0]) for j in range(x.nrows())] for x in xs] for m,xs in g.items()}
        for (i,j),r in O.Tinv.items():
            o=order(r); lo=low(r[0]); c=[r[0][t] for t in range(lo,r[0].degree()+1)]
            for m,xs in nz.items():
                for t,y in enumerate(c):
                    k=m+o+t
                    if k>kmax or y==0: continue
                    for l,x in enumerate(xs):
                        q=x[j][1]
                        if q:
                            M=H.setdefault((k,l),{})
                            for a,v in q: M[i,a]=M.get((i,a),0)+y*v
        out[sg]=({q:{k:v for k,v in M.items() if v!=0} for q,M in H.items()},w)
    return out
def pairing(HA,HF,sg):
    """constant of lam.F for the class sg of both"""
    ha,wa=HA.get(sg,({},0)); hf,wf=HF.get(sg,({},0)); sh=-int(2*sg); P=fmpq_mat(wa,wf)
    for (k,l),M in ha.items():
        if l: continue
        byi={}
        for (i,b),v in hf.get((sh-k,0),{}).items(): byi.setdefault(i,[]).append((b,v))
        for (i,a),u in M.items():
            for b,v in byi.get(i,[]): P[a,b]+=u*v
    return P
def kernel(V,rhs):
    """V c = rhs: basis of the kernel, one solution (None if there is none)"""
    r,c=V.nrows(),V.ncols(); M=fmpq_mat(r,c+1)
    for i in range(r):
        for j in range(c): M[i,j]=V[i,j]
        if rhs is not None: M[i,c]=rhs[i]
    R,rk=M.rref() if r else (M,0); piv=[next(j for j in range(c+1) if R[i,j]!=0) for i in range(rk)]; bad=c in piv; pv=[p for p in piv if p<c]; ps=set(pv); fr=[j for j in range(c) if j not in ps]; K=fmpq_mat(c,len(fr))
    for a,j in enumerate(fr):
        K[j,a]=1
        for i,p in enumerate(pv): K[p,a]=-R[i,j]
    q=fmpq_mat(c,1)
    for i,p in enumerate(pv): q[p,0]=R[i,c]
    return K,(None if bad else q)
def place(E,PT):
    """entries of z F' = A F and the point for Local. 1: x = 1 - z; 0+: x = z; 0-: x = -z; inf: x = -1/z; inft: x = 1/t, t = 1 - z"""
    if PT=='0-': Y=fmpq_poly([0,-1]); return {k:(a(Y),b(Y)) for k,(a,b) in E.items()},0
    if PT=='inft': Y=fmpq_poly([1,1]); return {k:red(X*a(Y),b(Y)*Y) for k,(a,b) in E.items()},'inf'
    return E,{'1':1,'0+':0,'inf':'inf'}[PT]
def adjoint(E): return {(j,i):(-a,b) for (i,j),(a,b) in E.items()}
def mat(s):
    m=fmpq_mat(s[0],s[1])
    for (i,j),(a,b) in s[2].items(): m[i,j]=fmpq(a,b)
    return m
