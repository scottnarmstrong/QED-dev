"""Lattices over the local ring at h=0. Values at sample points in h -> rational functions -> truncated Laurent series mod p."""
import flint, subprocess, os, random
P=2**61-1
H=(os.getenv('QED_WORK') or os.getcwd()); D=H+'/plans/v/pilot3/'
def run_solve(sys_,req,samples,tag,threads=6,mode='x',basis=None):
    rq=D+'data/'+tag+'.req'; sm=D+'data/'+tag+'.smp'; ou=D+'data/'+tag+'.out'
    open(rq,'w').write('\n'.join(map(str,req))+'\n'); open(sm,'w').write('\n'.join('%s %s'%x for x in samples)+'\n')
    ex=[]
    if basis: ex=[D+'data/'+tag+'.bas']; open(ex[0],'w').write('\n'.join(map(str,basis))+'\n')
    r=subprocess.run([D+'solve',sys_,rq,sm,ou,str(threads),mode]+ex,stderr=subprocess.PIPE,text=True)
    assert r.returncode==0,r.stderr
    return ou,r.stderr
def read_out(fn):
    f=open(fn); ms=list(map(int,f.readline().split()[1:])); eqs=None; res=[]
    for l in f:
        if l.startswith('eqs'): eqs=list(map(int,l.split()[1:])); continue
        if l.startswith('sample'): res.append({}); continue
        x=l.split(); res[-1][int(x[0])]={int(a):int(b) for a,b in (y.split(':') for y in x[1:])}
    return ms,eqs,res
def interp(xs,ys):
    """Newton interpolation mod P -> nmod_poly"""
    n=len(xs); c=list(ys)
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(xs[i]-xs[i-j],-1,P)%P
    r=flint.nmod_poly([0],P)
    for i in range(n-1,-1,-1): r=r*flint.nmod_poly([-xs[i]%P,1],P)+c[i]
    return r
class Rat:
    """rational function reconstruction from fixed nodes with degree check"""
    def __init__(s,xs):
        s.xs=xs; s.n=len(xs); s.M=flint.nmod_poly([1],P)
        for x in xs: s.M*=flint.nmod_poly([-x%P,1],P)
        # Newton divided difference inverses
        s.iv=[[pow(xs[i]-xs[i-j],-1,P) if i>=j and j else 0 for j in range(s.n)] for i in range(s.n)]
    def poly(s,ys):
        n=s.n; c=list(ys)
        for j in range(1,n):
            for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*s.iv[i][j]%P
        r=flint.nmod_poly([0],P)
        for i in range(n-1,-1,-1): r=r*flint.nmod_poly([-s.xs[i]%P,1],P)+c[i]
        return r
    def rec(s,ys):
        """minimal total degree (num,den), None if not determined with 2 spare points"""
        if not any(ys): return flint.nmod_poly([0],P),flint.nmod_poly([1],P)
        f=s.poly(ys); r0,r1=s.M,f; t0,t1=flint.nmod_poly([0],P),flint.nmod_poly([1],P); best=None
        while True:
            dg=(r1.degree() if r1.degree()>=0 else 0)+t1.degree()
            if best is None or dg<best[0]: best=(dg,r1,t1)
            if r1.degree()<=0: break
            q,r=divmod(r0,r1); r0,r1=r1,r; t0,t1=t1,t0-q*t1
        dg,a,b=best
        if dg>s.n-3: return None
        g=a.gcd(b); a=a//g; b=b//g; 
        return a,b
def val(p):
    if p.degree()<0: return 10**6
    c=p.coeffs(); return next(i for i,x in enumerate(c) if int(x))
def series(a,b,lo,K):
    """a/b as list of coefficients of h^lo..h^(lo+K-1)"""
    if a.degree()<0: return [0]*K
    va,vb=val(a),val(b); v=va-vb; assert v>=lo,(v,lo)
    A=[int(x) for x in a.coeffs()][va:]; B=[int(x) for x in b.coeffs()][vb:]; iv=pow(B[0],-1,P); q=[]
    for n in range(K-(v-lo)):
        x=A[n] if n<len(A) else 0
        for j in range(1,min(n,len(B)-1)+1): x-=B[j]*q[n-j]
        q.append(x*iv%P)
    return ([0]*(v-lo)+q)[:K]
def rref_basis(vecs,order):
    """greedy basis of F_p^n from vecs (list of lists) in the given order; returns chosen indices"""
    piv={}; ch=[]
    for i in order:
        v=dict((j,x) for j,x in enumerate(vecs[i]) if x) if not isinstance(vecs[i],dict) else dict(vecs[i])
        while v:
            j=min(v)
            if j in piv:
                c=v[j]
                for k,x in piv[j].items():
                    y=(v.get(k,0)-c*x)%P
                    if y: v[k]=y
                    else: v.pop(k,None)
            else:
                c=pow(v[j],-1,P); piv[j]={k:x*c%P for k,x in v.items()}; ch.append(i); break
    return ch
def ratrec(x,B=None):
    """rational number from residue"""
    from fractions import Fraction as Fr
    x%=P; r0,r1=P,x; t0,t1=0,1; B=B or 2**30
    while r1>=B: q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    if t1==0 or abs(t1)>=B: return None
    return Fr(r1,t1)
