"""Own symbolic-d traces (gamma algebra on strings) of lower graphs with chosen unit (mass) insertions; F2 projection 'p' and F1 projection 't'."""
from core import *
from flint import fmpq_mpoly_ctx,fmpq,Ordering
class Graph:
    """momenta list: letters -> coefficient vectors over loop momenta (and p); vertices: photon index ints or 'I' (unit insertion)"""
    def __init__(s,nl,seg,vert):
        """seg: list of letters; momentum of letter = p - sum of loops, given as tuple of loop indices"""
        s.nl=nl; s.seg=seg; s.vert=vert
        names=['d']+[f'D{i}' for i in range(20)]
        s.pairs=[(i,j) for i in range(nl) for j in range(i,nl)]
        s.R=fmpq_mpoly_ctx.get(['d']+[f's{i}{j}' for i,j in s.pairs]+[f's{i}p' for i in range(nl)],Ordering.lex)
        g=s.R.gens(); s.d=g[0]; s.S={}
        for n,(i,j) in enumerate(s.pairs): s.S[i,j]=s.S[j,i]=g[1+n]
        for i in range(nl): s.S[i,'p']=s.S['p',i]=g[1+len(s.pairs)+i]
        s.one=1+0*s.d; s.S['p','p']=s.one; s.memo={}
    def dot(s,a,b):
        va=[('p',1)]+[(i,-1) for i in a] if a!='p' else [('p',1)]; vb=[('p',1)]+[(i,-1) for i in b] if b!='p' else [('p',1)]
        return sum((x*y*s.S[i,j] for i,x in va for j,y in vb),0*s.d)
    def tr(s,t):
        if len(t)%2: return 0*s.d
        if not t: return 4*s.one
        if t in s.memo: return s.memo[t]
        pos={};best=None
        for i,x in enumerate(t):
            if isinstance(x,int):
                if x in pos:
                    g=i-pos[x]
                    for a,l in ((pos[x],g),(i,len(t)-g)):
                        if best is None or l<best[1]: best=(a,l)
                else: pos[x]=i
        if best:
            i,l=best; u=t[i:]+t[:i]; X=u[1:l]; rest=u[l+1:]; n=len(X)
            r=(-1)**n*s.d*s.tr(X+rest)
            for j in range(n): r+=2*(-1)**(n-1-j)*s.tr((X[j],)+X[:j]+X[j+1:]+rest)
        else:
            for i in range(len(t)):
                if t[i]==t[(i+1)%len(t)]:
                    u=t[i:]+t[:i]; r=s.dot(u[0],u[0])*s.tr(u[2:]); break
            else:
                r=0*s.d
                for j in range(1,len(t)): r+=(-1)**(j-1)*s.dot(t[0],t[j])*s.tr(t[1:j]+t[j+1:])
        s.memo[t]=r; return r
    # algebra elements {string:int/fmpq}
    @staticmethod
    def m(*a):
        r=a[0]
        for b in a[1:]:
            q=defaultdict(lambda:fmpq(0))
            for x,c in r.items():
                for y,e in b.items(): q[x+y]+=c*e
            r=q
        return r
    def T(s,e): return sum((c*s.tr(k) for k,c in e.items() if c!=0),0*s.d)
    def run(s,kind,mupos=None):
        """{sorted electron letters: polynomial numerator}"""
        G=lambda x:{(x,):fmpq(1)}; add=lambda a,b,f=1:{k:a.get(k,fmpq(0))+f*b.get(k,fmpq(0)) for k in {**a,**b}}
        E={():fmpq(1)}; H=add(E,G('p')); S={q:add(E,G(q)) for q in set(s.seg)}; MU,AL=100,101; h=fmpq(1,2); m=s.m
        out=defaultdict(lambda:0*s.d); L=len(s.seg); d=s.d
        sc=lambda e,f:{k:c*f for k,c in e.items()}
        for j in range(L):
            if mupos is not None and j not in mupos: continue
            sl=[s.seg[i] if i<=j else s.seg[i-1] for i in range(L+1)]; vert=list(s.vert[:j+1])+['x']+list(s.vert[j+1:])
            def chain(props):
                M=E
                for i,v in enumerate(vert):
                    if v!='I': M=m(G(MU if v=='x' else v),M)
                    if i<len(props): M=m(props[i],M)
                return M
            Pr=[S[q] for q in sl]; key=tuple(sorted(sl)); V0=chain(Pr); t=s.T(m(H,G(MU),H,V0))
            if kind=='t': out[key]+=t; continue
            out[key]+=t*(-1)*(d-1)**2
            for A,sg in ((AL,-1),('p',1)):
                ga=G(A); B=add(m(G(MU),ga),m(ga,G(MU)),-1)
                out[key]+=s.T(m(add(m(H,B,ga),m(ga,B,H),-1),V0))*(-h)*sg
                for i in range(L+1):
                    Q=list(Pr); Q[i]=sc(m(Pr[i],ga,Pr[i]),h if i<=j else -h)
                    out[tuple(sorted(sl+[sl[i]]))]+=s.T(m(H,B,H,chain(Q)))*(-1)*sg
        return dict(out)
def selfmass(d):
    """on-shell value of Sigma=gamma^a S gamma_a g:  tr((p+1)Sigma)/tr(p+1) as {(a,n):coef}; a power of l^2, n of E"""
    # gamma^a (q+1) gamma_a = -(d-2) q + d ; tr(H q)=4 p.q ; p.q = 1 - l.p = 1-(l^2-E)/2
    return {(0,1):(-(d-2)+d)%P,(1,1):(d-2)*H2%P,(0,0):-(d-2)*H2%P}
