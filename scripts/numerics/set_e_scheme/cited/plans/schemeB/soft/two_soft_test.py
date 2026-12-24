"""Two loops: one-soft faces of F2 (f2a both soft photons, f2b with true on-shell mass insertion) against soft x F2_1(M), pointwise in M."""
import random,sys
from face import *
def F21(fc,M,kind='p'):
    g=Graph(1,[(0,)],[0,0]); N=g.run(kind); d=fc.d; I=fc.ones[M]; r=[0,0,0]
    for key,pol in N.items():
        n=len(key)
        for e,c in pol.to_dict().items():
            v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P
            # names d,s00,s0p: s00=L, s0p=(L-E)/2
            a,b=int(e[1]),int(e[2]); poly={(0,0):1}
            for _ in range(b): poly={(x+i,y+j):(poly[(x,y)]*cf)%P for (x,y) in poly for (i,j,cf) in ((1,0,H),(0,1,P-H))} if False else _mulLE(poly)
            for (x,y),cf in poly.items():
                for i,z in enumerate(I.J(a+x,n-y)): r[i]=(r[i]+v*cf%P*z)%P
    return {((M,i),):x for i,x in enumerate(r) if x}
def _mulLE(poly):
    out=defaultdict(int)
    for (x,y),c in poly.items(): out[(x+1,y)]+=c*H; out[(x,y+1)]+=c*(P-H)
    return {k:v%P for k,v in out.items()}
def reduce_soft(f,d,om=0):
    r=defaultdict(int)
    for (o,a,n),v in f.items():
        if o!=om: continue
        for k,x in v.items(): r[k]=(r[k]+x*rho(a,n,d))%P
    return {k:x for k,x in r.items() if x}
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    d=random.randrange(P); M=random.randrange(P); fc=Face(d,{'h1':M})
    tot=defaultdict(lambda:defaultdict(int)); parts={}
    parts['f2a C']=fc.graph([(0,),(0,1),(1,)],[0,1,0,1],{0:'s',1:'h1'})
    parts["f2a C'"]=fc.graph([(0,),(0,1),(1,)],[0,1,0,1],{1:'s',0:'h1'})
    parts['f2b C2']=fc.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'})
    c=fc.sigma1(M); c={k:(P-v)%P for k,v in c.items()}
    parts['f2b mass']=scale(fc.graph([(0,),(0,)],[0,'I',0],{0:'s'}),c)
    for k,v in parts.items():
        vadd(tot,v); print(k,'orders',sorted({o for (o,a,n) in v}),' log face reduced:',reduce_soft(v,d))
    print('power faces of total:',{o:reduce_soft(tot,d,o) for o in (-1,-2,-3)})
    T=reduce_soft(tot,d); F=F21(fc,M); print('total log face',T); print('F2_1(M)',F)
    k0=next(iter(F)); r=T.get(k0,0)*iv(F[k0])%P; print('ratio',r if r<10**6 else r-P,' proportional:',all(T.get(k,0)==r*F.get(k,0)%P for k in set(T)|set(F)))
