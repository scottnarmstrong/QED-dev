"""loop-basis search for the full term of any family: orders of the monomials on the non-flat rays"""
from gauss import *
from fractions import Fraction as Fr
import itertools,sys
from van import lead
def padd(*ps):
    r={}
    for p in ps:
        for k,c in p.items(): r[k]=r.get(k,0)+c
    return {k:c for k,c in r.items() if c}
def psc(p,c): return {k:v*c for k,v in p.items()} if c else {}
def pmul(p,q):
    r={}
    for a,c in p.items():
        for b,e in q.items(): k=tuple(x+y for x,y in zip(a,b)); r[k]=r.get(k,0)+c*e
    return {k:c for k,c in r.items() if c}
def order(p,w): return min(sum(a*b for a,b in zip(e,w)) for e in p)
class Fam:
    def __init__(s,X,raysfile=None):
        s.X=X; s.FD=FX(X); f=s.FD['f']; s.n=len(s.FD['L']); s.V=[list(v) for v in f['V']]; s.m2=f['m2']; s.NU=list(f['nu'][:s.n]); s.ONE={(0,)*s.n:1}
        s.RAYS=[tuple(map(int,l.split()))[:s.n] for l in open('../../rays/rays/%s.txt'%X)]
    def var(s,i): return {tuple(int(i==j) for j in range(s.n)):1}
    def lin(s,co): return padd(*[psc(s.var(l),c) for l,c in co.items()]) if co else {}
    def block(s,loops,lines,V=None):
        V=V or s.V; M=[[s.lin({l:V[l][a]*V[l][b] for l in lines}) for b in loops] for a in loops]; b=[s.lin({l:V[l][a]*V[l][3] for l in lines}) for a in loops]; k=len(loops)
        def det(I,J):
            if not I: return s.ONE
            r={}
            for t,j in enumerate(J): r=padd(r,psc(pmul(M[I[0]][j],det(I[1:],J[:t]+J[t+1:])),(-1)**t))
            return r
        al=tuple(range(k)); U=det(al,al); adj=[[psc(det(tuple(i for i in al if i!=q),tuple(j for j in al if j!=p)),(-1)**(p+q)) for q in al] for p in al]
        nn=[padd(*[pmul(adj[i][j],b[j]) for j in al]) for i in al]
        return U,adj,nn,padd(pmul(U,s.lin({l:s.m2[l]-V[l][3]**2 for l in lines})),*[pmul(b[i],nn[i]) for i in al])
    def rebase(s,B,shift=(0,0,0),V=None):
        """new momenta u_i = B_i.k + shift_i p"""
        import flint; Bm=flint.fmpq_mat(3,3,[x for r in B for x in r]); out=[]
        if Bm.det()==0: return None
        Bi=Bm.inv()
        for v in V or s.V:
            c=[sum(v[a]*Bi[a,i] for a in range(3)) for i in range(3)]
            if any(z.q!=1 for z in c): return None
            c=[int(z) for z in c]; out.append(c+[v[3]-sum(c[i]*shift[i] for i in range(3))])
        return out
    def atoms(s,V):
        U,adj,nn,F=s.block((0,1,2),range(s.n),V); return {**{'r%d%d'%(i,j):adj[i][j] for i in range(3) for j in range(i,3)},**{'m%d'%i:nn[i] for i in range(3)}},U,F
    def full(s,V,T=None):
        fam=dict(s.FD['f']); fam['V']=V
        if T: fam['T']=T
        return scal(stein(toX(collect(fam)),(0,1,2),*FULL))
    def test(s,V):
        E=s.full(V); at,U,F=s.atoms(V); nm=AN[1:10]; Ms={tuple(map(int,e[1:10])) for e in E.to_dict()}; bad=[]
        for w in s.RAYS:
            oU=order(U,w)
            if order(F,w)<oU: continue
            oA=[order(at[k],w)-oU if at[k] else 0 for k in nm]; b=sum(x*y for x,y in zip(s.NU,w))-2*oU; o=[b+sum(x*y for x,y in zip(m,oA)) for m in Ms]
            if min(o)<0: bad.append((min(o),sum(z<0 for z in o),w))
        return E,len(Ms),bad
if __name__=='__main__':
    F=Fam(sys.argv[1]); res=[]
    for tr in itertools.combinations(range(F.n),3):
        V=F.rebase([F.V[t][:3] for t in tr],[F.V[t][3] for t in tr])
        if V is None: continue
        E,k,bad=F.test(V); res.append((sum(b[1] for b in bad),len(bad),k,tr,sorted(bad)[:3]))
    for r in sorted(res,key=lambda r:(r[1],r[0]))[:7]: print(r)
