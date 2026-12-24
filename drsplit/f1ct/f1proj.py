"""F1(0) of the bare vertex graphs at q=0: W = tr[(P+1) g_mu (P+1) Gamma^mu]/8 (1 on gamma^mu and on P^mu). Vertex graphs only, no self-energy. Tables in the format of proj_all.out. Then an independent numerical check with explicit gamma matrices."""
import sys; sys.path.insert(0,'../ctdr'); from diagrams import *; import numpy as np
from fractions import Fraction as Fr
def W(expr):
    ps=[]
    for c,l in expr:
        for cu,u in UNITP:
            for cv,v in UNITP:
                for c2,a,dn in expand_numerators(u+[gMU]+v+l): ps.append((c*cu*cv*c2/8,a,dn))
    return trace_terms(ps)
V1=ex(ONELOOP_V); V2=ex(TWOLOOP_V)
R={n:{k:[str(c) for c in v.coeffs()] for k,v in to_integrals(W(e),L).items()} for n,e,L in (('W1',V1,1),('W1m',ins_unit(V1),1),('W2',V2,2))}
open('f1_tables.out','w').write(repr(R)); print({n:len(v) for n,v in R.items()})
raw=eval(open('../ctdr/proj_all.out').read())
for w,s in (('W1','S1d'),('W1m','S1dm'),('W2','S2d')):
    neg={k:[str(-Fr(x)) for x in v] for k,v in raw[s].items()}; g={k:[str(Fr(x)) for x in v] for k,v in R[w].items()}; print(w,'= -',s,'as integrands (same table before IBP):',neg==g)
# numerical check
rng=np.random.default_rng(8)
def gammas(d):
    X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]).astype(complex);G=[]
    for j in range(d//2):
        for A in (X,Y):
            m=np.eye(1)
            for i in range(d//2): m=np.kron(m,Z if i<j else A if i==j else np.eye(2))
            G.append(m)
    return np.array(G)
T2=[(2,((1,4),(3,5))),(2,((1,5),(3,4))),(3,((1,4),(2,5))),(3,((1,5),(2,4))),(4,((1,3),(2,5))),(4,((1,5),(2,3)))]
for d in (4,6):
    G=gammas(d); n=G.shape[1]; I=np.eye(n); sl=lambda v:np.tensordot(v,G,1); p=np.zeros(d,complex); p[0]=1; k=rng.normal(size=(2,d))+.5j*rng.normal(size=(2,d)); H=sl(p)+I
    def vert(gr,M):
        tot=0
        for e,prs in gr:
            N=5 if len(prs)==2 else 3; S=[np.linalg.inv(sl(p-sum(k[t]*(a<=j<b) for t,(a,b) in enumerate(prs)))-M*I) for j in range(1,N)]; ph=np.prod([k[t]@k[t] for t in range(len(prs))])
            for al in itertools_product(d,len(prs)):
                for mu in range(d):
                    at={e:G[mu]}
                    for t,(a,b) in enumerate(prs): at[a]=at[b]=G[al[t]]
                    L=at[N]
                    for j in range(N-1,0,-1): L=L@S[j-1]@at[j]
                    tot+=np.trace(H@G[mu]@H@L)/ph
        return tot*4/n/8
    import itertools; itertools_product=lambda d,r:itertools.product(range(d),repeat=r)
    A=[k[0]@k[0],k[1]@k[1]]+[(p-q)@(p-q)-1 for q in (k[0],k[1],k[0]+k[1])]
    tab=lambda t:sum(sum(float(Fr(c))*d**i for i,c in enumerate(cs))*np.prod([a**(-float(e)) if e else 1 for a,e in zip(A,ix)]) for ix,cs in R[t].items())
    h=1e-3; o=[(2,((1,3),))]; print('explicit gamma matrices, d',d,{'W1':abs(vert(o,1)/tab('W1')-1),'W1m':abs((8*(vert(o,1+h)-vert(o,1-h))-vert(o,1+2*h)+vert(o,1-2*h))/(12*h)/tab('W1m')-1),'W2':abs(vert(T2,1)/tab('W2')-1)})
