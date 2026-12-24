"""Full 12-term C groups of f3i and f3j, one random point mod p, with the nested UV letters run through their factorized form
(Prop. I(c): T_X f = (block constant) x (reduced graph) at fixed photon parameters). The sharp constants are random stand-ins
w1, w2 (Ward: Lambda_chain = -W_chain gamma), the two-loop P constants random too. NEG=1: negative control (flip the sign of the
true-mass term of f3j A)."""
import random,sys,os,time
from face2 import *
from face import Face,vadd
from lap2 import Lap
from two_soft_test import reduce_soft,F21
seed=int(sys.argv[1]) if len(sys.argv)>1 else 31; NEG=os.environ.get('NEG')=='1'
random.seed(seed); d,M1,M2=(random.randrange(P) for _ in range(3)); fc=Face2(d,M1,M2)
w={M1:random.randrange(P),M2:random.randrange(P)}; p2=[random.randrange(P) for _ in range(4)]
print('seed',seed,'NEG',NEG)
# --- P terms: reduced graphs are the soft photon over the tree, with or without a unit insertion; their F2 faces:
f1=Face(d,{'h1':M1})
for nm,seg,vert in (('soft over tree (mu on soft line)',[(0,)],[0,0]),('soft over unit insertion',[(0,),(0,)],[0,'I',0]),('soft over two unit insertions',[(0,),(0,),(0,)],[0,'I','I',0])):
    Z=f1.graph(seg,vert,{0:'s'}); print('P-term reduced graph:',nm,' raw nonzero coefficients:',sum(1 for v in Z.values() for x in v.values() if x))
# --- bare + true mass (two-loop IBP), as in ij_test, all mu positions
def roles(sw): return ({1:'h2',2:'h1'},'h1',M1,M2) if sw else ({1:'h1',2:'h2'},'h2',M2,M1)
L=Lap(d,M1,M2); L.build(6,5); red=lambda f:L.red({q:v for q,v in f.items() if v})
LHS=defaultdict(lambda:defaultdict(int)); RHS=defaultdict(int)
for sw in (0,1):
    r,h2,Mh2,Mh1=roles(sw); R={0:'s',**r}; sg=-1 if NEG else 1
    fadd(LHS,fc.graph([(0,),(0,1),(0,1,2),(0,2),(0,)],[0,1,2,1,2,0],R))
    fadd(LHS,fc.graph([(0,),(0,1),(0,1,2),(0,1),(0,)],[0,1,2,2,1,0],R))
    fadd(LHS,fscale(fc.graph([(0,),(0,1),(0,1),(0,)],[0,1,'I',1,0],{0:'s',1:r[1]}),{k:sg*v%P for k,v in sig_int(d,Mh2,h2).items()}))
    for f in (fc.graph([(1,),(1,2),(2,)],[1,2,1,2],r),fc.graph([(1,),(1,2),(1,)],[1,2,2,1],r),
              fscale(fc.graph([(1,),(1,)],[1,'I',1],{1:r[1]}),sig_int(d,Mh2,h2))):
        for q,x in f[(0,0,0)].items(): RHS[q]=(RHS[q]+x)%P
diff=dict(LHS[(0,0,2)])
for q,x in RHS.items(): diff[q]=(diff.get(q,0)-4*x)%P
print('bare+true mass: structures',sorted(LHS),' reduced (LHS - 4 RHS):',len(red(diff)))
# --- sharp parts of the one-loop letters (one hard loop left: reduce with core.One via face.Face)
# f3j: T_A f = W_c(M_A) * R_A + Sigma_os * I_A (I_A done above);  -T_A  =>  -W_c R_A ; RHS -W_c (f2b with A contracted)
# f3i: T_A f = -W_c(M2) R_A (vertex), T_B f = -W_c(M1) R_B; -T  =>  +W_c R
tot=defaultdict(lambda:defaultdict(int)); rhs1=defaultdict(int)
for sw in (0,1):
    MA,MB=(M1,M2) if sw else (M2,M1)     # photon 2 mass, photon 1 mass
    fA=Face(d,{'h1':MB}); fB=Face(d,{'h1':MA})
    # f3j: A = SE of photon 2 -> contracted graph = soft 0 over [1,1]  (photon 1, mass MB)
    Rj=fA.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'}); vadd(tot,Rj,(P-w[MA])%P)
    for k,v in F21(fA,MB).items(): rhs1[k]=(rhs1[k]-w[MA]*v)%P
    # f3i: A = vertex block of photon 2 -> soft 0 over [1,1] (mass MB);  B = vertex block of photon 1 -> soft 0 over [2,2] (mass MA)
    vadd(tot,fA.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'}),w[MA]); vadd(tot,fB.graph([(0,),(0,1),(0,)],[0,1,1,0],{0:'s',1:'h1'}),w[MB])
    for k,v in F21(fA,MB).items(): rhs1[k]=(rhs1[k]+w[MA]*v)%P
    for k,v in F21(fB,MA).items(): rhs1[k]=(rhs1[k]+w[MB]*v)%P
T=reduce_soft(tot,d); D1={k:(T.get(k,0)-4*rhs1.get(k,0))%P for k in set(T)|set(rhs1)}
print('sharp one-loop letters: power faces',[o for o in (-1,-2) if reduce_soft(tot,d,o)],' log face minus 4 RHS nonzero:',sum(1 for x in D1.values() if x),
      ' raw structures',sorted(k for k,v in tot.items() if any(v.values())))
print('P, PA, PB terms: reduced graphs have no F2 face (above), and on the right side the tree has no F2: both 0.')
