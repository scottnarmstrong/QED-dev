"""i C + j C groups: soft photon over the two-loop hard part, hard photons with Laplace masses, two-loop IBP (lap2).
Class alpha: mu inside the hard part, against 4 x (F2_2 of f2a + f2b, true one-loop mass in f2b).
Class beta: mu on the soft line (two-loop self-energy on the soft line), bare + one-loop true mass, with and without the
two-loop on-shell mass subtraction."""
import random,sys,time
from face2 import *
from lap2 import Lap
from lower import Graph
from flint import fmpq
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 21)
d,M1,M2=(random.randrange(P) for _ in range(3)); fc=Face2(d,M1,M2)
def roles(sw): return ({1:'h2',2:'h1'},'h1',M1) if sw else ({1:'h1',2:'h2'},'h2',M2)
def lhs(mp_i,mp_A):
    out=defaultdict(lambda:defaultdict(int))
    for sw in (0,1):
        r,h2,Mh2=roles(sw); R={0:'s',**r}
        fadd(out,fc.graph([(0,),(0,1),(0,1,2),(0,2),(0,)],[0,1,2,1,2,0],R,mupos=mp_i))
        fadd(out,fc.graph([(0,),(0,1),(0,1,2),(0,1),(0,)],[0,1,2,2,1,0],R,mupos=mp_i))
        fadd(out,fscale(fc.graph([(0,),(0,1),(0,1),(0,)],[0,1,'I',1,0],{0:'s',1:r[1]},mupos=mp_A),sig_int(d,Mh2,h2)))
    return out
def rhs():
    out=defaultdict(lambda:defaultdict(int))
    for sw in (0,1):
        r,h2,Mh2=roles(sw)
        fadd(out,fc.graph([(1,),(1,2),(2,)],[1,2,1,2],r)); fadd(out,fc.graph([(1,),(1,2),(1,)],[1,2,2,1],r))
        fadd(out,fscale(fc.graph([(1,),(1,)],[1,'I',1],{1:r[1]}),sig_int(d,Mh2,h2)))
    return out[(0,0,0)]
def sigma2():
    """on-shell value tr((p+1) Sigma2)/4 of the two-loop SE (rainbow with true inner mass, crossed), both labellings, index dict"""
    out=defaultdict(int)
    for sw in (0,1):
        r,h2,Mh2=roles(sw)
        for seg,vert,fac in (([(1,),(1,2),(1,)],[1,2,2,1],None),([(1,),(1,2),(2,)],[1,2,1,2],None),([(1,),(1,)],[1,'I',1],sig_int(d,Mh2,h2))):
            g=Graph(3,seg,vert); G=lambda x:{(x,):fmpq(1)}; E={():fmpq(1)}
            S={q:{():fmpq(1),(q,):fmpq(1)} for q in set(seg)}; M_=E
            for i,v in enumerate(vert):
                if v!='I': M_=g.m(G(v),M_)
                if i<len(seg): M_=g.m(S[seg[i]],M_)
            Hh={():fmpq(1),('p',):fmpq(1)}; num=g.T(g.m(Hh,M_))*fmpq(1,4)
            pol={tuple(seg)+((),) :num}
            # convert via Face2 machinery: wrap as fake run output
            sub,L2,Lp,ssp=fc.subs(g,{0:None,**r} if False else r)
            names=g.R.names(); from flint import nmod_mpoly_ctx
            Y=nmod_mpoly_ctx.get(names[1:],modulus=P); subs=[sub[n] for n in names[1:]]
            dd={}
            for e,c in num.to_dict().items():
                v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P; k=tuple(int(x) for x in e[1:]); dd[k]=(dd.get(k,0)+v)%P
            q=Y.from_dict({k:v for k,v in dd.items() if v}).compose(*subs)
            cnt=defaultdict(int)
            for s_ in seg: cnt[tuple(sorted(r[i] for i in s_))]+=1
            hs=sorted({r[i] for s_ in seg for i in s_})
            res={}
            for e,c in q.to_dict().items():
                idx=(1-e[4] if 'h1' in hs else -e[4],1-e[5] if 'h2' in hs else -e[5],cnt[('h1',)]-e[6],cnt[('h2',)]-e[7],cnt[('h1','h2')]-e[8])
                res[idx]=(res.get(idx,0)+c)%P
            if fac: res=imul(res,fac)
            for k,v in res.items(): out[k]=(out[k]+v)%P
    return dict(out)
t=time.time(); L=Lap(d,M1,M2); L.build(6,5); print('lap built %.0fs rows %d'%(time.time()-t,len(L.rows)),flush=True)
red=lambda f:L.red({q:v for q,v in f.items() if v})
A=lhs({1,2,3},{1,2}); Rr=rhs(); print('computed alpha %.0fs'%(time.time()-t),flush=True)
for k in sorted(A):
    v=dict(A[k])
    if k==(0,0,2):
        for q,x in Rr.items(): v[q]=(v.get(q,0)-4*x)%P
    print('alpha',k,'reduced (minus 4 RHS at (0,0,2)):',len(red(v)),' [LHS alone',len(red(dict(A[k]))),']')
B=lhs({0,4},{0,3}); S2=sigma2(); U=fc.graph([(0,),(0,)],[0,'I',0],{0:'s'})
print('computed beta %.0fs'%(time.time()-t),flush=True)
Bt=defaultdict(lambda:defaultdict(int)); fadd(Bt,B); fadd(Bt,fscale(U,{q:(P-x)%P for q,x in S2.items()}))
for k in sorted(set(B)|set(Bt)):
    print('beta',k,' bare+1loop mass:',len(red(dict(B.get(k,{})))),'  with two-loop on-shell mass:',len(red(dict(Bt.get(k,{})))))
