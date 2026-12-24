# full numerator over Q[d] from the integer-dimension traces, then completion = full - target.
import sys, json
from itertools import product
from fractions import Fraction
from common import *
from flint import nmod_mat, nmod, fmpq_mpoly_ctx, fmpq_mat, fmpq, Ordering
DIMS=list(range(4,14)); ND=10; SL=[(j,i) for j in range(5) for i in range(7)]
# monomials in s = (k1k1,k1k2,k1k3,k1p,k2k2,k2k3,k2p,k3k3,k3p) of momentum degree <= 7
PAIRS=[(a,b) for a in range(3) for b in range(a,4)]
W=[1 if b==3 else 2 for a,b in PAIRS]
MON=[]
def gen(i,left,cur):
    if i==9: MON.append(tuple(cur)); return
    for e in range(left//W[i]+1): gen(i+1,left-e*W[i],cur+[e])
gen(0,7,[])
def load(f):
    rows=[]
    for s in range(1,12):
        L=open(HERE+f'raw/f{f}.{s}').read().split('\n'); p=int(L[0]); rows+=[[int(x) for x in l.split()] for l in L[1:] if l.strip()]
    return p,rows
def numerators(f):
    p,rows=load(f); N=len(MON); assert len(rows)==1210 and all(len(r)==9+350 for r in rows)
    def mrow(s):
        pwr=[[1]*8 for _ in s]
        for i,x in enumerate(s):
            for e in range(1,8): pwr[i][e]=pwr[i][e-1]*x%p
        out=[]
        for m in MON:
            v=1
            for i,e in enumerate(m):
                if e: v=v*pwr[i][e]%p
            out.append(v)
        return out
    A=[mrow(r[:9]) for r in rows]
    X=nmod_mat(N,N,[x for r in A[:N] for x in r],p).solve(nmod_mat(N,350,[x for r in rows[:N] for x in r[9:]],p))
    sp=nmod_mat(len(rows)-N,N,[x for r in A[N:] for x in r],p)*X
    assert sp==nmod_mat(len(rows)-N,350,[x for r in rows[N:] for x in r[9:]],p),'spare points'
    out=[]
    for c in range(350):
        d={}
        for i in range(N):
            v=int(X[i,c])*4%p
            if v:
                if v>p//2: v-=p
                assert abs(v)<2**45,('lift',v); d[MON[i]]=fmpq(v,4)
        out.append(d)
    print('fam',f,'unknowns',N,'spare points',len(rows)-N,'ok',flush=True)
    return out
def full(f):
    """label (Kira) -> list of values of the sum over insertions of (Y-(d-1)^2 T1)/den (48 x the projected sum at d=4) at DIMS"""
    num=numerators(f); order,seg,C,M=kin(f)
    # D_i = sum of products of s + const (model metric, p.p=-1); invert
    A=[];b=[]
    for i in range(9):
        c=C[i]; A.append([(c[a]*c[q]*(1 if a==q else 2)) for a,q in PAIRS]); b.append(M[i]-c[3]**2)
    Ai=fmpq_mat(9,9,[x for r in A for x in r]).inv()
    ctx=fmpq_mpoly_ctx.get([f'D{i}' for i in range(9)],Ordering.degrevlex); D=ctx.gens()
    sD=[sum((Ai[r,i]*(D[i]-b[i]) for i in range(9)),ctx.constant(0)) for r in range(9)]
    pol=fmpq_mpoly_ctx.get([f's{i}' for i in range(9)],Ordering.degrevlex)
    tot={}
    for n in range(ND):
        for t,(j,i) in enumerate(SL):
            d=num[t*ND+n]
            if not d: continue
            q=pol.from_dict(d).compose(*sD,ctx=ctx)
            den=[1,1,1]+[0]*6
            for s in range(6): den[seg[s if s<=j else s-1]]+=1
            if i<6: den[seg[i if i<=j else i-1]]+=1
            for m,c in q.to_dict().items():
                l=tuple(den[k]-int(m[k]) for k in range(9))
                tot.setdefault(l,[fmpq(0)]*ND)[n]+=c*(-1)**(sum(l)%2)
    return {l:v for l,v in tot.items() if any(v)}
VI=fmpq_mat(7,7,[d**e for d in DIMS[:7] for e in range(7)]).inv()
def interp(v):
    # through the first 7 dimensions (degree <= 6); the last three are spare
    c=[sum((VI[e,k]*v[k] for k in range(7)),fmpq(0)) for e in range(7)]
    for d,x in zip(DIMS[7:],v[7:]): assert sum((c[e]*d**e for e in range(7)),fmpq(0))==x,'spare dimension'
    while c and c[-1]==0: c.pop()
    return c
def run(f):
    l='abcdefghij'[f]; F=full(f); Fp={n:interp(v) for n,v in F.items()}
    dens={int(x.q) for c in Fp.values() for x in c}; assert dens<={1},dens
    Fp={n:[int(x) for x in c] for n,c in Fp.items()}
    T=D2(target(l)); R4=D2(rem4(l)); Z=zpred(l)
    R={}
    for n in set(Fp)|set(T):
        a=Fp.get(n,[]);b=T.get(n,[]); c=[(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
        while c and c[-1]==0: c.pop()
        if c: R[n]=c
    bad=[n for n in R if not Z(n)]
    at4={n:peval(c,4) for n,c in R.items() if peval(c,4)}
    r4={n:peval(c,4) for n,c in R4.items() if peval(c,4)}
    ok4=at4==r4
    st=dict(family='f3'+l,full_labels=len(Fp),target_labels=len(T),zero_sector_labels_in_target=sum(Z(n) for n in T),
      completion_labels=len(R),completion_not_scaleless=len(bad),labels_nonzero_at_4=len(at4),known_remainder_labels=len(r4),d4_equal=ok4,
      deg_full=max(len(c)-1 for c in Fp.values()),deg_target=max(len(c)-1 for c in T.values()),deg_completion=max([len(c)-1 for c in R.values()],default=None),
      max_coeff=max([abs(x) for c in R.values() for x in c],default=0))
    print(json.dumps(st),flush=True)
    if bad: print('BAD',len(bad),[(n,R[n],T.get(n)) for n in bad[:6]])
    pickle.dump((Fp,R),open(HERE+f'raw/res_{l}.pkl','wb'))
    if not bad and ok4:
        json.dump(dict(family='f3'+l,convention='label = exponents of Kira D1..D9; coefficients of d^0,d^1,...; full numerator is (1/48)(target(d)+completion(d))',
          checks=st,completion=[[list(n),c] for n,c in sorted(R.items())]),open(HERE+f'data/f3{l}_completion.json','w'))
    return st
if __name__=='__main__':
    for x in sys.argv[1:]: run(int(x))
