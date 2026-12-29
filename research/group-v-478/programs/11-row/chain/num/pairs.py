"""pairs.py END LEG NMAX OUT: END = 0 (t = 0, chain 1) or inf (chain 2). Writes the singular part of the row as a combination of the rows R_(i,n) of theta^n F_i, exactly over Q.
Rows in the functions F (358). x = t or 1/t. For every block s (0: whole, 1: half powers) and power l of the logarithm: sum_(i,n),k c x^k R_(i,n) = row, up to allowed orders. -> row/trial/pairs_OUT.pkl"""
from cfg import *
import sys,json,pickle,time; from fractions import Fraction as Fr; from flint import fmpq,fmpq_poly; from collections import Counter; t0=time.time(); say=lambda *a:print(*a,'%.0f s'%(time.time()-t0),flush=True); V='row/trial/'
END,LEG,NMAX,OUT=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]; far=END=='inf'; sub=NA if far else NB; S=json.load(open(V+'sys_F.json')); n=S['N']; ch=json.load(open(V+'changes.json'))[sub]; Z=fmpq(0)
FN=lines(); TF=union().index(TAD); conv=[f[6].strip()=='1' for f in FN]; kk=[int(f[7]) for f in FN]; dom=set(ch['functions']); os.environ['TRIAL']=V; sys.path.append(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import gen; dom&=set(gen.bases(*gen.changes(sub),None)); print('functions that are combinations of H',len(dom))
TOP=14            # series up to this order in x
def lau(c):
    """polynomial in t (list of numbers) -> {order in x: coefficient}"""
    return {(-k if far else k):fmpq(Fr(a).numerator,Fr(a).denominator) for k,a in enumerate(c) if Fr(a)!=0}
def inv(d,top):
    v=min(d); cs=[d.get(v+k,Z) for k in range(top+1)]; q=[1/cs[0]]
    for k in range(1,top+1): q.append(-sum((cs[a]*q[k-a] for a in range(1,k+1)),Z)/cs[0])
    return v,q
# theta A in x: t d/dt; t A_ij = t m_ij / e_i
tA=[{} for _ in range(n)]; E=[lau(q['e'][0]) for q in S['cols']]; IV=[inv(e,40) for e in E]; sh=-1 if far else 1; q0=0
for j,q in enumerate(S['cols']):
    for i,p in q['ent']:
        m=lau(p[0]); v,iv=IV[i]; lo=min(m)-v+sh; r=[Z]*41
        for a,c in m.items():
            for k in range(41):
                b=a-v+sh+k-lo
                if 0<=b<41: r[b]+=c*iv[k]
        r={lo+k:x for k,x in enumerate(r) if x!=0}; tA[i][j]=r; q0=max(q0,-min(r))
say('theta F_i = sum (t A)_ij F_j, largest pole of t A in x:',q0)
def step(R,top):
    """theta R + R t A, up to the order top"""
    out={}
    for j,r in R.items():
        o=out.setdefault(j,{})
        for k,c in r.items():
            if k!=0 and k<=top: o[k]=o.get(k,Z)+c*k*sh
        for l,a in tA[j].items():
            o=out.setdefault(l,{})
            for k,c in r.items():
                for b,d in a.items():
                    if k+b<=top: o[k+b]=o.get(k+b,Z)+c*d
    return {j:{k:c for k,c in o.items() if c!=0} for j,o in out.items() if any(c!=0 for c in o.values())}
thr=lambda j,s:(0 if conv[j] else 1-s) if not far else (-kk[j]+1-s if j!=TF else 0)      # smallest allowed order of the weight of F_j in x (block s: times x^(s/2)); tadpole: constant allowed
KM=max(thr(j,0) for j in range(n))+2
# heads of the row in F
L=pickle.load(open(V+'leg_%s.pkl'%LEG,'rb')); T=json.load(open(V+'sys_%s.json'%sub)); H={}
for B in L['blocks']:
    rq=fmpq(B['Q'],B['R']) if not far else fmpq(B['R'],B['Q']); s=B['s0']; a0=B['a0']     # y = x Q/R (t = 0); y = Q/(R t) = x Q/R at infinity
    rq=fmpq(B['Q'],B['R'])
    for j,u in enumerate(B['u']):
        ej=lau(T['cols'][j]['e'][0]); qx=B['q'][j] if far else 0
        for l,p in enumerate(u):
            for m,c in enumerate(p[0][:a0+KM+30]):
                if not c: continue
                k=m-a0; x=fmpq(c,1)/fmpq(2**B['P'],1)*rq**k; k2=k+qx       # multiplier times t^-q = x^q
                for i,sr in ch['S'][j].items():
                    for a,b in lau(sr).items():
                        for f,g in ej.items():
                            o=k2+f+a
                            if o<=KM: D=H.setdefault((s,l),{}).setdefault(int(i),{}); D[o]=D.get(o,Z)+x*b*g
H0={k:{i:dict(d) for i,d in h.items()} for k,h in H.items()}
for key in sorted(H):
    h={i:{k:c for k,c in d.items() if c!=0 and k<thr(i,key[0])} for i,d in H[key].items()}; h={i:d for i,d in h.items() if d}; H[key]=h; say('block',key,'functions with forbidden orders',len(h),'orders',sorted(Counter(k for d in h.values() for k in d).items()),'largest %.1e'%max([abs(float(Fr(int(c.p),int(c.q)))) for d in h.values() for c in d.values()]+[0]))
pickle.dump(H,open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/H_%s.pkl')%OUT,'wb')) if 0 else None
# rows R_(i,n), n = 1..NMAX
Rn={}
for i in sorted(dom):
    R={i:{0:fmpq(1)}}; top=KM+q0*NMAX
    for a in range(1,NMAX+1):
        top-=q0; R=step(R,top)
        if not R: break
        Rn[i,a]=R
say('rows',len(Rn),'lowest orders',sorted(Counter(min(min(r) for r in R.values()) for R in Rn.values()).items()))
def solve(eq,rhs,eq2=None,rhs2=None):
    """exact elimination; the equations eq2 (weights at t = 0) come after all others, rounded numbers on their right side"""
    import heapq; col={}; rowsM={}; soft=set()
    for e,r in eq.items(): rowsM[e]=(dict(r),dict(rhs.get(e,{})))
    for e,r in (eq2 or {}).items(): rowsM[e]=(dict(r),dict(rhs2.get(e,{}))); soft.add(e)
    act=set(rowsM)
    for e in act:
        for u in rowsM[e][0]: col.setdefault(u,set()).add(e)
    piv=[]; bits=lambda c:int(c.p).bit_length()+int(c.q).bit_length()
    while True:
        best=None
        for e in act:
            if e in soft: continue
            r=rowsM[e][0]
            if r and (best is None or len(r)<best[0]): best=(len(r),e)
            if best and best[0]==1: break
        if best is None:
            for e in act:
                r=rowsM[e][0]
                if r and (best is None or len(r)<best[0]): best=(len(r),e)
        if best is None: break
        e=best[1]; r,b=rowsM[e]; u=min(r,key=lambda u:(u[1],len(col[u]),bits(r[u]),u)); p=r[u]; act.discard(e)
        for v in r: col[v].discard(e)
        r2={v:c/p for v,c in r.items() if v!=u}; b2={q:c/p for q,c in b.items()}; piv.append((u,r2,b2))
        for f in list(col[u]):
            rf,bf=rowsM[f]; c=rf.pop(u)
            for v,x in r2.items():
                y=rf.get(v,Z)-c*x
                if y==0:
                    if v in rf: del rf[v]; col[v].discard(f)
                else:
                    if v not in rf: col[v].add(f)
                    rf[v]=y
            for q,x in b2.items():
                y=bf.get(q,Z)-c*x
                if y==0: bf.pop(q,None)
                else: bf[q]=y
        col[u]=set()
    lf=lambda S:[(e,rowsM[e][1]) for e in act if rowsM[e][1] and ((e in soft)==S)]; mx=lambda l:max([abs(float(Fr(int(c.p),int(c.q)))) for _,b in l for c in b.values()]+[0])
    say('  pivots',len(piv),'exact equations that are not satisfied',len(lf(False)),'largest %.1e'%mx(lf(False)),'weights that are not reached',len(lf(True)),'largest %.1e'%mx(lf(True)),[e for e,b in lf(True) if mx([(e,b)])>1e-60][:10])
    sol={}
    for u,r2,b2 in reversed(piv):
        v=dict(b2)
        for w,c in r2.items():
            for q,x in sol.get(w,{}).items(): v[q]=v.get(q,Z)-c*x
        v={q:x for q,x in v.items() if x!=0}
        if v: sol[u]=v
    return sol
C=target(); say('target: functions',len(C))
bits=lambda c:int(c.p).bit_length()+int(c.q).bit_length()
res={}
G={l:set() for l in range(n)}
for s in sorted({k[0] for k in H}):
    # equations: component j, order k < thr(j,s). unknowns ((i,a),k'), k' >= thr(i,s) (rate of the derivative)
    lo=min([k for (s_,l),h in H.items() if s_==s for d in h.values() for k in d]+[0]); lp=[l for (s_,l) in sorted(H) if s_==s]; eq={}
    for (i,a),R in Rn.items():
        mn=min(min(r) for r in R.values())
        for k0 in range(thr(i,s) if (conv[i] or far) else thr(i,s),KM+q0*NMAX+1):
            if mn+k0>=max(thr(j,s) for j in R): break
            for j,r in R.items():
                for k,c in r.items():
                    if k+k0<thr(j,s): eq.setdefault((j,k+k0),{})[i,a,k0]=c
    rhs={}
    for q,l in enumerate(lp):
        for j,d in H[s,l].items():
            for k,c in d.items(): rhs.setdefault((j,k),{})[q]=c
    say('block',s,'equations',len(eq),'unknowns',len({u for e in eq.values() for u in e}),'right sides',len(rhs)); miss=[e for e in rhs if e not in eq]; assert not miss,(len(miss),miss[:5])
    sol=solve(eq,rhs)
    if s==0 and not far:                       # the weights at t = 0 are the coefficients of the target
        q0_=lp.index(0); eq2={}; rhs2={}
        for (i,a),R in Rn.items():
            mn=min(min(r) for r in R.values())
            for k0 in range(thr(i,s),1-mn):
                for j,r in R.items():
                    for k,c in r.items():
                        if k+k0==0 and conv[j]: eq2.setdefault(('w',j),{})[i,a,k0]=c
                        elif k+k0<thr(j,s): assert (j,k+k0) in eq and (i,a,k0) in eq[j,k+k0]
        for j in range(n):
            if conv[j]:
                x=H0[s,0].get(j,{}).get(0,Z)-C.get(j,Z)
                if x!=0: rhs2['w',j]={q0_:x}; eq2.setdefault(('w',j),{})
        s1=solve(eq,{e:{q:x for q,x in v.items() if q==q0_} for e,v in rhs.items()},eq2,rhs2)
        sol={u:{q:x for q,x in v.items() if q!=q0_} for u,v in sol.items()}
        for u,v in s1.items(): sol.setdefault(u,{}).update(v)
        sol={u:v for u,v in sol.items() if v}
    P={(i,a) for i,a,_ in sol}; say('block',s,'multiples not zero',len(sol),'pairs (i,n)',len(P),'by n',sorted(Counter(a for _,a in P).items()),'orders of the multiples',sorted(Counter(k for _,_,k in sol).items()),'bits',max([bits(x) for v in sol.values() for x in v.values()]+[0])); res[s]=(lp,sol)
# what is left at the smallest allowed order, for the functions with a value at the end
W={}
for s in res:
    lp,sol=res[s]
    for q,l in enumerate(lp):
        w={}
        for j in range(n):
            if s==0 and ((far and (kk[j]==0)) or (not far and conv[j])): w[j]=H0[s,l].get(j,{}).get(0,Z)
        for (i,a,k0),v in sol.items():
            if q in v:
                for j,r in Rn[i,a].items():
                    if j in w and -k0 in r: w[j]-=v[q]*r[-k0]
        W[s,l]={j:x for j,x in w.items() if x!=0}; say('weights at the end, block',(s,l),len(W[s,l]),[(j,'%.12g'%float(Fr(int(x.p),int(x.q)))) for j,x in sorted(W[s,l].items())][:8])
A={(i,a) for s in res for i,a,_ in res[s][1]}; need={}
for i,a in A: need[i]=max(need.get(i,0),a)
say('all pairs',len(A),'functions',len(need),'certificates with the intermediate steps',sum(need.values()),'sizes of the functions, value at the end',Counter(conv[i] for i in need)); pickle.dump(dict(res=res,H=H,need=need,W=W),open(V+'pairs_%s.pkl'%OUT,'wb'))
