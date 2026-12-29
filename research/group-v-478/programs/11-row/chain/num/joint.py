"""joint.py LEFT RIGHT K OUT: the joint of the two chains at t = 1 (z = 0) in the functions F, exact. D = row on the left - row on the right, only the part without logarithm and root.
Solves x^K D_i = x [ (y_i e_i)' + sum_l y_l m_li ] - K y_i e_i + x^K w_i  mod x^(K+1), x = t - 1, exactly over Q: y (degree K), w (numbers). -> row/trial/joint_OUT.pkl"""
from cfg import *
import sys,json,pickle,time; from fractions import Fraction as Fr; from flint import fmpq,fmpq_poly; t0=time.time(); say=lambda *a:print(*a,'%.0f s'%(time.time()-t0),flush=True); V='row/trial/'
LE,RI,K,OUT=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]; S=json.load(open(V+'sys_F.json')); n=S['N']; ch=json.load(open(V+'changes.json')); sh=fmpq_poly([1,1]); g=lambda l,k: l[k] if 0<=k<len(l) else 0
def ser(c): return list(fmpq_poly([fmpq(Fr(a).numerator,Fr(a).denominator) for a in c])(sh).coeffs())
e=[ser(q['e'][0]) for q in S['cols']]; ent=[[(i,ser(p[0])) for i,p in q['ent']] for q in S['cols']]      # ent[i] = [(l, m_li)]
def side(nm,sub):
    L=pickle.load(open(V+'leg_%s.pkl'%nm,'rb')); T=json.load(open(V+'sys_%s.json'%sub)); fn=ch[sub]['functions']; out=[{} for _ in range(n)]; lo=0; P2=fmpq(1,1)
    for B in L['blocks']:
        if B['s0']: continue
        rq=fmpq(B['Q'],B['R']); a0=B['a0']; assert B['C']==B['Q']
        for j in range(T['N']):
            ej=ser(T['cols'][j]['e'][0]); u=B['u'][j][0][0] if B['u'][j] else []
            top=a0; mu={m-a0:fmpq(u[m],1)/fmpq(2**B['P'],1)*rq**(m-a0) for m in range(min(len(u),top+1)) if u[m]}
            if not mu: continue
            for i,s in ch[sub]['S'][j].items():
                w=ser(s); w=[sum((ej[a]*w[k-a] for a in range(max(0,k-len(w)+1),min(k,len(ej)-1)+1)),fmpq(0)) for k in range(a0+1)]
                for k,x in mu.items():
                    for t,b in enumerate(w):
                        if b!=0 and k+t<=0: out[int(i)][k+t]=out[int(i)].get(k+t,fmpq(0))+x*b
    out=[{k:x for k,x in o.items() if x!=0} for o in out]; return out
A,B_=side(LE,NB),side(RI,NA); D=[{k:a.get(k,fmpq(0))-b.get(k,fmpq(0)) for k in set(a)|set(b)} for a,b in zip(A,B_)]; D=[{k:x for k,x in d.items() if x!=0} for d in D]; fl=lambda x:float(Fr(int(x.p),int(x.q)))
from collections import Counter
say('orders of the poles left',Counter(min(a,default=1) for a in A),'right',Counter(min(b,default=1) for b in B_),'difference',Counter(min(d,default=1) for d in D)); say('largest coefficient of the difference',{k:'%.2e'%max(abs(fl(d.get(k,fmpq(0)))) for d in D) for k in range(-3,1)})
assert all(min(d,default=0)>=-K for d in D)
# order of the functions: strong components of l -> i (m_li != 0), sources first
import sys as _s; _s.setrecursionlimit(10000); G={l:set() for l in range(n)}
for i in range(n):
    for l,_ in ent[i]: G[l].add(i)
idx={}; low={}; st=[]; on=set(); comp=[]; c_=[0]
def dfs(v):
    idx[v]=low[v]=c_[0]; c_[0]+=1; st.append(v); on.add(v)
    for w in sorted(G[v]):
        if w not in idx: dfs(w); low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],idx[w])
    if low[v]==idx[v]:
        c=[]
        while 1:
            w=st.pop(); on.discard(w); c.append(w)
            if w==v: break
        comp.append(sorted(c))
for v in range(n):
    if v not in idx: dfs(v)
comp.reverse(); say('components',len(comp),'largest',max(map(len,comp)))
piv={}; order=[]; WL=[]; bad=0; Z=fmpq(0)
def reduce_(r,b):
    # substitute the pivots
    while 1:
        t=[a for a in r if a in piv]
        if not t: return r,b
        for a in t:
            c=r.pop(a,None)
            if c is None or c==0: continue
            q,bb=piv[a]
            for x,y in q.items():
                v=r.get(x,Z)-c*y
                if v==0: r.pop(x,None)
                else: r[x]=v
            b-=c*bb
for c in comp:
    eqs=[]
    for i in c:
        for k in range(K+1):
            r={}
            for q in range(K+1):
                a=(k-K)*g(e[i],k-q)
                if a!=0: r[i,q]=r.get((i,q),Z)+a
                for l,p in ent[i]:
                    a=g(p,k-1-q)
                    if a!=0: r[l,q]=r.get((l,q),Z)+a
            r={a:b for a,b in r.items() if b!=0}
            if k==K: r['w',i]=fmpq(1)
            eqs.append((k,r,D[i].get(k-K,Z)))
    eqs.sort(key=lambda x:x[0])
    work=[reduce_(dict(r),b) for _,r,b in eqs]
    while work:
        # the row with the fewest unknowns first
        work=[reduce_(r,b) for r,b in work]; keep=[]
        for r,b in work:
            un=[a for a in r if a[0]!='w']
            if un: keep.append((r,b))
            elif r: WL.append((r,b))
            elif b!=0: bad+=1; print('inconsistent equation, rest %.2e'%fl(b))
        work=keep
        if not work: break
        work.sort(key=lambda x:(sum(a[0]!='w' for a in x[0]),max((abs(int(v.p)*int(v.q)).bit_length() for v in x[0].values()),default=0))); r,b=work.pop(0)
        inC=[a for a in r if a[0]!='w']; a=min(inC,key=lambda a:(a[0] not in c,abs(int(r[a].p)).bit_length()+int(r[a].q).bit_length(),a)); p=r.pop(a); piv[a]=({x:y/p for x,y in r.items()},b/p); order.append(a)
say('pivots',len(piv),'equations only for w',len(WL),'inconsistent',bad,'largest right side there %.2e'%max([abs(fl(b)) for _,b in WL]+[0]))
# w: small solution of the remaining equations (triangular, one number each)
wp={}; res=[]
for r,b in WL:
    r=dict(r)
    for a in [a for a in r if a in wp]:
        c=r.pop(a); q,bb=wp[a]
        for x,y in q.items():
            v=r.get(x,Z)-c*y
            if v==0: r.pop(x,None)
            else: r[x]=v
        b-=c*bb
    for a in [a for a in r if a in wp]: raise SystemExit('order')
    if not r: res.append(b); continue
    a=max(r,key=lambda a:abs(fl(r[a]))); p=r.pop(a); q={x:y/p for x,y in r.items()}
    for x in list(wp):
        q0,b0=wp[x]
        if a in q0:
            c=q0.pop(a)
            for z,y in q.items():
                v=q0.get(z,Z)-c*y
                if v==0: q0.pop(z,None)
                else: q0[z]=v
            wp[x]=(q0,b0-c*b/p)
    wp[a]=(q,b/p)
w=[Z]*n
for a,(q,b) in wp.items(): w[a[1]]=b
say('w: not zero',sum(x!=0 for x in w),'largest %.2e'%max([abs(fl(x)) for x in w]+[0]),'conditions left without w',len(res),[x!=0 for x in res][:5])
val={}
def get(a):
    if a in val: return val[a]
    if a[0]=='w': return w[a[1]]
    if a not in piv: val[a]=Z; return Z
    q,b=piv[a]; s=b
    for x,y in q.items(): s-=y*get(x)
    val[a]=s; return s
y=[[get((i,q)) for q in range(K+1)] for i in range(n)]; mb=lambda x:(int(x.p).bit_length(),int(x.q).bit_length()); say('y: functions',sum(any(x!=0 for x in r) for r in y),'largest %.2e'%max(abs(fl(x)) for r in y for x in r),'numerator, denominator bits',max(mb(x)[0] for r in y for x in r),max(mb(x)[1] for r in y for x in r),'degree',max(q for r in y for q,x in enumerate(r) if x!=0))
# test of the identity
bd=0
for i in range(n):
    for k in range(K+1):
        s=sum(((k-K)*g(e[i],k-q)*y[i][q] for q in range(K+1)),Z)+sum((g(p,k-1-q)*y[l][q] for l,p in ent[i] for q in range(K+1)),Z)+(w[i] if k==K else Z)-D[i].get(k-K,Z); bd+=s!=0
say('identity: coefficients that are wrong',bd,'of',n*(K+1)); pickle.dump(dict(y=[[str(x) for x in r] for r in y],w=[str(x) for x in w],K=K,left=LE,right=RI),open(V+'joint_%s.pkl'%OUT,'wb'))
