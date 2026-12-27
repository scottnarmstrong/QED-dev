import sys,random; 
from blocks import *; from gauge import *
from flint import nmod_mat
st=pickle.load(open('st4.pkl','rb')); L=st['L']; A=unp(st['A']); A['G']=unp({0:st['h']})[0]; C=unp(st['C']); D=loadD()
def sh(r,j): return {(m,k-j):x for (m,k),x in r.items() if k>=j}
def full(row): # C'+CD with all orders, exponent = level (negative: positive order)
    o={}
    for (m,k),x in row.items():
        y=x.diff(); o=radd(o,{(m,k):y}) if y else o
        for j in range(3): o=radd(o,{(b,k-j):y for b,y in D[j].get(m,{}).items()},x)
    return o
N={i:full(C[i]) for i in L}; p={}
for i in L:
    o={k:x for k,x in N[i].items() if k[1]>=0}
    for j,x in A[i].items(): o=radd(o,C[j],-x)
    p[i]=o
need=[i for i in L if p[i]]; gens=[(j,a) for a in (1,2) for j in L if sh(C[j],a)]; print('rows with a remainder',len(need),'generators',len(gens),{str(j):max(k for _,k in C[j]) for j in L if max(k for _,k in C[j])})
print('largest level in the remainders',max(k for i in need for _,k in p[i]))
def ev(x,t,q_):
    v=0
    for c in reversed(x.n.coeffs()): v=(v*t+int(c.p)*pow(int(c.q),-1,q_))%q_
    for z,m in zip(PT,x.d): v=v*pow(pow((t-z)%q_,-1,q_),m,q_)%q_
    return v
cols=sorted({k for g,a in gens for k in sh(C[g],a)}|{k for i in need for k in p[i]})
Gr={g:sh(C[g[0]],g[1]) for g in gens}
def rank_sel(order,t=987654321,q_=P):
    M=nmod_mat(len(cols),len(order)+len(need),[ev(r[k],t,q_) if k in r else 0 for k in cols for r in [Gr[g] for g in order]+[p[i] for i in need]],q_).rref(); M,rk=M; M=M.tolist(); pv=[next(j for j,x in enumerate(r) if int(x)) for r in M[:rk]]
    return pv,[[int(M[r][len(order)+c]) for c in range(len(need))] for r in range(rk)]
size=lambda r:sum(sum(x.d)+x.n.degree()+1 for x in r.values())
sel=sorted(gens,key=lambda g:(g[1],size(Gr[g]))); PR=(P,P2)
p_=P2-2
from sympy import prevprime
for _ in range(2): p_=prevprime(p_); PR+=(p_,)
Mo=1
for q_ in PR: Mo*=q_
outs=[]
for q_ in PR:
    V=[]; xs=[1000003+7919*i for i in range(40)]
    for t in xs:
        pv,M=rank_sel(sel,t,q_); assert pv==list(range(len(sel))); V.append(M)
    Rq=Rec(xs,q_); outs.append([[Rq([v[r][c] for v in V]) for c in range(len(need))] for r in range(len(sel))]); assert not Rq.other,Rq.other
bits=0; B={i:{} for i in L}
for a,g in enumerate(sel):
    for c,i in enumerate(need):
        z=[o[a][c] for o in outs]; e=z[0][1]; assert all(list(x[1])==list(e) for x in z); n_=max(len(x[0]) for x in z); co=[]
        for d in range(n_):
            v=0
            for x,q_ in zip(z,PR): m_=Mo//q_; v+= (x[0][d] if d<len(x[0]) else 0)*m_*pow(m_,-1,q_)
            f,k,l=rat(v%Mo,Mo); bits=max(bits,k+l); co.append(f)
        x=RF(fmpq_poly(co),e)
        if x: B[i][g]=x
print('largest degree',Rq.maxdeg,'bits',bits,'of',Mo.bit_length(),'poles',[max(x.d[k] for b in B.values() for x in b.values()) for k in range(5)],'terms',sum(len(x.n.coeffs()) for b in B.values() for x in b.values()),flush=True)
# exact check: C'+CD = (A + e B1 + e^2 B2) C + R, R only positive orders
def lev(row,j): return {(m,k-j):x for (m,k),x in row.items()}
Rm={}
for i in L:
    o=dict(N[i])
    for j,x in A[i].items(): o=radd(o,C[j],-x)
    for (j,a),x in B[i].items(): o=radd(o,lev(C[j],a),-x)
    assert all(k<0 for _,k in o),i; Rm[i]=o
print('EXACT: nothing of order <= 0 left; R entries',sum(len(r) for r in Rm.values()),'orders of e',sorted({-k for r in Rm.values() for _,k in r}))
print('B1 entries',sum(1 for b in B.values() for g in b if g[1]==1),'B2',sum(1 for b in B.values() for g in b if g[1]==2))
sv=lambda R:{i:{j:(list(map(str,x.n.coeffs())),x.d) for j,x in r.items()} for i,r in R.items()}
st['B']=sv(B); pickle.dump(st,open('st5.pkl','wb'))
