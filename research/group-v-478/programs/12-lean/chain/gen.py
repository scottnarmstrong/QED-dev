"""gen.py SUB PAIRS OUT: rows of theta^k G_i as combinations of the stored functions H = S G of the row, in the form of ThetaStep.
SUB = the name of the system (sys_SUB.json, changes.json); PAIRS = file with lines `i k`, i = number of the path function.
OUT.pkl: dict(rows=[(i,k,lead,{j:poly})], steps=[(a,b,U,W,g,{j:cof})]) with lists of integers; OUT.txt: the text for the reader of the rows."""
import json,sys,pickle,time
import os
if 'TRIAL' in os.environ: TR=os.environ['TRIAL'].rstrip('/')+'/'
else: from conf import V as TR
from math import gcd
from flint import fmpz_poly,fmpq_poly,fmpq
from fractions import Fraction as Fr
X=fmpz_poly([0,1]); ONE=fmpz_poly([1]); ZERO=fmpz_poly([0])
def P(c): return fmpz_poly([int(x) for x in c])
def L(p): return [int(x) for x in p.coeffs()]
def lcm(a,b): return a*(b//a.gcd(b))
def cont(ps):
    g=0
    for p in ps:
        for x in p.coeffs(): g=gcd(g,int(x))
    return g
def system(sub):
    T=json.load(open(TR+'sys_%s.json'%sub)); N=T['N']; E=[P(q['e'][0]) for q in T['cols']]; R=[{} for _ in range(N)]
    for j,q in enumerate(T['cols']):
        for i,p in q['ent']: R[i][j]=P(p[0])
    return N,E,R
def changes(sub):
    C=json.load(open(TR+'changes.json'))[sub]; F=C['functions']; S=[{int(i):fmpq_poly([fmpq(Fr(x).numerator,Fr(x).denominator) for x in c]) for i,c in r.items()} for r in C['S']]
    return F,S
def bases(F,S,want):
    """G_i = sum_j g_j H_j / lead, by elimination in S (rows with one unknown function at a time)"""
    sol={}      # i -> (lead, {j: num}) over Z
    todo=list(range(len(S))); Q0=fmpq_poly([1])
    while todo:
        rest=[]
        for j in todo:
            un=[i for i in S[j] if i not in sol]
            if len(un)!=1: rest.append(j); continue
            i=un[0]; c=S[j][i]             # c G_i = H_j - sum_l S_jl G_l
            lead=Q0; row={j:Q0}
            for l,a in S[j].items():
                if l==i: continue
                ll,lr=sol[l]; d=fmpq_poly(ll)
                row={k:v*d for k,v in row.items()}
                for k,g in lr.items(): row[k]=row.get(k,fmpq_poly([0]))-lead*a*fmpq_poly(g)
                lead=lead*d
            sol[i]=reduce_(lead*c,row)
        if len(rest)==len(todo): break
        todo=rest
    return sol
def reduce_(lead,row):
    row={j:p for j,p in row.items() if p!=0}; ps=[lead]+list(row.values()); d=1
    for p in ps: d=d*int(p.denom())//gcd(d,int(p.denom()))
    z=lambda p:(p*d).numer()
    l=z(lead); r={j:z(p) for j,p in row.items()}
    g=l
    for p in r.values(): g=g.gcd(p)
    if g!=ONE: l=l//g; r={j:p//g for j,p in r.items()}
    s=next(x for x in l.coeffs() if x!=0)
    if s<0: l=-l; r={j:-p for j,p in r.items()}
    return l,r
def step(lead,row,E,R):
    """the smallest U with polynomial cofactors and L | U t L'; g Y = U theta X - W X + t sum cof m"""
    U=ONE
    for j,g in row.items():
        a=X*g; d=a.gcd(E[j]); q=E[j]//d; U=lcm(U,q)
    dl=X*lead.derivative()
    if dl!=0: U=lcm(U,lead//lead.gcd(dl))
    if next(x for x in U.coeffs() if x!=0)<0: U=-U
    W,r=divmod(U*dl,lead); assert r==0
    cof={}; out={}
    for j,g in row.items():
        c,r=divmod(X*U*g,E[j]); assert r==0; cof[j]=c
        out[j]=out.get(j,ZERO)+U*X*g.derivative()-W*g
        for k,m in R[j].items(): out[k]=out.get(k,ZERO)+c*m
    return U,W,cof,lead*U,{k:v for k,v in sorted(out.items()) if v!=0}
def common(lead,row):
    g=lead
    for p in row.values(): g=g.gcd(p)
    return g
bits=lambda ps:max((abs(int(c)).bit_length() for p in ps for c in p.coeffs()),default=0)
deg=lambda ps:max((p.degree() for p in ps),default=0)
if __name__=='__main__':
    sub,PF,OUT=sys.argv[1:4]; N,E,R=system(sub); F,S=changes(sub); sol=bases(F,S,None)
    pairs=[tuple(map(int,l.split())) for l in open(PF) if l.strip()]; K={}
    for i,k in pairs: K[i]=max(K.get(i,0),k)
    miss=[i for i in K if i not in sol]; assert not miss,('not a combination of H',miss)
    rows=[]; steps=[]
    for i in sorted(K):
        lead,row=sol[i]; rows.append((i,0,lead,row)); a=len(rows)-1
        for k in range(1,K[i]+1):
            U,W,cof,l2,r2=step(lead,row,E,R); g=common(l2,r2); g=-g if next(x for x in (l2//g).coeffs() if x!=0)<0 else g; l2=l2//g; r2={j:p//g for j,p in r2.items()}; rows.append((i,k,l2,r2)); steps.append((a,a+1,U,W,g,cof)); a+=1
            print(i,k,'entries',len(r2),'deg',deg([l2]+list(r2.values())),'bits',bits([l2]+list(r2.values())),'cof deg',deg(cof.values()),'bits',bits(cof.values()),'U',U.degree(),bits([U]),'g',g.degree(),bits([g]),flush=True); lead,row=l2,r2
    use=sorted(set(pairs)); assert len(use)==len(pairs); o=[(i,k) for i,k,_,_ in rows]; o=use+[p for p in o if p not in set(use)]     # the used rows first, in the order (i,k); then the others
    pos={p:t for t,p in enumerate(o)}; new=[pos[r[0],r[1]] for r in rows]; rows=[r for _,r in sorted(zip(new,rows),key=lambda x:x[0])]; steps=[(new[a],new[b])+tuple(q) for a,b,*q in steps]
    assert [(r[0],r[1]) for r in rows[:len(use)]]==use and all(rows[a][0]==rows[b][0] and rows[a][1]+1==rows[b][1] for a,b,*_ in steps)
    print('rows',len(rows),'steps',len(steps),'coefficients of rows',sum(len(L(p)) for r in rows for p in [r[2]]+list(r[3].values())),'cofactors',sum(len(L(p)) for s in steps for p in s[5].values()),'rows j used',len({j for s in steps for j in s[5]}))
    pickle.dump(dict(sub=sub,N=N,use=len(use),rows=[(i,k,L(l),{j:L(p) for j,p in r.items()}) for i,k,l,r in rows],steps=[(a,b,L(U),L(W),L(g),{j:L(p) for j,p in c.items()}) for a,b,U,W,g,c in steps]),open(OUT+'.pkl','wb'))
    st=lambda p:','.join(map(str,L(p)))
    with open(OUT+'.txt','w') as f:
        for i,k,l,r in rows[:len(use)]:
            f.write(';'.join(['%d %d'%(i,k),st(l)]+['%d:%s'%(j,st(p)) for j,p in sorted(r.items())])+'\n')
