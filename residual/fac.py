"""Factorization of the three-loop face coefficients: rank, and span by lower-loop projected integrands (mod 2^61-1)."""
import sys,json,random
from uv import *
from tr import geom as g2, tgt
from two_k import SC2a,SC2b,SC1p,merged as mg, dS
PP=P; iv=lambda a:pow(a%PP,PP-2,PP)
def labs(nm):
    if nm=='2a_all': T=mg('2a','F2aV0p',SC2a)
    elif nm=='2b_all': T=mg('2b','F2bV0p',SC2b)
    elif nm=='1a_all': T=mg('1a','F1aV0p',SC1p)
    else: return [(tuple(l),v) for l,v in json.load(open(f'pc_{nm}.json'))]
    return [(l,int(f.subs(dS,4)) if hasattr(f,'subs') else int(f)) for l,f in T.items()]
LB={}
def lowdens(nm,nu,al):
    """U^-2 E_alpha[N] of the lower-loop piece nm with parent nu"""
    if nm not in LB: LB[nm]=labs(nm)
    V,m2,z,nl=g2(nm[:2]); NV=len(V); al=[a if n else 0 for a,n in zip(al,nu)]
    import sympy as sp
    inv_=[(a,b) for a in range(nl) for b in range(a,nl)]+[(a,nl) for a in range(nl)]
    def form(u,v): return [u[p]*v[q]+(u[q]*v[p] if p!=q else 0) for p,q in inv_],-u[nl]*v[nl]
    Mx=sp.Matrix([form(v,v)[0] for v in V]).inv().T; cc=[form(v,v)[1]+m for v,m in zip(V,m2)]
    md=lambda x:int(x.p)*iv(int(x.q))%PP
    def toD(u,v):
        o,c=form(u,v); r=[md(x) for x in Mx*sp.Matrix(o)]; return r,(c-sum(x*y for x,y in zip(r,cc)))%PP
    RR=[[toD(V[i],V[j]) for j in range(NV)] for i in range(NV)]; YY=[toD(V[i],[0]*nl+[1]) for i in range(NV)]
    A=[[sum(al[i]*V[i][p]*V[i][q] for i in range(NV))%PP for q in range(nl)] for p in range(nl)]; b=[sum(al[i]*V[i][p]*V[i][nl] for i in range(NV))%PP for p in range(nl)]
    if nl==1: U=A[0][0]; Ai=[[iv(U)]]
    else: U=(A[0][0]*A[1][1]-A[0][1]**2)%PP; w=iv(U); Ai=[[A[1][1]*w,-A[0][1]*w],[-A[0][1]*w,A[0][0]*w]]
    mu=[(V[i][nl]-sum(V[i][p]*Ai[p][q]*b[q] for p in range(nl) for q in range(nl)))%PP for i in range(NV)]; h2=iv(2)
    G=[[sum(V[i][p]*Ai[p][q]*V[j][q] for p in range(nl) for q in range(nl))*h2%PP for j in range(NV)] for i in range(NV)]; memo={}
    def E(k):
        if not any(k): return 1
        if min(k)<0: raise ValueError(k)
        if k in memo: return memo[k]
        i=next(i for i in range(NV) if k[i]); f=list(k); f[i]-=1; r=(m2[i]-mu[i]**2+4*G[i][i])*E(tuple(f))
        for j in range(NV):
            if f[j]:
                h=list(f); h[j]-=1; e0=E(tuple(h)); s1=YY[j][1]*e0; s2=RR[i][j][1]*e0
                for l in range(NV):
                    if YY[j][0][l] or RR[i][j][0][l]: h[l]+=1; e=E(tuple(h)); h[l]-=1; s1+=YY[j][0][l]*e; s2+=RR[i][j][0][l]*e
                r+=2*f[j]*G[i][j]*(mu[i]*s1+s2)
        memo[k]=r%PP; return memo[k]
    return sum(c*(-1)**(sum(l)%2)*E(tuple(n-x for n,x in zip(nu,l))) for l,c in LB[nm])*iv(U*U)%PP
def rank(M):
    M=[list(r) for r in M]; r=0
    for c in range(len(M[0])):
        q=next((i for i in range(r,len(M)) if M[i][c]%PP),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; w=iv(M[r][c]); M[r]=[x*w%PP for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: z=M[i][c]; M[i]=[(x-z*y)%PP for x,y in zip(M[i],M[r])]
        r+=1
    return r
def table(f,el,blk,n1=7,n2=7,seed=3):
    rg=random.Random(seed); rest=[i for i in f.L if i not in blk]
    mb=[[rg.randrange(1,50) for _ in blk] for _ in range(n1)]; mr=[[rg.randrange(1,50) for _ in rest] for _ in range(n2)]; M=[];al=f.eng([0]*9,1)[3]; pts=[]
    for x in mb:
        row=[]
        for y in mr:
            mu=[1]*9
            for i,v in zip(blk,x): mu[i]=v
            for i,v in zip(rest,y): mu[i]=v
            v,_,_=raw(f,(el,),[0]*9,1,2,mu); row.append(v[1][0])
        M.append(row)
    pts=[{i:al[i]*v%PP for i,v in zip(rest,y)} for y in mr]; ptb=[{i:al[i]*v%PP for i,v in zip(blk,x)} for x in mb]
    return M,pts,ptb,rest
def test(x,k,blk,cand,ln,nu,inner=False,n1=7,n2=7):
    """cand: lower pieces; ln: lines of f3x in the order of the lower family (None = not present)"""
    f=F_.setdefault(x,Fam(x)); e=els(f)[k]; M,pr,pb,rest=table(f,e,blk,n1,n2); r=rank(M); 
    if not cand: print('f3'+x,k,'rank',r,flush=True); return
    pts=pr if not inner else pb; T=M if not inner else [list(c) for c in zip(*M)]
    C=[[lowdens(c,nu,[p_.get(l,0) if l is not None else 0 for l in ln]) for p_ in pts] for c in cand]
    print('f3'+x,k,'rank',r,'| rank of candidates',rank(C),'| rank of both',rank(T+C),cand,'nu',nu,flush=True)
F_={}
if __name__=='__main__':
    print('self-check f2b/f2a lower densities ok if spans below close')
    test('j','A',(2,5),['2b_all'],(0,1,3,4,None),(1,1,3,3,0))
    test('j','A',(2,5),['2b_all','2b_e'],(0,1,3,4,None),(1,1,3,3,0))
    test('j','A',(2,5),['2b_all','2b_e','2b_mall'],(0,1,3,4,None),(1,1,3,3,0))
    test('j','P',(1,2,4,5),['1a_all','1a_m'],(0,3),(1,3))
    test('j','C',(1,2,4,5),['2b_all'],(1,2,4,5,None),(1,1,3,2,0),inner=True)
    test('j','D',(2,5),['1a_all'],(2,5),(1,2),inner=True)
    test('d','A',(2,5,6),['2a_all'],(0,1,3,4,7),(1,1,2,2,2))
    test('d','P',(1,2,4,5,6,7),['1a_all'],(0,3),(1,2))
    test('d','Q',(0,2,3,4,5,6),['1a_all'],(1,7),(1,2))
