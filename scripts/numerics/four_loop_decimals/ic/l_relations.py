"""Reconstructs the relations of the L-integrals over Q(K) and verifies them symbolically; writes l_relations.json."""
import os; os.environ.setdefault('TAG','b')
import sys
from fit_system import *
from s_relations import rr
from system_basis import SP
import sympy as sp, json
Ks,Ls=sp.symbols('K L')
def Q(P): return sum(sp.Rational(rr(int(c)).numerator,rr(int(c)).denominator)*Ks**i for i,c in enumerate(P.coeffs()))
def ex(t): n,d,g=t; assert g<len(ks)-4; return sp.factor(Q(n))/sp.factor(Q(d))
srel=json.load(open('s_relations.json')); V=['E','F','N','Q','A']; B=['1','JK','JL']+V
def mat(d):
    r={}
    for x in V:
        for y in B:
            e=sp.sympify(srel[x].get(str(('f',y)),'0'),locals={'K':Ks,'L':Ls})
            if d=='L':
                y2={'JK':'JL','JL':'JK'}.get(y,y); e=sp.sympify(srel[x].get(str(('f',y2)),'0'),locals={'K':Ks,'L':Ls}); e=e.subs({Ks:Ls,Ls:Ks},simultaneous=True)
            if e!=0: r[x,y]=e
    return r
MK,ML=mat('K'),mat('L')
from l_reduction import COMP
CI={c:i for i,c in enumerate(COMP)}
def monL(e): 
    r=sp.Integer(1)
    for c,k in e: r*={'L':Ls,'M':Ls+4}[c]**k
    return r
def vec(m,f=1):
    v=[0]*len(COMP)
    for co,(c,k,e) in (SP[m] if m in SP else [(1,m)]):
        co=sp.Rational(-1,2) if co!=1 else 1
        v[CI[c,k]]+=co*f*monL(e)
    return v
def der(v,d):
    """d/dK or d/dL of vector"""
    X=Ks if d=='K' else Ls; M=MK if d=='K' else ML; r=[sp.diff(a,X) for a in v]; dJ=(2/(Ls*(Ls+4)),-(Ls+2)/(Ls*(Ls+4))); dJK=(2/(Ks*(Ks+4)),-(Ks+2)/(Ks*(Ks+4)))
    for i,a in enumerate(v):
        if a==0: continue
        c,k=COMP[i]
        if c in V:
            for y in B:
                if (c,y) in M: r[CI[('1',k+1) if y=='JL' else (y,k)]]+=a*M[c,y]
        elif c=='JK' and d=='K': r[CI['1',k]]+=a*dJK[0]; r[CI['JK',k]]+=a*dJK[1]
        if d=='L' and k: r[CI[c,k-1]]+=k*a*dJ[0]; r[CI[c,k]]+=k*a*dJ[1]
    return r
def mainv():
    K,L=Ks,Ls; M=L+4; T={y:sp.sympify(srel['T'].get(str(('f',y)),'0'),locals={'K':Ks,'L':Ls}) for y in B}; R=sp.Rational
    T['1']+=-80; T['JK']+=8*(K+4)+8*(2-K); T['JL']+=8*M+8*(2-L); ct=3/M; T['JK']+=-2*ct*24; T['1']+=48*ct
    T={y:e/K for y,e in T.items()}; t=1/(L*M*M); T['1']+=12*(L*L+4*L+12)*t-8*ct; T['JL']+=-72*(L+2)*t
    a0=-R(5,9)+4/(3*L); a1=(L-2)*M/(6*L); r=[0]*len(COMP)
    for y,e in T.items():
        for k,a in ((0,a0),(1,a1)): r[CI[('1',k+1) if y=='JL' else (y,k)]]+=a*e
    return r
if __name__=='__main__':
    SYS=table(0); CE=table(1); out={}
    order=['main']+[x for x in S[ks[0]][0] if x!='main']; ntot=0; mx=0
    for x in order:
        co={m:ex(t) for (y,m),t in SYS.items() if y==x}; ce={m:ex(t) for (y,m),t in CE.items() if y==x}
        r=mainv() if x=='main' else der(vec(x),'K')
        for m,c in co.items(): r=[a-c*b for a,b in zip(r,vec(m))]
        cv=[0]*len(COMP)
        for m,c in ce.items(): cv=[a+c*b for a,b in zip(cv,vec(m))]
        r=[a-b for a,b in zip(r,der(cv,'L'))]
        chk=[sp.cancel(sp.together(z)) for z in r]; ok=all(z==0 for z in chk); assert ok,(x,chk)
        out[nmx(x)]=[{nmx(m):str(c) for m,c in co.items()},{nmx(m):str(c) for m,c in ce.items()}]
        print('==',nmx(x),'exact' if ok else ('FAIL',chk),'terms',len(co),len(ce))
        print('   rhs :',' + '.join(f'({sp.factor(c)})*{nmx(m)}' for m,c in co.items())); print('   cert:',' + '.join(f'({sp.factor(c)})*{nmx(m)}' for m,c in ce.items()),flush=True)
    # The order of the terms fixes the order in the Lean text; it is taken from l_relations_order.json.
    order=json.load(open('l_relations_order.json'))
    assert set(order)==set(out) and all(sorted(order[x][i])==sorted(out[x][i]) for x in out for i in (0,1))
    out={x:[{m:out[x][i][m] for m in order[x][i]} for i in (0,1)] for x in order}
    json.dump(out,open('l_relations.json','w'),indent=1)
