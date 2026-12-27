"""Labels of the words at rest; used by genrest.py."""
import sys,os,json; sys.dont_write_bytecode=True
from fractions import Fraction as Fr
from collections import defaultdict,Counter
from math import lcm
A_='@W@/id/ibp3'; os.chdir(A_); sys.path.insert(0,A_)
from reduce import *
B='@W@/id/dec/'
ALL=json.load(open(B+'pilot/all.json')); WS={''.join(map(str,w['word'])):i for i,w in enumerate(ALL['words'])}
WSRC,sep,_=open(B+'word/check.py').read().partition('\nRING=1\n'); assert sep
old="D=json.load(open(P+'pilot/all.json')); W=[w for w in D['words'] if ''.join(map(str,w['word']))==WORD][0]"
assert old in WSRC; WSRC=WSRC.replace(old,"D=ALL; W=D['words'][IX]")
V=Model(3,True)
def restlabels(word):
    ns=dict(ALL=ALL,IX=WS[word]); exec(WSRC,ns); L=ns['LINES']; n=ns['n']; DEN=ns['DEN']; assert not any(ns['W']['powers'][n:])
    edges=[(m,tuple(v[:3])+(0,)) for m,v in L]; ret=canon(tuple(edges),3); assert ret; b,T=ret; T=T[0]; S=V.sec[V.ids[b]]
    to=[b.index((m,signed(matvec(v,T)))) for m,v in edges]
    out=[]
    for R in (ns['R0'],ns['R1']):
        tot={}
        for (r,m),c in R.items():
            e=[0]*S.N; f=Fr(1)
            for i in range(n):
                e[to[i]]+=DEN[i]+r[i]
                for z in range(r[i]): f*=DEN[i]+z
            po={tuple(e):1}
            for a_,b_ in m: po=mul(po,S.dot(T[a_],T[b_]))
            f/=2**len(m)
            for l,x in po.items():
                x=int(x) if isinstance(x,int) else int(x.leading_coefficient()) if x.is_constant() else 1/0
                t=tot.setdefault(l,defaultdict(Fr))
                for a,y in c.items(): t[a]+=y*f*x
        tot={l:{a:x for a,x in t.items() if x} for l,t in tot.items()}; out.append({l:t for l,t in tot.items() if t})
    return S,out,len({k for k in list(ns['R0'])+list(ns['R1'])})
def norm_(S,tot):
    """common denominator 1/(D d), then the change of lost lines"""
    D=lcm(*[x.denominator for t in tot.values() for x in t.values()]); po={l:sum((int(x*D)*d**(a+1) for a,x in t.items()),one*0) for l,t in tot.items()}
    r,h=V.norm(S.k,po); return r,one*D*d*h
if __name__=='__main__':
    for w in WS:
        S,(R0,R1),nw=restlabels(w); 
        if w=='001122' or w=='011022': print('sector',S)
        a,b=norm_(S,R0),norm_(S,R1)
        print(w,'labels at rest',nw,'| merged, before lines are dropped',len(set(R0)|set(R1)),'| all labels',len(a[0]),len(b[0]),'sectors',sorted({i[0] for i in list(a[0])+list(b[0])}),'max dots',max(V.sec[k].t and sum(e[:V.sec[k].t])-V.sec[k].t for k,e in b[0]),'max num',max(-sum(e[V.sec[k].t:]) for k,e in b[0]))
