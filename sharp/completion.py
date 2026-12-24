"""Loader and self-check.  python3 completion.py            (checks all ten completion_f3x.json)
load('i') -> {label tuple: [c0,c1,...]} ; full('i') -> merged target + completion over Z[d]"""
import json,os,sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+'/m')
from data import setE,ev
def load(x): return {tuple(l):c for l,c in json.load(open(f'{H}/completion_f3{x}.json'))['labels']}
def isz(F,l): return any(all(l[i]<=0 for i in S) for S in F['zero'])
def mer(*Ls):
    P={}
    for L in Ls:
        for l,c in L:
            a=P.setdefault(tuple(l)+(0,)*(9-len(l)),[])
            a+=[0]*(len(c)-len(a))
            for i,v in enumerate(c): a[i]+=v
    for l in list(P):
        while P[l] and P[l][-1]==0: P[l].pop()
        if not P[l]: del P[l]
    return P
def full(x): return mer(setE(x)['T'],load(x).items())
def check(x):
    J=json.load(open(f'{H}/completion_f3{x}.json')); L=J['labels']; F=setE(x); C=load(x)
    ls=[tuple(l) for l,_ in L]
    assert ls==sorted(set(ls)) and all(len(l)==9 for l in ls) and all(c and c[-1]!=0 and all(type(z) is int for z in c) for _,c in L)
    assert J['count']==len(L) and J['max_degree']==max((len(c)-1 for _,c in L),default=0)
    assert all(isz(F,l) for l in C),'label outside zero sectors'
    assert mer((l,[ev(c,4)]) for l,c in L)==mer((l,[ev(c,4)]) for l,c in F['S']),'d=4 mismatch'
    if x in 'ef':     # mirror of b,d under sigma
        B=load(dict(e='b',f='d')[x]); m={}
        for b,c in B.items():
            v=[0]*9
            for j in range(9): v[F['sigma'][j]]=b[j]
            m[tuple(v)]=c
        assert m==C,'mirror mismatch'
    nzT=sum(isz(F,tuple(l)+(0,)*(9-len(l))) for l,_ in F['T'])
    return len(L),J['max_degree'],nzT
if __name__=='__main__':
    for x in 'abcdefghij': print('f3'+x,'labels %d, max degree %d, scaleless labels already in target %d: OK'%check(x))
