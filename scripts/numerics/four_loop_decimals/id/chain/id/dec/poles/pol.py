"""Bounds for the pole orders of the labels; arguments: part, number of parts."""
import sys,store,time; sys.dont_write_bytecode=True
from collections import Counter,defaultdict
import sympy as sp, numpy as np
sys.argv=[sys.argv[0]]+sys.argv[1:]
C='@W@/bound/'; sys.path.insert(0,C)
import game, exact
Z=store.load(open('labels.json','r')); sec=Z['sec']; Ld=3; N=9; game.N=9
x=sp.symbols('x0:9'); S_=sp.Symbol('s')
def polys(k):
    A,aux=sec[k]['A'],sec[k]['aux']; M=sp.zeros(3,3); Q=sp.zeros(3,1); J=0
    for i,(m,v) in enumerate(A):
        for a in range(3):
            for b in range(3): M[a,b]+=2*x[i]*v[a]*v[b]
            Q[a]+=2*x[i]*v[a]*v[3]
        J+=x[i]*(2*v[3]**2*S_+2*m)
    for h,(u,v) in enumerate(aux,len(A)):
        if v==3: Q[u]+=x[h]
        elif u==v: M[u,u]+=2*x[h]
        else: M[u,v]+=x[h]; M[v,u]+=x[h]
    U=sp.expand(M.det(method='berkowitz')); F=sp.expand(U*J-S_*(Q.T*M.adjugate()*Q)[0])
    return {m:sp.Integer(c) for m,c in sp.Poly(U,*x).terms()},{m:sp.factor(c) for m,c in sp.Poly(F,*x).terms()}
class Fm(game.Fam):
    def __init__(s,k): s.U,s.F=polys(k); s.G=list(s.U)+list(s.F); s.sec={}
if __name__=='__main__':
    t0=time.time(); lab=defaultdict(set)
    for nm,D in Z['D'].items():
        for i in D['lab']+[m for m,_ in D['mast']]:
            if i[1]: lab[i[0]].add(tuple(i[1]))
    part=int(sys.argv[1]);np_=int(sys.argv[2]); P={}; info={}; ks=sorted(lab,key=lambda k:-len(lab[k])); neg={}
    for k in ks[part::np_]:
        F=Fm(k); pos=tuple(range(len(sec[k]['A']))); out=[i for i in range(9) if i not in pos]
        neg[k]=[(m,str(c)) for d_ in (F.U,F.F) for m,c in d_.items() if all(m[i]==0 for i in out) and any(int(z)<0 for z in sp.Poly(c,S_).coeffs())]
        r=F.sector(pos); chk=exact.check(r[4],r[2])
        c=Counter(); 
        for n in lab[k]:
            if any(a<=0 for a in n[:len(pos)]): sys.exit('label without all lines %s %s'%(k,n))
            b,w,_=game.bound(F,n); P[k,n]=b; c[b]+=1
        info[k]=(len(lab[k]),dict(c),len(r[0]),r[3].cache_info().currsize)
        print(k,'lines',len(pos),'labels',len(lab[k]),'orders',sorted(c.items()),'rows depending on d',len(r[0]),'states',r[3].cache_info().currsize,'terms with a negative coefficient',len(neg[k]),'exact check',chk or 'complete','%.0fs'%(time.time()-t0),flush=True)
    store.dump((P,info,neg),open('p_%d.json'%part,'w'))
