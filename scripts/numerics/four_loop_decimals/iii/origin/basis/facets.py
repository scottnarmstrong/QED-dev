"""Facet rows of G = U + F for each sector of a family (T = 1), and simple data."""
import pickle,sys,re,time
import numpy as np
from fractions import Fraction
from math import gcd
from scipy.spatial import ConvexHull
B=''
def parse(s):
    out={}
    for t in str(s).replace('**','^').replace(' - ',' + -').split(' + '):
        c=1;e=[0]*9
        if t[0]=='-':c=-1;t=t[1:]
        for f in t.split('*'):
            b,_,p=f.partition('^');p=int(p or 1)
            if b=='T':continue
            if b[0]=='x':e[int(b[1:])]+=p
            else:c*=int(b)**p
        out[tuple(e)]=out.get(tuple(e),0)+c
    return out
class Uf:
    def __init__(s,tag):s.raw=pickle.load(open(B+tag+'.uf','rb'));s.c={};s.f={}
    def G(s,m):
        """dict exponent -> coefficient (keys of U and F are disjoint by degree)"""
        if m not in s.c:
            r=s.raw[m];U,F=r[0],r[1];s.c[m]=(parse(U),parse(F))
        return s.c[m]
    def facets(s,m):
        """(vars, rows (mu,-m) as int array, vertices exps array)"""
        if m in s.f:return s.f[m]
        U,F=s.G(m);v=[i for i in range(9) if m>>i&1]
        if any(c<0 for c in F.values()):s.f[m]=None;return None
        P=np.array([[e[i] for i in v] for e in list(U)+list(F)],float)
        h=ConvexHull(P,qhull_options='Qt Q12' if len(v)>4 else 'Qt')
        R=set()
        for q in np.unique(np.round(h.equations,9),axis=0):
            a=-q  # a.x+a0>=0
            n=np.abs(a[:-1]);n=n[n>1e-7].min();a=a/n
            for k in range(1,13):
                z=a*k
                if np.abs(z-np.round(z)).max()<1e-5:break
            else:raise ValueError(q)
            z=[int(x) for x in np.round(z)];g=gcd(*z);R.add(tuple(x//g for x in z))
        R=np.array(sorted(R));Q=P.astype(int)
        V=Q@R[:,:-1].T+R[:,-1];assert V.min()>=0
        # each row is a facet: rank of its vertices
        for j in range(len(R)):
            W=Q[V[:,j]==0];assert np.linalg.matrix_rank(np.c_[W,np.ones(len(W))])==len(v),(m,R[j])
        s.f[m]=(v,R,Q,V);return s.f[m]
if __name__=='__main__':
    for tag in sys.argv[1:]:
        u=Uf(tag);t0=time.time();neg=0;big=0;dg=0;rk=0;mx=0
        for m in sorted(u.raw,key=lambda m:-bin(m).count('1')):
            if u.raw[m] is None or not u.raw[m]:continue
            try:f=u.facets(m)
            except Exception as e:
                print(tag,bin(m),'fail',type(e).__name__,str(e)[:80]);continue
            if f is None:neg+=1;continue
            v,R,Q,V=f;L=np.array([-1]*len(v)+[0]);
            dep=[j for j in range(len(R)) if R[j][-1]!=0 and not (R[j][:-1]<0).all()]
            Z=(V[:,dep]==0);n=Z.sum(1);big=max(big,n.max() if len(dep) else 0);mx=max(mx,len(R))
            rk=max([rk]+[np.linalg.matrix_rank(R[dep][z]) for z in Z if z.any()])
        print(tag,'sectors',len(u.raw),'negative coeffs',neg,'max rows',mx,'d-dependent rows at a common exponent: count',big,'rank',rk,round(time.time()-t0,1),flush=True)
