import numpy as np,glob,pickle,sys,collections
from flint import nmod_poly,nmod,nmod_mat
q=32749
fs=sorted(glob.glob('pt/r*.npz')); xs=[int(f[4+0:].split('r')[-1].split('.')[0]) for f in fs]; n=len(xs)
Z=[np.load(f) for f in fs]; A=np.array([z['A'] for z in Z]);C=np.array([z['C'] for z in Z]);N=A.shape[2]
nm=pickle.load(open('nm.pkl','rb'))[0]
def ratrec(ys):
    ys=[int(y) for y in ys]; M=nmod_poly([1],q);f=nmod_poly([0],q)
    for x,y in zip(xs,ys):
        r=(nmod(y,q)-f(nmod(x,q)))/M(nmod(x,q)); f=f+M*nmod_poly([int(r)],q);M=M*nmod_poly([-x%q,1],q)
    r0,r1=M,f;t0,t1=nmod_poly([0],q),nmod_poly([1],q);best=None
    while True:
        cand=(max(r1.degree(),0)+t1.degree(),r1,t1)
        if best is None or cand[0]<best[0]:best=cand
        if r1.degree()<0:break
        w=r0//r1;r0,r1=r1,r0-w*r1;t0,t1=t1,t0-w*t1
    _,a,b=best;iv=nmod_poly([int(1/b[b.degree()])],q);return a*iv,b*iv,best[0]
def rec(arr):
    out={}
    for ix in np.ndindex(arr.shape[1:]):
        y=arr[(slice(None),)+ix]
        if y.any(): out[ix]=ratrec(y)
    return out
if __name__=='__main__':
    print('points',n)
    RA=[rec(A[:,k]) for k in range(3)];RC=[rec(C[:,k]) for k in range(3)]
    for nme,R in (('A',RA),('C',RC)):
        for k in range(3):
            t=[v[2] for v in R[k].values()]; print(nme,k,'entries',len(t),'degree sums: max',max(t),'median',sorted(t)[len(t)//2],'not determined',sum(a>n-4 for a in t))
    den=collections.Counter()
    for v in RA[0].values():
        b=v[1]
        for r,nmr in ((0,'0'),(1,'1'),(4,'4'),(16,'16')):
            m=0
            while b.degree()>0 and int(b(nmod(r,q)))==0:b=b//nmod_poly([-r%q,1],q);m+=1
            if m: den[nmr,m]+=1
        if b.degree()>0: den['other',tuple(int(c) for c in b.coeffs()) if b.degree()<3 else b.degree()]+=1
    print('denominators of A0',den.most_common(30))
    pickle.dump(([{k:([int(c) for c in v[0].coeffs()],[int(c) for c in v[1].coeffs()]) for k,v in R.items()} for R in RA],[{k:([int(c) for c in v[0].coeffs()],[int(c) for c in v[1].coeffs()]) for k,v in R.items()} for R in RC]),open('sys.pkl','wb'))
