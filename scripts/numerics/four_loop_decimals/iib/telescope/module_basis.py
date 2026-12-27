"""The basis of the module found above (library)."""
import pickle, sys
from flint import nmod_poly,nmod_mat
import os
p=int(os.environ.get("PRIME",str((1<<61)-1)))
keys,r_,C_=pickle.load(open('tele4.pkl','rb'))
def module(u0,rows0=None,T=24):
    xT=nmod_poly([0]*T+[1],p);sh=nmod_poly([u0,1],p)
    def ser(ND):
        N,D=(nmod_poly(x,p) for x in ND);N=N(sh);D=D(sh);inv=nmod_poly([pow(int(D[0]),-1,p)],p);m=1
        while m<T:m*=2;inv=(inv*(nmod_poly([2],p)-D*inv%xT))%xT
        return N*inv%xT
    Cs={k:ser(v) for k,v in C_.items()};jac=ser(([p-1,0,1],[0,0,1]));Z=nmod_poly([],p)
    v={k:ser(x) for k,x in r_.items()};rows=[]
    for it in range(17):
        rows.append([int(v.get(k,Z)[0]) for k in keys]);w={k:x.derivative() for k,x in v.items()}
        for (a,b),c in Cs.items():
            if a in v:w[b]=(w.get(b,Z)+v[a]*c%xT*jac)%xT
        v=w
    m,rk=nmod_mat(rows,p).rref();return m,rk
if __name__=='__main__':
    m,rk=module(987654321987);nm=lambda k:'%d:%s%d%s'%(k[0],k[1][0],k[1][1],"'"*k[1][2]);print('rank',rk)
    from fractions import Fraction
    for i in range(rk):
        row=[int(m[i,j]) for j in range(len(keys))];print(' '.join(nm(keys[j])+('' if x==1 else '*') for j,x in enumerate(row) if x))
