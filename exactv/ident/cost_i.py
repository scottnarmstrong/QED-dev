"""f3i: size of the integrand and of the mean in several loop bases, degrees in d, cost model of cost.py (cells + merges); f3h check = 0.2576 M"""
import cost; from cost import *; import lnum_i; from lnum_i import iLine,iExt,iNuL,labels; import itertools,resource
from degd_f import info,content
def st(f): CNT.clear(); PEAK[0]=0; r=f(); s=CNT['cell']+CNT['merge']; CNT.clear(); return r,s
T,S=labels(); T=T+S; ID=[[1,0,0],[0,1,0],[0,0,1]]
def inv3(B):
    from flint import fmpz_mat; Mi=fmpz_mat(B).inv(); return [[int(Mi[i,j]) for j in range(3)] for i in range(3)]
def basis(B,w):
    """new loop momenta x_i = B_i . k - w_i p ; lines l = v.k = (v B^-1) . (x + w p)"""
    I=inv3(B); r=[]
    for v,e in zip(iLine,iExt): u=[sum(v[i]*I[i][j] for i in range(3)) for j in range(3)]; r.append(den(u,e,sum(x*y for x,y in zip(u,w))))
    return r
VS=[5,4,6,3,7,8,1,2,0]; out=[]
for nm,B in (('k1,k2,k3',ID),('k1,k12,k13',[[1,0,0],[1,1,0],[1,0,1]]),('k1,k2,k123',[[1,0,0],[0,1,0],[1,1,1]]),('k12,k13,k123',[[1,1,0],[1,0,1],[1,1,1]]),('k2,k3,k123',[[0,1,0],[0,0,1],[1,1,1]])):
    for w in itertools.product((0,1),repeat=3):
        if nm in('k1,k2,k3',) and (w[1] or w[2]): continue
        D=basis(B,w)
        if sum(map(len,D))>34: continue
        R,a=st(lambda:expand(T,iNuL,D,VS,5)); out.append((len(R),nm,w,a,sum(map(len,D))))
for x in sorted(out)[:10]: print('basis',x[1],'shift',x[2],'| terms of D',x[4],'| integrand at one d: terms',x[0],'steps',x[3])
