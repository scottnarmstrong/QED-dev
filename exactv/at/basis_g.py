from data_g import *
from fractions import Fraction as Fr
import time
def inv3(M):
    A_=[[Fr(x) for x in r]+[Fr(int(i==j)) for j in range(3)] for i,r in enumerate(M)]
    for c in range(3):
        p=next((r for r in range(c,3) if A_[r][c]),None)
        if p is None: return None
        A_[c],A_[p]=A_[p],A_[c]; A_[c]=[z/A_[c][c] for z in A_[c]]
        for r in range(3):
            if r!=c: A_[r]=[u-A_[r][c]*v for u,v in zip(A_[r],A_[c])]
    return [r[3:] for r in A_]
def rebase(V,tr,shift=(1,1,1)):
    """new loop momenta u_i = V[tr_i].(k,p) (with the p part if shift_i) ; returns V' in the new basis"""
    B=inv3([V[t][:3] for t in tr])
    if B is None: return None
    out=[]
    for v in V:
        c=[sum(v[a]*B[a][i] for a in range(3)) for i in range(3)]; p=v[3]-sum(c[i]*V[t][3]*s for i,(t,s) in enumerate(zip(tr,shift)))
        if any(z.denominator!=1 for z in c+[Fr(p)]): return None
        out.append([int(z) for z in c]+[int(p)])
    return out
full=lambda X:scal(stein(X,(0,1,2),*FULL))
def atoms_of(V_):
    M=[[lin({l:V_[l][a]*V_[l][b] for l in range(n)}) for b in range(3)] for a in range(3)]; b=[lin({l:V_[l][a]*V_[l][3] for l in range(n)}) for a in range(3)]
    def det(I,J):
        if not I: return ONEp
        r={}
        for t,j in enumerate(J): r=padd(r,psc(pmul(M[I[0]][j],det(I[1:],J[:t]+J[t+1:])),(-1)**t))
        return r
    al=(0,1,2); adj=[[psc(det(tuple(i for i in al if i!=q_),tuple(j for j in al if j!=p)),(-1)**(p+q_)) for q_ in al] for p in al]
    return {**{'r%d%d'%(i,j):adj[i][j] for i in al for j in al if i<=j},**{'m%d'%i:padd(*[pmul(adj[i][j],b[j]) for j in al]) for i in al}}
UG=P['UG']; FG=P['FG']
NF=[w for w in RAYS if order(FG,w)>=order(UG,w)]
def test(V_):
    fam=dict(FD['f']); fam['V']=V_; E=full(toX(collect(fam))); Ms={tuple(map(int,e[1:10])) for e in E.to_dict()}; at=atoms_of(V_); names=AN[1:10]; bad=[]
    for w in NF:
        oU=order(UG,w); oA=[order(at[k],w)-oU if at[k] else 0 for k in names]; base=sum(a*b for a,b in zip(NU,w))-2*oU
        o=[base+sum(a*b for a,b in zip(m,oA)) for m in Ms]
        if min(o)<0: bad.append((min(o),sum(z<0 for z in o),w))
    return E,len(Ms),bad
if __name__=='__main__':
    seen=[]
    for tr in itertools.combinations(range(7),3):
        V_=rebase(V,tr)
        if V_ is None: continue
        E,k,bad=test(V_); seen.append((len(bad),k,tr)); print(tr,'monomials',k,'bad rays',len(bad),sorted(bad)[:2],flush=True)
