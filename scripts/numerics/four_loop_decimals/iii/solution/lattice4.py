"""A reduced lattice basis of the analytic solutions at 4 whose low coefficients are integers. Writes lat4.pkl."""
import sys; sys.argv=['x','30','300']
from count import *; from flint import fmpz_mat, fmpz; from math import lcm
B,P=an(4); Kx=16; Y,Gm,P,_=local(4,Kx,s=0,kmin=0,Kex=Kx); rho=fmpq(7,4)
def col(M): return [[fmpq(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())]
g=[]; K_=[]
for k in range(Kx):
    m=Gm.get(k,{}).get(0); v=[fmpq(0)]*25
    if m is not None: v=col(m*B)[0]+[fmpq(0)]
    if k==0: v[24]=v[24]+1
    g.append(v)
z=[fmpq(0)]*25
for k in range(Kx):
    a=lambda l,i: l[i] if 0<=i<len(l) else z
    K_.append([(6*a(g,k-1)[j]+a(g,k-2)[j]-(24*(k-1)+6)*a(K_,k-1)[j]-3*(k-2)*a(K_,k-2)[j])/(48*k+24) for j in range(25)])
T=fmpq_mat(25,25)
for i in range(25): T[i,i]=1
allr=[]; import pickle,time; t0=time.time(); out={}
def nz(M): return fmpz_mat([[M[i,j] for j in range(25)] for i in range(25)])
for m_ in range(1,13):
    k=m_-1; r=rho**k
    new=[[x*r for x in q]+[fmpq(0)] for q in col(Y[k][0]*B)] if 0 in Y.get(k,{}) else []
    new+=[[x*r for x in g[k]],[x*r for x in K_[k]]]; new=[q for q in new if any(x!=0 for x in q)]; allr+=new
    A=fmpq_mat(len(new),25,[x for q in new for x in q])*T; Ar=[[A[i,j] for j in range(25)] for i in range(len(new))]
    if m_==1: # no old lattice yet
        d=1
        for q in Ar:
            for x in q: d=lcm(d,int(x.q))
        M=fmpz_mat([[int(x*d) for x in q] for q in Ar]); G_=M.hnf(); rk=G_.rank(); print('rank order 0',rk)
        G_=nz(G_)
    else:
        d=1
        for q in Ar:
            for x in q: d=lcm(d,int(x.q))
        M=fmpz_mat([[int(x*d)%d for x in q] for q in Ar]+[[d if i==j else 0 for j in range(25)] for i in range(25)]); G_=nz(M.hnf())
    if G_.det()==0: allr=allr; print('skip'); break
    T=T*(fmpq_mat(G_).inv()*fmpq(d))
    V=(fmpq_mat(len(allr),25,[x for q in allr for x in q])*T).transpose()
    V=fmpz_mat([[int(V[i,j].p) if V[i,j].q==1 else 1/0 for j in range(V.ncols())] for i in range(25)]); W,U=V.lll(transform=True)
    T=T*fmpq_mat(U.transpose()); mx=[max(abs(int(W[i,j])) for j in range(W.ncols())).bit_length() for i in range(25)]; out[m_]=T
    print('orders <',m_,'d bits',d.bit_length(),'bits of the largest entry',sorted(mx),'%.0fs'%(time.time()-t0),flush=True)
    pickle.dump({k:[[str(M[i,j]) for j in range(25)] for i in range(25)] for k,M in out.items()},open(STORE+'lat4.pkl','wb'))
# a basis for m = 6 whose last column is E: only G(0) is not zero (functions 1..49 vanish)
def withE(T,Tr):
    d=1
    for i in range(25):
        for j in range(25): d=lcm(d,int(T[i,j].q))
    M=fmpz_mat([[int(T[j,i]*d) for i in range(25)]+[0]*0 for i in range(0)] or [[int(T[i,j]*d) for i in range(25)] for j in range(25)])  # rows: lattice vectors
    H=M.hnf()  # upper triangular: the last row has only the last coordinate, which is that of G(0)
    assert all(H[24,j]==0 for j in range(24)) and H[24,24]!=0
    V=fmpq_mat(H).transpose()*(fmpq(1)/d)
    A=fmpq_mat(len(Tr),25,[x for q in Tr for x in q]); W=(A*V).transpose(); W=fmpz_mat([[int(W[i,j].p) for j in range(W.ncols())] for i in range(25)])
    e=W[24,:] if False else [int(W[24,j]) for j in range(W.ncols())]; ee=sum(x*x for x in e)
    def red(R,V):
        R=[[int(x) for x in r] for r in R]
        for i in range(24):
            q=round(fmpq(sum(x*y for x,y in zip(R[i],e)),ee).__float__() if False else int((fmpq(2*sum(x*y for x,y in zip(R[i],e))+ee,2*ee)).floor()))
            R[i]=[x-q*y for x,y in zip(R[i],e)]; 
            for h in range(25): V[h,i]=V[h,i]-q*V[h,24]
        return R,V
    # project along E for the reduction (scaled by ee), then reduce modulo E
    P_=fmpz_mat([[ee*int(W[i,j])-sum(int(W[i,h])*e[h] for h in range(W.ncols()))*e[j] for j in range(W.ncols())] for i in range(24)])
    L_,U=P_.lll(transform=True); V24=fmpq_mat(25,24,[V[i,j] for i in range(25) for j in range(24)])*fmpq_mat(U.transpose())
    V=fmpq_mat(25,25,[V24[i,j] if j<24 else V[i,24] for i in range(25) for j in range(25)]); W=(A*V).transpose(); R,V=red([[int(W[i,j].p) for j in range(W.ncols())] for i in range(25)],V)
    print('basis with E, bits',[max(map(abs,r)).bit_length() for r in R]); return V
n6=sum(1 for k in range(6) for q in ([1]*(49 if 0 in Y.get(k,{}) else 0)))
low=[]
for k in range(6):
    r=rho**k
    if 0 in Y.get(k,{}): low+=[[x*r for x in q]+[fmpq(0)] for q in col(Y[k][0]*B)]
    low+=[[x*r for x in g[k]],[x*r for x in K_[k]]]
low=[q for q in low if any(x!=0 for x in q)]
V=withE(out[6],low); out['E6']=V
assert all(V[i,24]==0 for i in range(24)) and V[24,24]!=0
Q_=out[6].inv()*V; assert all(Q_[i,j].q==1 for i in range(25) for j in range(25)) and abs(Q_.det())==1
pickle.dump({k:[[str(M[i,j]) for j in range(25)] for i in range(25)] for k,M in out.items()},open(STORE+'lat4.pkl','wb')); print('written')
