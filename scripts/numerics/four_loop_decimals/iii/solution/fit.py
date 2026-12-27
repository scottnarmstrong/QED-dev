"""The parameters of the true solution on the subspace of the conditions. usage: fit.py end mu M"""
import sys; 
from high import *
import high,low as lw
end=lw.ARG[1]; mu=int(lw.ARG[2]); M=int(lw.ARG[3]); e,U,P,nr,p,h,f=low(end,mu); con=[d[f] for (m,j),d in sorted(U.items()) if f in d and (m<h or (m==h and j>0))]; B,rk=nullspace(con,P); c=B.ncols(); say(end,'rank',rk,'free',c)
F0,G0,K0=lowF(U,B,h,mu); g=lambda x: arb_mat(x)
W=extend(e,h,F0,g(G0),g(K0),M,c)
bad=0
for (m,j),d in U.items():
    for i in range(nr):
        v=(fmpq_mat([d[i]])*B).entries() if i in d else [fmpq(0)]*c
        for b in range(c):
            x=W.get(m,{}).get(j); x=x[i,b] if x is not None else arb(0); bad+=not x.contains(arb(v[b]).mid()) and abs(x-arb(v[b])).upper()>arb(2)**-900
say('low orders that differ',bad)

if M>60:
    val=arb_mat(nr,c)
    for m,y in W.items():
        if 0 in y: val+=y[0]
    neg=W.get(-1,{}).get(0); say('largest entry of the last order',max(float(abs(x).mid()) for x in W[M][0].entries()))
    T=pickle.load(open(H+'truth.pkl','rb'))[end]; T=arb_mat([[arb(x)] for x in T]); mid=lambda M_: arb_mat([[x.mid() for x in r] for r in M_.tolist()])
    val=mid(val); lg=lambda x: float((abs(x.mid())+arb(2)**-3000).log().mid())/0.6931471805599453
    # c pivots, the other equations are the test
    A=[r+[t] for r,t in zip(val.tolist(),[x[0] for x in T.tolist()])]; left=list(range(nr)); used=[]; piv=[]
    for q in range(c):
        s_=[max(lg(x) for x in A[i][:c]) if i in left else 0 for i in range(nr)]
        b=max((lg(A[i][j])-0,i,j) for i in left for j in range(c) if j not in [z[1] for z in used]); used.append((b[1],b[2])); left.remove(b[1]); piv.append(b[0]); p_=[(x/A[b[1]][b[2]]).mid() for x in A[b[1]]]; A[b[1]]=p_
        for i in range(nr):
            if i!=b[1] and A[i][b[2]]!=0: w=A[i][b[2]]; A[i]=[(x-w*y).mid() for x,y in zip(A[i],p_)]
    th=[None]*c
    for i,j in used: th[j]=A[i][c]
    say('smallest pivots 2^',[round(x) for x in sorted(piv)[:4]],'rest of the other equations 2^',[round(lg(A[i][c])) for i in left])
    for m in (-1,0,1):
        for j,z in W.get(m,{}).items(): print('  order',m,'log',j,'largest value',float(max(abs((z*arb_mat([[t] for t in th]))[i,0]).mid() for i in range(nr))))
    print('  limit of f',(W[h][0]*arb_mat([[t] for t in th]))[f,0].str(40,radius=False)); print('  parameters',[float(t.mid()) for t in th])
    pickle.dump(dict(end=end,mu=mu,th=[t.mid().str(200,radius=False) for t in th],B=[[str(B[i,j]) for j in range(c)] for i in range(P)]),open(H+f'fit_{end}.pkl','wb'))
