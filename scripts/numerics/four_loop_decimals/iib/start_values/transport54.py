"""Values of the 54 functions at a point from the 29-component data (executed by start_values.py)."""
import sys;sys.argv=['x','500','150']
src=open('transport29.py').read().split("if __name__=='__main__':")[0];exec(src)
from flint import fmpq_poly,fmpq
from read_coefficients import coef
def pq(x):
    c={}
    for t in x.replace('-','+-').replace(' ','').replace('*','').split('+'):
        if not t:continue
        a,b=(t.split('u') if 'u' in t else (t,None));e=0 if b is None else (int(b[1:]) if b else 1);a={'':'1','-':'-1'}.get(a,a);c[e]=c.get(e,0)+int(a)
    return [c.get(i,0) for i in range(max(c)+1)]
keys,M,G=pickle.load(open('../telescope/sys54.pkl','rb'))
Mf=[(i,j,[arb(c) for c in pq(a)],[arb(c) for c in pq(b)]) for (i,j),(a,b) in M.items()];Gf=[(j,[arb(c) for c in pq(a)],[arb(c) for c in pq(b)]) for j,(a,b) in G.items()]
W=[{k:([arb(1)],[arb(1)])} for k in keys]
def st(u,dig):
    s=((1-u)**2/u).mid();out,pi,G=start(s,dig);return [out[k].mid() for k in keys]+pi,G
def pan(u0,h,P):
    ctx.cap=K;w=arb_series([0,1],K);u=u0+h*w;jac=-(1-u*u)/(u*u)*h;ser=lambda c:arb_series([arb_poly(c)(arb_poly([u0,h]))[i] for i in range(K)],K);A=[];ca={}
    for i,j,n,d in Mf:
        kd=tuple(map(str,d))
        if kd not in ca:ca[kd]=jac/ser(d)
        q=ser(n)*ca[kd];A.append((i,j,[q[m].mid() for m in range(K)]))
    X=[list(P)]
    for k in range(K-1):
        y=[arb(0)]*54
        for i,j,q in A:y[i]+=sum((q[m]*X[k-m][j] for m in range(k+1)),arb(0))
        X.append([(a/(k+1)).mid() for a in y])
    return [sum((X[k][j] for k in range(K)),arb(0)).mid() for j in range(54)]
