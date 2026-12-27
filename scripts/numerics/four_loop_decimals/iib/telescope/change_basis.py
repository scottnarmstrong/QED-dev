"""A change of basis applied to the samples."""
import pickle, glob, os, sys
from ratrec import p
tag=os.environ['TAG'];inv=lambda x:pow(x%p,-1,p)
for f in sorted(glob.glob('tele7_%s_[1-9].pkl'%tag)):
    out=[]
    for u,M,G in pickle.load(open(f,'rb')):
        c=(5*u**3+19*u*u-7*u-1)%p;dc=(15*u*u+38*u-7)%p;q=(1+u)*inv(u)%p;dq=-inv(u*u)%p;us=-u*u*inv(1-u*u)%p
        M=[list(r) for r in M];G=list(G)
        # rows: M1=T'T^-1.. first T M + dT/ds, then times T^-1
        r1=[c*x%p for x in M[1]];r1[1]=(r1[1]+dc*us)%p
        r4=[(x+q*y)%p for x,y in zip(M[4],M[1])];r4[1]=(r4[1]+dq*us)%p
        M[1],M[4]=r1,r4;ic=inv(c)
        for r in M+[G]:r[1]=(r[1]-q*r[4])*ic%p         # column of F1': F1=F1'/c, F4=F4'-q F1'/c
        out.append((u,M,G))
    pickle.dump(out,open(f.replace('tele7_','tr_'),'wb'))
keys,W=pickle.load(open('tele6_%s.pkl'%tag,'rb'))
from flint import nmod_poly as Q
P_=lambda x:Q([a%p for a in x],p);C=P_([-1,-7,19,5])
def add(a,b):
    N=a[0]*b[1]+b[0]*a[1];D=a[1]*b[1];g=N.gcd(D) if N else D;return N//g,D//g
def tim(a,n,d):
    N=a[0]*n;D=a[1]*d;g=N.gcd(D);return N//g,D//g
w=[{k:(P_(n),P_(d)) for k,(n,d) in x.items()} for x in W]
w4=dict(w[4])
for k,x in w[1].items():
    y=tim(x,P_([1,1]),P_([0,1]));w4[k]=add(w4[k],y) if k in w4 else y
w4={k:x for k,x in w4.items() if x[0]};w1={k:tim(x,C,P_([1])) for k,x in w[1].items()};w[1],w[4]=w1,w4
def mon(x):
    n,d=x;lc=P_([inv(int(d[d.degree()]))]);n,d=n*lc,d*lc;return [int(a) for a in n],[int(a) for a in d]
pickle.dump((keys,[{k:mon(x) for k,x in z.items()} for z in w]),open('w_%s.pkl'%tag,'wb'))
from ratrec import liftpair
for i in (1,4):print(i,{k:([str(a) for a in liftpair(*[P_(z) for z in mon(x)])[0]],[str(a) for a in liftpair(*[P_(z) for z in mon(x)])[1]]) for k,x in w[i].items()})
