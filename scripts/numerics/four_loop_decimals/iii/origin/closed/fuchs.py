import sys; 
from blocks import *; from gauge import *
import random,pickle
O,F,Pr=loadF('high'); A=matrix(F,Pr); SC=[c for c,r in scc(A,list(F))]; L=[x for c in SC for x in c]
def run(rng0,rng4,path=(),rng1=(0,),verbose=False):
    s=Sys(A,L); s.L.append('G'); s.A['G']=dict(G0); bl=[]
    for c in SC:
        if len(c)==5: s.scale(('b21',0),(0,0,0,1,-1)); [balance(s,c,k1,fmpq(*map(int,(a.split('/')+['1'])[:2])),k2,fmpq(*map(int,(b.split('/')+['1'])[:2])),(pk,0)) for k1,a,k2,b,pk in path]; bl.append(c)
        elif len(c)==2:
            u,v=c; s.add(u,v,q(2)); s.add(v,u,q(fmpq(-1,4))); bl+= [[u],[v]]  # u=F37+2F36 ; F36-u/4=(2F36-F37)/4
            assert v not in s.A[u] and u not in s.A[v]
        else: bl.append(c)
    tgt={0:rng0,1:(0,),2:(0,),4:rng4,16:(0,)}
    for c in bl:
        if len(c)==1:
            i=c[0]; x=s.A[i].get(i,ZERO); e=[]
            for k,z in enumerate(PT):
                r=res(x,k); t=next(t for t in tgt[z] if (r-t).q==1); e.append(int((t-r).p))
            s.scale(i,e)
    log=[]
    for a in range(len(bl)):
        for b in range(a-1,-1,-1): offdiag(s,bl[a],bl[b],log)
    return s,bl,log
H=fmpq(1,2)
import basis1
def coords(row):
    o=dict(row)
    for k in [k for k in o if k in Pr]: o=radd(o,Pr[k],-o[k])
    a={j:o[j] for j in o if j in F}
    for j,x in a.items(): o=radd(o,F[j],-x)
    assert not o; return a
G0=coords(unp({0:basis1.G})[0])
if __name__=='__main__':
    P=pickle.load(open('bal.pkl','rb')); R=[]; done=set()
    for n,p in enumerate([()]+P[int(sys.argv[1]):int(sys.argv[2])]):
        s,bl,log=run((fmpq(0),H),(fmpq(0),-H),path=p)
        A_={k:x for k,x in s.flat().items() if k[0]!='G'}; gr=s.A['G']; gd=(len(gr),[max(x.d[i] for x in gr.values()) for i in range(5)],max(deginf(x) for x in gr.values())); pol=[max(x.d[i] for x in A_.values()) for i in range(5)]; di=max(deginf(x) for x in A_.values()); R.append((len(log),gd,sum(pol)+di,len(A_),n,pol,di,p,[(a[0],b[0],z,m) for a,b,z,m in log][:6]))
    R.sort(key=lambda x:(x[0],x[1][0],x[2])); [print(x) for x in R[:6]]
    pickle.dump(R[0][7],open('bestpath_%s.pkl'%sys.argv[1],'wb'))
