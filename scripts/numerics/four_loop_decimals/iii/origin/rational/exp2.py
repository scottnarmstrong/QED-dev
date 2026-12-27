import pickle,sys
from fractions import Fraction as Fr
BN,R=pickle.load(open('ct2/ct2.pkl','rb')); F=['tt','Lg','Bt','V','S212','S312','S213','M8','S3']; ix={b:i for i,b in enumerate(F)}
def trans(R):
    """replace Tt = (tt + e Lg)/T in the second index; collect equal denominators"""
    o={}
    def put(k,b,s,r):
        o.setdefault((k,b,s),[]).append(r)
    for (k,b,s),(p,d) in R.items():
        if b=='Tt':
            d2=dict(d);d2[0]=d2.get(0,0)+1; put(k,'tt',s,(p,d2)); put(k,'Lg',s+1,(p,d2))
        else: put(k,b,s,(p,d))
    return o
def add(rs):
    PT=(0,1,2,4,16); D={z:max(r[1].get(z,0) for r in rs) for z in PT}; tot=[Fr(0)]
    for p,d in rs:
        p=list(p)
        for z in PT:
            for _ in range(D[z]-d.get(z,0)):
                p=[(p[i-1] if i else 0)-z*(p[i] if i<len(p) else 0) for i in range(len(p)+1)]
        tot=[(tot[i] if i<len(tot) else 0)+(p[i] if i<len(p) else 0) for i in range(max(len(p),len(tot)))]
    # cancel common factors
    for z in PT:
        while D[z] and any(tot):
            if sum(c*z**i for i,c in enumerate(tot))==0 :
                q=[Fr(0)]*(len(tot)-1);r=Fr(0)
                for i in range(len(tot)-1,0,-1): r=tot[i]+z*r;q[i-1]=r
                tot=q;D[z]-=1
            else: break
    while tot and tot[-1]==0: tot.pop()
    return (tot,{z:m for z,m in D.items() if m}) if tot else None
S={k:add(v) for k,v in trans(R).items()}; S={k:v for k,v in S.items() if v}
A={}
for (k,b,s),r in S.items():
    if k[0]=='D' and k[1]!='Tt': assert s>=0,(k,b,s,r); A.setdefault(s,{})[ix[k[1]],ix[b]]=r
A.setdefault(0,{})[1,0]=([Fr(1,2)],{0:1}); A.setdefault(1,{})[1,1]=([Fr(1,2)],{0:1})
C={(k,b,s):r for (k,b,s),r in S.items() if k[0]!='D'}
if __name__=='__main__':
    K=int(sys.argv[1]);n=len(F);dens={};E=[]
    for j in range(K):
        for (a,b),(p,d) in A.get(j,{}).items():
            t=tuple(d.get(z,0) for z in (0,1,2,4,16));c=dens.setdefault(t,len(dens))
            for k in range(j,K): E.append((k*n+a,(k-j)*n+b,c,p))
    P=[0,0,1,1,1,2,1,1,0]
    bl=[[0],[8],[1],[2],[3],[5,6],[4],[7]]
    with open('ct2/s.txt','w') as f:
        f.write('%d %d\n'%(K*n,len(dens))); [f.write(' '.join(map(str,t))+'\n') for t in dens]
        f.write('%d\n'%(K*len(bl)))
        for k in range(K):
            for b in bl: f.write(str(len(b))+' '+' '.join(str(k*n+i) for i in b)+'\n')
        f.write(' '.join(map(str,P*K))+'\n%d\n'%len(E))
        for a,b,c,p in E: f.write('%d %d %d %d '%(a,b,c,len(p))+' '.join(str(x) for x in p)+'\n')
    pickle.dump((F,A,C),open('ct2/ex.pkl','wb')); print({k:min(s for (kk,b,s) in C if kk==k) for k in sorted({k for k,_,_ in C})},'orders',sorted(A))
