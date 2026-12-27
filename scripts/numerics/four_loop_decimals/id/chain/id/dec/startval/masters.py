"""The Taylor data of the master integrals at s = 0."""
from needs import *
sub=P([4,-2])
def ine(D): return {j:x(sub) for j,x in D.items()}
TOP=max(need.values()); 
steps=[];D=P([1])
for k in range(TOP+1):
    l=D
    for i in range(36):
        if k<=need[i]:
            for V in ('V0','V2','V7'): l=lcm(l,entry(inv[i],V,k)[1])
    steps.append(l//D); D=l
Dn=[];x=P([1])
for r in steps: x=x*r; Dn.append(x)
num={(i,v,k):(lambda nd:nd[0]*(Dn[k]//nd[1]))(entry(inv[i],V,k)) for i in range(36) for v,V in enumerate(('V0','V2','V7')) for k in range(need[i]+1)}
pos=[i for b in order for i in blocks[b]]
new={i:n for n,i in enumerate(pos)}
blk=[[new[i] for i in blocks[b]] for b in order]
rowsE=[]
for i in pos:
    q,m,h=R[i]; w=own[i]; b=sec(i)
    qq={j-w:2*h*x for j,x in ine(q).items()}
    ow=[(new[j],{k-w:x for k,x in ine(m[j]).items()}) for j in m if sec(j)==b]
    lo=[(new[j],v(m[j]),{k-v(m[j]):x for k,x in ine(m[j]).items()}) for j in m if sec(j)!=b]
    g=0
    from math import gcd
    for A in [qq]+[y for _,y in ow]+[y for *_,y in lo]:
        for x in A.values(): g=gcd(g,int(x.content()))
    dv=lambda A:{k:x//g for k,x in A.items()}
    rowsE.append(dict(w=w,M=need[i],q=dv(qq),own=sorted([(j,dv(y)) for j,y in ow],key=lambda z:z[0]),low=sorted([(j,k,dv(y)) for j,k,y in lo],key=lambda z:z[0])))
nn={(new[i],vv,k):x for (i,vv,k),x in num.items()}
nd=[need[i] for i in pos]
nrm=lambda x:sum(abs(int(c)) for c in x.coeffs())
if __name__=='__main__':
    print('steps',[str(r.factor()) for r in steps][:3],'deg',Dn[-1].degree())
    cof=[Dn[TOP]//Dn[k] for k in range(TOP+1)]
    bad=0;mxd=0;mxb=0
    for a_,r in enumerate(rowsE):
        lim=r['w']+r['M']
        for vv in range(3):
            T=lambda b,k:nn.get((b,vv,k),P([0]))*cof[k]
            nb=0
            for m in range(lim+1):
                x=P([0])
                for j,c in r['q'].items():
                    k=m-r['w']-j
                    if 0<=k<=nd[a_]: x+=c*k*T(a_,k)
                for b,c in r['own']:
                    for j,y in c.items():
                        k=m-r['w']-j
                        if 0<=k<=nd[b]: x-=y*T(b,k)
                for b,u,c in r['low']:
                    for j,y in c.items():
                        k=m-u-j
                        if 0<=k<=nd[b]: x-=y*T(b,k)
                if x!=0: bad+=1; print('row',a_,'V',vv,'order',m)
            N=lambda b:sum(nrm(nn[b,vv,k]) for k in range(nd[b]+1))
            import math
            pr=lambda c:sum(nrm(y) for y in c.values())
            mxd=max([mxd]+[y.degree() for c in [r['q']]+[c for _,c in r['own']]+[c for *_,c in r['low']] for y in c.values()])
    print('failing',bad,'deg row',mxd,'deg T',max(T_.degree()+ (Dn[TOP].degree()-Dn[k].degree()) for (b,_,k),T_ in nn.items() for T_ in [T_]))
    print('w',[r['w'] for r in rowsE],'M',nd,'blocks',blk)
    import itertools
    def det(M):
        n=len(M)
        if n==1: return M[0][0]
        return sum(((-1)**j)*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n))
    z=0
    for B in blk:
        for k in range(1,nd[B[0]]+1):
            o=[dict(rowsE[a_]['own']) for a_ in B]
            M=[[ (k*rowsE[a_]['q'].get(0,P([0])) if a_==b else P([0]))-o[i].get(b,{}).get(0,P([0])) for b in B] for i,a_ in enumerate(B)]
            if det(M)==0: z+=1; print('singular',B,k)
    print('singular',z,'chars',sum(len(str(int(c)))+2 for x in nn.values() for c in x.coeffs()),'row chars',sum(len(str(int(c)))+2 for r in rowsE for A in [r['q']]+[c for _,c in r['own']]+[c for *_,c in r['low']] for x in A.values() for c in x.coeffs()))
