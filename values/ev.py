import sys,math,random
def load(fn):
    L=[l.split() for l in open(fn).read().split('\n') if l]; n,NE,ng,nsb=map(int,L[0]); ln=[list(map(int,r)) for r in L[1:1+NE]]; sb=[list(map(float,r)) for r in L[1+NE:1+NE+nsb]]; i=1+NE+nsb; G=[]
    for _ in range(ng):
        h=list(map(int,L[i])); T=[]
        for t in L[i+1:i+1+h[1]]:
            np=int(t[2*NE]); q=2*NE+1; T.append((list(map(int,t[:NE])),list(map(int,t[NE:2*NE])),[(int(t[q+2*k]),int(t[q+2*k+1])) for k in range(np)],tuple(map(int,t[q+2*np:q+2*np+3])),float(t[-1])))
        G.append((h[0],h[2:2+NE],h[2+NE:2+NE+n],h[2+NE+n:],T)); i+=1+h[1]
    return n,NE,ln,sb,G
def terms(D,g,ph,el):
    import numpy as np
    n,NE,ln,sb,G=D; sg,lev,pl,ex,T=G[g]; U=1;Phi=0;y=[0]*NE;C={};Z={}
    for q in range(3):
        g=[i for i in range(n) if pl[i]==q]; E=[e for e in range(NE) if lev[e]==q]
        if not g: continue
        A=np.diag([ph[i] for i in g]).astype(float); v=np.zeros(len(g))
        vec={e:np.array([ln[e][i] for i in g],float) for e in E}
        for e in E: A+=el[e]*np.outer(vec[e],vec[e]); v+=el[e]*vec[e]
        I=np.linalg.inv(A); U*=np.linalg.det(A); Phi+= sum(ph[i] for i in g) if ex[q] else v@I@v
        for e in E:
            y[e]=1-vec[e]@I@v
            for h in E: C[e,h]=vec[e]@I@vec[h]/2
            for s in range(len(sb)): Z[s,e]=-vec[e]@I@sum(el[f]*vec[f]*sb[s][f]/2 for f in E)
    r=[]
    for c,yp,pr,z,v in T:
        N=n+sum(c); m=N-2*n-len(pr); t=v*math.factorial(m-1)*Phi**-m/U**2*sg
        for e in range(NE): t*=el[e]**(c[e]-1)/math.factorial(max(c[e]-1,0))*y[e]**yp[e]
        for a,b in pr: t*=C[a,b]
        if z[0]>=0: t*=z[2]/2+(Z[z[0],z[1]] if z[1]>=0 else 0)
        r.append((t,(c,yp,pr,z,v)))
    return r
if __name__=='__main__':
    D=load('S_%s.txt'%sys.argv[1]); g=int(sys.argv[2]); x=[1,1.3,.7,.9,1.1,.8]; 
    for b in range(6):
        if int(sys.argv[3])>>b&1: x[b]*=1e-3
    p=math.prod(x); r=terms(D,g,x[:3],x[3:]); print(D[4][g][:4],sum(t for t,_ in r)*p)
    for t,k in sorted(r,key=lambda q:-abs(q[0]))[:12]: print('%.4e'%(t*p),k)
