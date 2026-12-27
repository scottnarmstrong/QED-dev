# per point: connection and target in the finite basis, digits separated by three values of e
import sys,asm
from lat import *
import numpy as np
MIR=dict(a2='a0',c2='c0',g1='g0',h2='h1',i2='i1')
def sect(fn,k):
    fn=fn.replace('/c1.','/c1h.').replace('/kc1.','/kc1h.')
    L=[l for l in open(fn) if l.startswith(('TARGET','W'))]; n=[i for i,l in enumerate(L) if l.startswith('TARGET')]+[None]
    return L[n[k]:n[k+1]]
nm=pickle.load(open('nm.pkl','rb'))[0]; N=len(G)
W8=dict(zip('abcdghij',(1,2,1,2,1,1,1,1)))
lb=[]
for r,l,z,dd in nm:
    ph=int(r[1]); lb.append((r,tuple(x+(j==ph) for j,x in enumerate(l)) if dd else l,z))
def Rm(suffix,k,conv,m):
    F={}
    if suffix[0]=='n': # conversion between families at the shifted point
        U={}
        for t in ('a0','a1'):
            for l in sect('pt/u%s.%s'%(t,suffix),k):
                if l[0]=='W': w,d=parse(l);U[t,tuple(map(int,w[1:].split(',')))]=d
        gset=set(gi); memo={}
        def conv(t,m1):
            if (t,m1) in gset: return {gi[t,m1]:I(1)}
            if (t,m1) not in memo:
                r,l=image[t,m1]; memo[t,m1]={gi[r,l]:I(1)} if (r,l) in gset else lin_global(conv,r,U[r,l])
            return memo[t,m1]
    for t in ('a0','a1','c0','c1'):
        for l in sect('pt/k%s.%s'%(t,suffix),k):
            if l[0]=='W': w,d=parse(l);F[t,tuple(map(int,w[1:].split(',')))]=d
    ez=I(m)*X(1,1,INF)
    out=[]
    for r,l,z in lb:
        v=lin_global(conv,r,F[r,l])
        for _ in range(z): v={g:e*ez for g,e in v.items()}
        out.append(v)
    return out
def matinv(R):
    """inverse over the field of q-adic numbers with pivots of least valuation"""
    A=[[R[i].get(j,Z) for j in range(N)] for i in range(N)]; J=[[I(int(i==j)) if i==j else Z for j in range(N)] for i in range(N)]
    rows=list(range(N));P={}
    for c in range(N):
        p=min((i for i in rows if A[i][c].u),key=lambda i:A[i][c].v); rows.remove(p);P[c]=p;iv=A[p][c].inv()
        A[p]=[a*iv if a.u else a for a in A[p]];J[p]=[a*iv if a.u else a for a in J[p]]
        nzA=[k for k in range(N) if A[p][k].u];nzJ=[k for k in range(N) if J[p][k].u]
        for i in range(N):
            if i!=p and A[i][c].u:
                f=-A[i][c]
                for k in nzA: A[i][k]=A[i][k]+f*A[p][k]
                for k in nzJ: J[i][k]=J[i][k]+f*J[p][k]
    return [J[P[c]] for c in range(N)]
def point(c,j,m):
    T=1001+8*c+j;k=(m-1)*8+j
    D={t:dict(parse(l) for l in sect('pt/%s.%d'%(t,c),k)) for t in TAGS if t not in MIR}
    for a,b in MIR.items(): D[a]=dict(TARGET=D[b]['TARGET']) # used only through the weights below
    A,ct=globalize({t:(D[t] if t not in MIR else dict(TARGET={})) for t in TAGS},T); conv=globalize.conv
    tot={}
    for t in TAGS:
        if t in MIR: continue
        w=W8[t[0]]*(2 if t in MIR.values() else 1)
        for i,e in ct[t].items(): e=e*I(w); tot[i]=tot[i]+e if i in tot else e
    R0,R1,R2=[Rm(s,k,conv,m) for s in ('%d'%c,'n1.%d'%c,'n2.%d'%c)]
    # derivative with step q^6
    h=X(1,-6,INF); half=I(2).inv(); DR=[]
    for a,b,d in zip(R0,R1,R2):
        v={}
        for g in set(a)|set(b)|set(d):
            e=(a.get(g,Z)*I(-3)*half+b.get(g,Z)*I(2)+d.get(g,Z)*-half)*h; v[g]=X(e.u,e.v,min(e.a,min([x[g].v for x in (a,b,d) if g in x and x[g].u],default=0)+12)) if e.a>e.v else e
        for g,e in a.items():
            for hh in range(N):
                if (g,hh) in A: x=e*A[g,hh]; v[hh]=v[hh]+x if hh in v else x
        DR.append(v)
    J=matinv(R0)
    def right(v):
        o=[Z]*N
        for g,e in v.items():
            if e.u:
                for l in range(N):
                    if J[g][l].u: o[l]=o[l]+e*J[g][l]
        return o
    return [right(v) for v in DR],right(tot)
if __name__=='__main__':
    c=int(sys.argv[1])
    for j in range(8):
        P=[point(c,j,m) for m in (1,2,3)]; bad=0
        A=np.zeros((3,N,N),dtype=np.int64);H=np.zeros((N,N),dtype=np.int64);C=np.zeros((4,N),dtype=np.int64)
        def split(e,sh):  # e[m] = sum_k (mq)^(k-sh) f_k : digits of f_0,f_1,f_2 modulo q
            y=[x*X(1,sh,INF)*(I(m)*I(1) if sh else I(1)) if sh==1 else (x*X(1,2,INF)*I(m*m) if sh==2 else x) for m,x in zip((1,2,3),e)]
            if any(x.u and x.v<0 for x in y): return None
            assert all(x.a>=3 for x in y),[x.a for x in y]
            v=[(x.u*q**x.v)%q**3 if x.u else 0 for x in y]
            f0=v[0]%q  # f0 as an integer lift: use differences
            d1=(v[1]-v[0])%q**3; d2=(v[2]-2*v[1]+v[0])%q**3
            assert d1%q==0 and d2%q**2==0,(d1%q,d2%q**2)
            f2=(d2//q**2)*pow(2,-1,q)%q; f1=(d1//q-3*q*f2)%q
            return f0,f1,f2
        for a in range(N):
            for b in range(N):
                e=[P[m][0][a][b] for m in range(3)]
                if any(x.u for x in e):
                    s=split(e,0)
                    if s is None: bad+=1;continue
                    A[:,a,b]=s; w=[(x.u*q**x.v)%q**3 if x.u else 0 for x in e]; H[a,b]=(3*w[0]-3*w[1]+w[2])%q**3
            e=[P[m][1][a] for m in range(3)]
            if any(x.u and x.v<-2 for x in e): C[3,a]=-1; continue
            s=split(e,2); C[2,a],C[1,a],C[0,a]=s
        np.savez('pt/r%d.npz'%(1001+8*c+j),A=A,C=C,H=H); print(1001+8*c+j,'poles',bad,'nonzero',[(A[k]!=0).sum() for k in range(3)],[(C[k]!=0).sum() for k in range(4)],flush=True)
