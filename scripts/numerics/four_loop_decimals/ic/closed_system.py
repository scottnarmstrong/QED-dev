"""The system in K with all divergent boundary terms cancelled (modulo a prime, at one value of K)."""
from boundary_terms import *
X='X'
def fm(m): return [(1,('Q',1,(('L',2),))),(-h,('JK',1,()))] if m==X else [(1,m)]
def nmx(m): return m if isinstance(m,str) else nm(m)
class Sys:
    def __init__(o,K,seed=5,npt=75):
        o.K=K; R=random.Random(seed); o.P=[LP(K,R.randrange(p)) for _ in range(npt)]
        Rm=matL(o.P); o.S0=solve_series(Rm,K,'0'); o.Si=solve_series(Rm,K,'inf')
    def reduce(o,cols,forms,tg):
        P=o.P; n=len(COMP); nc,nf,nt=len(cols),len(forms),len(tg); W=nc+nf+2+nt; M=[[] for _ in range(n*len(P))]
        for a,q in enumerate(P):
            vecs=[]
            for c,k,e in cols:
                f=q.f(e); lg=sum(j*(inv(q.den[x])) for x,j in e)%p; v=[f*x%p for x in q.dv('L',c,k)]; v[CI[c,k]]=(v[CI[c,k]]+f*lg)%p; vecs.append(v)
            for m in forms:
                v=[0]*n
                for co,(c,k,e) in fm(m): v[CI[c,k]]=(v[CI[c,k]]+co*q.f(e))%p
                vecs.append(v)
            vecs+=[[0]*n,[0]*n]
            for t in tg: vecs.append(t(q))
            for j in range(n): M[a*n+j]=[v[j] for v in vecs]
        div={}; vr=[[0]*W,[0]*W]
        for i,m in enumerate(cols):
            d,v=bdrow(o.S0,o.Si,m)
            for key,x in d.items(): div.setdefault(key,{})[i]=x
            vr[0][i],vr[1][i]=v
        vr[0][nc+nf]=p-1; vr[1][nc+nf+1]=p-1
        for d in div.values(): r=[0]*W; [r.__setitem__(i,x) for i,x in d.items()]; M.append(r)
        M+=vr
        m=nmod_mat(len(M),W,[x%p for r in M for x in r],p); E,rk=m.rref(); piv=[];c=0
        for i in range(rk):
            while int(E[i,c])==0: c+=1
            piv.append(c);c+=1
        out=[]; lab=list(cols)+list(forms)+['one','JKone']
        for j in range(nt):
            c=nc+nf+2+j; out.append(None if c in piv else [(lab[piv[i]],piv[i]<nc,int(E[i,c])) for i in range(rk) if int(E[i,c]) and piv[i]<c])
        return out,[lab[c] for c in piv if nc<=c<nc+nf+2],(len(M),nc,nf,len(div),rk)
    def dK(o,m):
        if m=='one': return lambda q:[0]*len(COMP)
        fs=[(co,dKf(x)) for co,x in fm(m)]
        def t(q):
            r=[0]*len(COMP)
            for co,f in fs: r=[(a+co*b)%p for a,b in zip(r,f(q))]
            return r
        return t
    def close(o,cols,forms,show=True,start=None):
        done={}; cert={}; tg=[('main',lambda q:q.main())] if start is None else [(m,o.dK(m)) for m in start]
        while tg:
            out,ind,sz=o.reduce(cols,forms,[t for _,t in tg]); new=[]
            for (x,_),r in zip(tg,out):
                done[x]=None if r is None else {a:v for a,b,v in r if not b}; cert[x]=None if r is None else {a:v for a,b,v in r if b}
                if done[x]: new+=[a for a in done[x] if a not in new and a not in('one','JKone')]
                if show: print(x if x=='main' else 'dK '+nmx(x),'->',None if r is None else ' '.join(nmx(m) for m in done[x]),'| cert',cert[x] and len(cert[x]),flush=True)
            tg=[(m,o.dK(m)) for m in new if m not in done]
        if show: print('size',sz,'independent',' '.join(nmx(m) for m in ind))
        return done,cert
