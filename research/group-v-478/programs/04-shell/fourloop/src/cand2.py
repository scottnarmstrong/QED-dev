"""cand2.py MAP OUT LO HI DOTS NPROC FIRSTID [photonmax]: convergent combinations with numerators of degree <= 2 in the scalar products (general polynomial, dimension 120 at four loops), power counting as linear conditions.
Arithmetic modulo 2^61-1 with rational reconstruction of the kernel vectors, which are then checked exactly against the conditions.
Written as labels: N expanded in products of D_a."""
import sys
from cand import *
P=2**61-1
def rat(x):
    r0,r1=P,x%P; t0,t1=0,1
    while r1>=2**29: q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    assert t1 and abs(t1)<2**29
    return Fr(r1,t1)
def nullp(rows,n):
    piv={}  # col -> row dict (reduced later)
    for r in rows:
        v={j:x%P for j,x in r.items() if x%P}
        while v:
            j=min(v)
            if j in piv:
                c=v[j]
                for k,x in piv[j].items():
                    y=(v.get(k,0)-c*x)%P
                    if y: v[k]=y
                    else: v.pop(k,None)
            else:
                c=pow(v[j],-1,P); piv[j]={k:x*c%P for k,x in v.items()}; break
    for j in sorted(piv,reverse=True):
        r=piv[j]
        for k in [k for k in r if k!=j and k in piv]:
            c=r[k]
            for l,x in piv[k].items():
                y=(r.get(l,0)-c*x)%P
                if y: r[l]=y
                else: r.pop(l,None)
    out=[]
    for f in range(n):
        if f in piv: continue
        v={f:Fr(1)}
        for j,r in piv.items():
            if f in r: v[j]=rat(-r[f])
        out.append(v)
    return out
class Sec2:
    def __init__(s,H,mask,deg=2):
        s.S=SecT(H,mask); s.H=H; L=H.L; N=H.N; s.deg=deg; one=N
        s.mon=[(a,b) for a in range(N+1) for b in range(a,N+1)]; s.mi={m:i for i,m in enumerate(s.mon)} # index N = constant 1
        names=[(i,j) for i in range(L) for j in range(i,L)]+[(i,L) for i in range(L)]
        vec=lambda a:H.lines[a][0]
        def region(base,big):
            """base: list of L vectors (columns k = sum base[t] x_t), big: set of t that are scaled. returns list per degree of rows (conditions: coefficient of the transformed monomials of that degree)"""
            lin=[] # original invariant -> {transformed invariant: coef}
            for i,j in names:
                r={}
                if j<L:
                    for a in range(L):
                        for b in range(L):
                            c=base[a][i]*base[b][j]
                            if c: k=H.ix[min(a,b),max(a,b)]; r[k]=r.get(k,0)+c
                else:
                    for a in range(L):
                        if base[a][i]: r[H.ix[a,L]]=base[a][i]
                lin.append(r)
            lin.append({N:Fr(1)})
            dg=[(i in big)+(j in big) for i,j in names]+[0]
            rows={}
            for m,(a,b) in enumerate(s.mon):
                for x,c in lin[a].items():
                    for y,e in lin[b].items():
                        t=(min(x,y),max(x,y)); q=rows.setdefault(t,{}); q[m]=q.get(m,0)+c*e
            by={}
            for (x,y),q in rows.items(): by.setdefault(dg[x]+dg[y],[]).append({k:c for k,c in q.items() if c})
            return by
        s.fl=[]; on=s.S.on
        for out,n,_ in s.S.fl:
            cl=[a for a in on if a not in out]; vs=[vec(a) for a in cl]
            Hs=null(vs,L) if vs else [[Fr(int(i==j)) for j in range(L)] for i in range(L)]
            piv=rref(vs,L)[1] if vs else []; K=[[Fr(int(j==p)) for j in range(L)] for p in piv]
            s.fl.append((out,n,region(Hs+K,set(range(len(Hs))))))
        s.so=[]
        for ph,el,n,_,_ in s.S.so:
            vs=[vec(a) for a in ph+el]; Hs=null(vs,L); piv=rref(vs,L)[1]; K=[[Fr(int(j==p)) for j in range(L)] for p in piv]
            s.so.append((ph,el,n,region(K+Hs,set(range(len(K))))))
    def space(s,nu):
        co=[]
        for out,n,by in s.fl:
            g=sum(nu[a] for a in out)-n
            if g<=0: return []
            for d,q in by.items():
                if d>2*g-1: co+=q
        for ph,el,n,by in s.so:
            g=n-2*sum(nu[a] for a in ph)-sum(nu[a] for a in el)
            if g<=-2*s.deg: return []
            for d,q in by.items():
                if d<1-g: co+=q
        s.co=[{k:x for k,x in r.items()} for r in co]
        W=nullp([{k:(x.numerator*pow(x.denominator,-1,P))%P for k,x in map(lambda t:(t[0],Fr(t[1])),r.items())} for r in co],len(s.mon))
        for w in W:
            for r in co: assert sum(x*w.get(k,0) for k,x in r.items())==0
        return W
    def labels(s,nu,w):
        """numerator (dict monomial index -> coef) as dict label->coef"""
        H=s.H; N=H.N; out={}
        lf=[]
        for k in range(N+1):
            q=[Fr(0)]*(N+1); q[k]=Fr(1); r=H.expand(q); lf.append([(a,x) for a,x in enumerate(r) if x])
        for m,c in w.items():
            a,b=s.mon[m]
            for x,y in lf[a]:
                for u,v in lf[b]:
                    e=list(nu)
                    if x<N: e[x]-=1
                    if u<N: e[u]-=1
                    e=tuple(e); out[e]=out.get(e,0)+c*y*v
        return {e:c for e,c in out.items() if c}
def work2(a):
    f,m,dots,phm=a; H=HS[f]; S=Sec2(H,m); base=[0]*H.N; res=[]
    for l in S.S.on: base[l]=1
    first=None
    for k in range(0,13):
        if first is not None and k>first+dots: break
        for c in cwr(S.S.on if phm>1 else S.S.el,k):
            nu=list(base)
            for l in c: nu[l]+=1
            if any(nu[l]>phm for l in S.S.ph): continue
            W=S.space(tuple(nu))
            if W and first is None: first=k
            for w in W:
                d=2 if any(S.mon[m][0]<H.N and S.mon[m][1]<H.N for m in w) else 1 if any(S.mon[m][0]<H.N for m in w) else 0
                res.append((d,tuple(nu),S.labels(nu,w)))
    return a,res
if __name__=='__main__':
    import multiprocessing as mp
    mpf,out,lo,hi,dots,nproc,tid=sys.argv[1],sys.argv[2],*map(int,sys.argv[3:8]); phm=int(sys.argv[8]) if len(sys.argv)>8 else 1
    HS,rec,(NF,L,N,n0)=readmap(mpf); reps=sorted({(c,d) for a,b,c,d,X in rec},key=lambda x:(-bin(x[1]).count('1'),x))
    only=set(tuple(map(int,x.split(':'))) for x in sys.argv[9].split(',')) if len(sys.argv)>9 else None
    todo=[(f,m,dots,phm) for f,m in reps if lo<=bin(m).count('1')<=hi and (only is None or (f,m) in only)]; st={}
    with mp.get_context('fork').Pool(nproc) as p, open(out,'w') as fo, open(out+'.ix','w') as fi:
        for a,res in p.imap(work2,todo):
            f,m=a[:2]; t=bin(m).count('1')
            for d,nu,lab in res:
                st[t,d]=st.get((t,d),0)+1
                for e,c in lab.items(): print(tid,f,*e,1,0,0,c,file=fo)
                print(tid,t,f,m,d,','.join(map(str,nu)),file=fi); tid+=1
    print('combinations by (lines, degree of the numerator)',sorted(st.items()))
