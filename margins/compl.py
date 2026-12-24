"""Generic-d completion: find scaleless coefficients S(d) restoring the d=4 margins at generic d. Linear algebra mod P."""
import os,sys,time,subprocess
from uv import *
from data import *
def isz(F,l): return any(all(l[i]<=0 for i in S) for S in F['zero'])
def cols(F,V,m2,nu,labs,d,jobs):
    s=' '.join(str(z) for r in V for z in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(d%P,len(labs))
    s+='\n'.join(' '.join(str(nu[i]-l[i]) for i in range(9))+' 1' for l in labs)+'\n'
    s+='\n'.join('%d %d 0 0 '%(c,sd)+' '.join(map(str,w))+' 1'*9 for w,c,sd in jobs)+'\n'
    o=subprocess.run(['./engc','1'],input=s,capture_output=True,text=True,env=dict(os.environ,COLS='1')).stdout.split('\n')
    out=[];cur=[]
    for l in o:
        if l=='END': out.append(cur);cur=[]
        elif l: cur.append({int(a.split(':')[0]):int(a.split(':')[1]) for a in l.split()[1:]})
    return out
def elim(rows,n,src=None):
    piv={}
    for ii,r in enumerate(rows):
        r=dict((k,v) for k,v in r.items() if v)
        while r:
            k=min(r)
            if k==n: print('   inconsistent at',src[ii]); return None,piv
            if k in piv:
                f=r[k]
                for a,b in piv[k].items():
                    z=(r.get(a,0)-f*b)%P
                    if z: r[a]=z
                    else: r.pop(a,None)
            else:
                iv=pow(r[k],P-2,P); piv[k]={a:b*iv%P for a,b in r.items()}; break
    return True,piv
for x in sys.argv[1]:
    t0=time.time(); F=setE(x); V,m2=geom(F); L,W=normrays(F); pr=prep(F,4); nu=pr[2]
    ws=[full(L,w) for _,w in W]; r4=run(pr,ws,4)
    d=int(sys.argv[2]) if len(sys.argv)>2 else 987654321987
    M=merged(F); T={tuple(l):c for l,c in F['T']}; S=[tuple(l) for l,_ in F['S']]
    Tl=[l for l in T if not isz(F,l)]
    # unknowns: S support, optionally all zero-sector neighbours
    unk=[l for l in set(S)|{l for l in T if isz(F,l)}]
    if len(sys.argv)>3 and sys.argv[3]=='S6':
        import json; unk=[tuple(l) for l,_ in json.load(open(f'S_{x}_6.json'))]; unk=sorted(set(unk)|set(S))
        keep=[i for i,(k_,_) in enumerate(W) if k_!='face']; W=[W[i] for i in keep]; ws=[ws[i] for i in keep]; r4=[r4[i] for i in keep]
    elif len(sys.argv)>3 and sys.argv[3]=='all':
        lo=[min(l[i] for l in M) for i in range(9)]; mx=max(sum(nu)-sum(q) for q in M); mn_=min(sum(l) for l in M)
        unk=[l for l in itertools.product(*[range(a,b+1) for a,b in zip(lo,nu)]) if sum(l)>=sum(nu)-mx and sum(max(-z,0) for z in l)<=2 and sum(l)<=9 and isz(F,l)]
        keep=[i for i,(k_,_) in enumerate(W) if k_!='face']; W=[W[i] for i in keep]; ws=[ws[i] for i in keep]; r4=[r4[i] for i in keep]
    elif len(sys.argv)>3:
        lo=[min(l[i] for l in M) for i in range(9)]; big=set(unk)
        for l in list(unk):
            for i in range(9):
                for s in (-1,1):
                    m=l[:i]+(l[i]+s,)+l[i+1:]
                    if lo[i]<=m[i]<=nu[i] and isz(F,m) and sum(nu)-sum(m)<=max(sum(nu)-sum(q) for q in M): big.add(m)
        unk=sorted(big)
    labs=Tl+unk; n=len(unk)
    r0=run(prep(F,d,useS=False),ws,d)
    jobs=[]
    for w,a in zip(ws,r4):
        if min(a[2],a[3])<=1: 
            for sd in (1,2,3): jobs.append((w,min(a[3],1),sd))   # orders < min(margin4,1) must vanish
    C=cols(F,V,m2,nu,labs,d,jobs); rows=[];src=[]
    cf=[ev(T[l],d)*(F['sign']**(sum(l)%2))%P for l in Tl]
    for ic,c in enumerate(C):
        os_={o for q in c for o in q}
        for o in os_:
            r={i:c[len(Tl)+i].get(o,0) for i in range(n)}; r[n]=-sum(a*q.get(o,0) for a,q in zip(cf,c))%P
            rows.append(r); src.append((jobs[ic],o))
    ok,piv=elim(rows,n,src)
    print(F['name'],'d',d,'unknowns',n,'equations',len(rows),'rank',len(piv),'solvable',bool(ok),round(time.time()-t0,1),'s',flush=True)
