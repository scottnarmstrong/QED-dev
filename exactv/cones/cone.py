"""(F), groups and cover, exactly in integers, on the exported data.  usage: cone.py <x> [export]
Hypotheses 3, 4, 6 of REVIEW-M3; (a),(b),(c) are coneOK/grpOK of SetEThmRChk (transcribed), (d) is recomputed, (e) by facet pairing + one generic point."""
import json,sys,math,collections,random,time
FANS='../../fans/'; AT='../at/'
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def prim(v):
    g=math.gcd(*v); return tuple(x//g for x in v)
def load(x):
    J=json.load(open(AT+('f3g_v2.json' if x=='g' else 'f3%s.json'%x))); R=[tuple(map(int,l.split())) for l in open(FANS+'rays/%s.txt'%x)]; C=[tuple(sorted(map(int,l.split()))) for l in open(FANS+'cones/%s.txt'%x)]; return J,R,C
def tables(J,R):
    """recomputed from the polynomials: orders and minimal masks of P, orders of atom numerators; compared with the exported tables where the ray is the same"""
    T=[]
    for v in R:
        oP=[];ms=[]
        for p in J['P']:
            w=[dot(e,v) for e,_ in p]; o=min(w); oP.append(o); ms.append(sum(1<<i for i,z in enumerate(w) if z==o))
        T.append(dict(oP=oP,ms=ms,oN=[min(dot(e,v) for e,_ in a[0]) for a in J['atoms']]))
    return T
def groups(J,TB,cls,c):
    """connected components of 'same class on a ray of the cone'"""
    n=len(J['terms']); p=list(range(n))
    def f(i):
        while p[i]!=i: i=p[i]
        return i
    for r in c:
        for k in cls[r]:
            for i in k[1:]: p[f(i)]=f(k[0])
    g=collections.defaultdict(list)
    for i in range(n): g[f(i)].append(i)
    return sorted(g.values())
def checkF(J,R,C):
    bad=collections.defaultdict(list); TB=tables(J,R); X=J['terms']; nu=J['nu']; A=J['atoms']; E=J['rays']; tabdiff=0
    assert len(E)==len(R)
    for r,v in enumerate(R):
        if tuple(E[r]['v'])!=v or any(TB[r][k]!=E[r][k] for k in ('oP','ms','oN')): tabdiff+=1
    cls=[e['cls'] for e in E]; flat=[[any(t['oP'][a]<t['oP'][b] for a,b in y['ex']) for y in X] for t in TB]
    for r,v in enumerate(R):                                                      # (d)
        t=TB[r]; oA=[o-t['oP'][a[1]] for o,a in zip(t['oN'],A)]
        for i,y in enumerate(X):
            if not flat[r][i]:
                b=dot(nu,v)-2*t['oP'][y['u']]; m=min(b+sum(k*oA[a] for a,k in mo) for _,mo in y['num'])
                if m<0: bad['d'].append((r,y['name'],m))
        if sorted(i for k in cls[r] for i in k)!=[i for i in range(len(X)) if not flat[r][i]]: bad['cls'].append(r)
    G=[]; used=set()
    for ic,c in enumerate(C):
        used|=set(c)
        for q in range(len(J['P'])):                                              # (a)
            m=-1
            for r in c: m&=TB[r]['ms'][q]
            if m==0: bad['a'].append((ic,q))
        for i,y in enumerate(X):                                                  # (b)
            for a,b in y['ex']:
                s=[TB[r]['oP'][a]-TB[r]['oP'][b] for r in c]
                if min(s)<0<max(s): bad['b'].append((ic,y['name'],a,b))
        g=groups(J,TB,cls,c)                                                      # (c)
        for k in g:
            for r in c:
                if len({(flat[r][i],TB[r]['oP'][X[i]['u']]) for i in k})>1: bad['c'].append((ic,r,[X[i]['name'] for i in k])); break
                ks=set(k)
                if not flat[r][k[0]] and sorted(i for z in cls[r] if set(z)<=ks for i in z)!=k: bad['c'].append((ic,r,'classes')); break
        G.append(g)
    if used!=set(range(len(R))): bad['unused rays'].append(sorted(set(range(len(R)))-used))
    return bad,G,tabdiff
def facets(R,c,n):
    """facets of cone(R[c]) by double description: list of (primitive inner normal, frozenset of rays on it)"""
    from fractions import Fraction as Fr
    B=[]; M=[]                                             # n independent rays
    for r in c:
        w=[Fr(z) for z in R[r]]
        for (p,q) in M:
            if w[p]: f=w[p]; w=[a-f*b for a,b in zip(w,q)]
        p=next((i for i,z in enumerate(w) if z),None)
        if p is not None: w=[z/w[p] for z in w]; M.append((p,w)); B.append(r)
        if len(B)==n: break
    if len(B)<n: return None
    I=[[Fr(z) for z in R[r]]+[Fr(int(i==j)) for j in range(n)] for i,r in enumerate(B)]
    for k in range(n):
        p=next(r for r in range(k,n) if I[r][k]); I[k],I[p]=I[p],I[k]; f=I[k][k]; I[k]=[z/f for z in I[k]]
        for r in range(n):
            if r!=k and I[r][k]: f=I[r][k]; I[r]=[a-f*b for a,b in zip(I[r],I[k])]
    F=[]
    for j in range(n):
        h=[I[i][n+j] for i in range(n)]; L=math.lcm(*[z.denominator for z in h]); h=prim([int(z*L) for z in h]); assert dot(h,R[B[j]])>0
        F.append((h,frozenset(b for b in B if b!=B[j])))
    for r in c:
        if r in B: continue
        s=[dot(h,R[r]) for h,_ in F]; new=[(h,S|{r}) if z==0 else (h,S) for (h,S),z in zip(F,s) if z>=0]
        for i,(h,S) in enumerate(F):
            if s[i]<=0: continue
            for j,(k,T) in enumerate(F):
                if s[j]>=0: continue
                Q=S&T
                if len(Q)<n-2 or any(l!=i and l!=j and Q<=W for l,(_,W) in enumerate(F)): continue
                new.append((prim([s[i]*b-s[j]*a for a,b in zip(h,k)]),Q|{r}))
        F=new
    return F
def verify_facets(R,c,F,n):
    """each h >=0 on all rays, zero exactly on its set; the sum of the h is >0 on every ray (pointed)"""
    for h,S in F:
        for r in c:
            z=dot(h,R[r])
            if z<0 or (z==0)!=(r in S): return False
    s=[sum(z) for z in zip(*[h for h,_ in F])]; return all(dot(s,R[r])>0 for r in c)
def cover(R,n,cones,fac):
    """each facet (as its set of rays) in exactly two cones with opposite normals; a generic point in exactly one cone. Returns problems, number of facets"""
    M=collections.defaultdict(list); prob=[]
    for i,F in enumerate(fac):
        for h,S in F: M[S].append((i,h))
    for S,l in M.items():
        if len(l)!=2 or l[0][1]!=tuple(-z for z in l[1][1]): prob.append((sorted(S),[i for i,_ in l]))
    rnd=random.Random(5)
    for _ in range(3):
        while True:
            c=rnd.choice(cones); x=[sum(z) for z in zip(*[[rnd.randrange(1,10**6)*q for q in R[r]] for r in c])]
            k=rnd.randrange(2)
            if k: x=[rnd.randrange(-10**6,10**6) for _ in range(n)]
            v=[[dot(h,x) for h,_ in F] for F in fac]
            if all(z for F in v for z in F): break
        m=sum(all(z>0 for z in F) for F in v)
        if m!=1: prob.append(('point covered',m))
    return prob,len(M)
def pull(F,S,n):
    """pulling triangulation of the face with rays S; F = incidence sets of the facets of the cone; the smallest ray number is the apex"""
    S=frozenset(S)
    if len(S)==n: return [S]
    v=min(S); I={S&W for W in F}-{S}; I=[a for a in I if not any(a<b for b in I)]
    return [T|{v} for a in I if v not in a for T in pull(F,a,n-1)]
def simplicial(R,n,cones,fac):
    """simplices, their facets, and the check that they form a cover on their own"""
    sx=[]; par=[]
    for i,(c,F) in enumerate(zip(cones,fac)):
        for T in pull([S for _,S in F],c,n): sx.append(tuple(sorted(T))); par.append(i)
    return sx,par
def det(M):
    M=[list(r) for r in M]; n=len(M); s=1; q=1                                   # Bareiss
    for k in range(n-1):
        if M[k][k]==0:
            p=next((i for i in range(k+1,n) if M[i][k]),None)
            if p is None: return 0
            M[k],M[p]=M[p],M[k]; s=-s
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//q
        q=M[k][k]
    return s*M[-1][-1]
if __name__=='__main__':
    x=sys.argv[1]; t0=time.time(); J,R,C=load(x); n=len(J['nu']); bad,G,td=checkF(J,R,C)
    print('f3'+x,'rays',len(R),'cones',len(C),'| exported ray tables differing from recomputed:',td,'| (a)-(d) violations:',{k:len(v) for k,v in bad.items()},[v[:2] for v in bad.values()],round(time.time()-t0),'s',flush=True)
    fac=[facets(R,c,n) for c in C]; ok=all(F and verify_facets(R,c,F,n) for c,F in zip(C,fac)); ext=all(len({S for _,S in F if r in S})>=n-1 for c,F in zip(C,fac) for r in c); pr,nf=cover(R,n,C,fac)
    print('  facets verified and cones pointed',ok,'every listed ray on >= n-1 facets',ext,'| facets',nf,'cover problems',len(pr),pr[:2],round(time.time()-t0),'s',flush=True)
    sx,par=simplicial(R,n,C,fac); D=[abs(det([R[r] for r in s])) for s in sx]; fs=[facets(R,s,n) for s in sx]; oks=all(F and verify_facets(R,s,F,n) for s,F in zip(sx,fs)); ps,ns=cover(R,n,sx,fs)
    print('  simplicial cones among the cones',sum(len(c)==n for c in C),'| simplices',len(sx),'zero det',sum(d==0 for d in D),'dets',dict(sorted(collections.Counter(D).items())),'verified',oks,'facets',ns,'cover problems',len(ps),'max per cone',max(collections.Counter(par).values()),round(time.time()-t0),'s')
    print('  group lists: different',len({json.dumps(g) for g in G}),'sizes of groups',dict(sorted(collections.Counter(len(k) for g in G for k in g).items())))
    if len(sys.argv)>2:
        S=[[] for _ in C]
        for s,p in zip(sx,par): S[p].append(list(s))
        gl=[]; gi={}
        for g in G:
            k=json.dumps(g)
            if k not in gi: gi[k]=len(gl); gl.append(g)
        json.dump(dict(family='f3'+x,data=('f3g_v2.json' if x=='g' else 'f3%s.json'%x),n=n,note='cones[i] = {rs: ray numbers (0-based, as rays in the data file), gr: index into grs, sx: simplices of the pulling triangulation, as ray numbers}; grs = lists of groups of term numbers (field gr of SetEThmRDefs.Cone)',grs=gl,cones=[dict(rs=list(c),gr=gi[json.dumps(g)],sx=s) for c,g,s in zip(C,G,S)]),open('cones_%s.json'%x,'w'),separators=(',',':'))
