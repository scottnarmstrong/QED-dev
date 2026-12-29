"""facth.py CONF.json p OUT M M .. : factors in h of the denominators of T and D from the files DIR/p.M.dens (limit.cpp with DENS): factors free of M from what two masses have in common; the others from the rest, whose coefficients are rational in M. Then the exponents of every entry, checked at all masses -> OUT in the form of KNOWN of limit.cpp"""
import sys,json,math,os,collections; from flint import nmod_poly,fmpz_mpoly_ctx,Ordering
C=json.load(open(sys.argv[1])); P=int(sys.argv[2]); OUT=sys.argv[3]; MM=[int(x) for x in sys.argv[4:]]; CT=fmpz_mpoly_ctx.get(('h','M'),Ordering.lex); X=nmod_poly([0,1],P); BB=2**24
E={}
for n,M in enumerate(MM):
    for l in open('%s/%d.%d.dens'%(C['dir'],P,M)):
        a,b,r=l.split(None,2); E.setdefault((int(a),int(b)),[None]*len(MM))[n]=r.strip()
U=collections.defaultdict(list)
for k,v in E.items(): U[tuple(v)].append(k)
print('entries',len(E),'different denominators',len(U),flush=True); assert all(None not in t for t in U),'an entry is zero at one mass'
def rat(x,B=BB):
    r0,r1,s0,s1=P,x%P,0,1
    while r1>B: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return (r1,s1) if s1>0 else (-r1,-s1)
def prep(xs):
    m=nmod_poly([1],P)
    for x in xs: m*=X-x
    W=[]
    for x in xs: q=m//(X-x); W.append(q*pow(int(q(x)),P-2,P))
    return m,W
def rf(ys,mW):
    m,W=mW; g=nmod_poly([0],P)
    for y,q in zip(ys,W): g+=q*int(y)
    r0,r1,s0,s1=m,g,nmod_poly([0],P),nmod_poly([1],P); b=(-1,)
    while r1!=0:
        d=r0.degree()-r1.degree()
        if d>b[0]: b=(d,r1,s1)
        q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return b
def at(q,M):
    c=[0]*16
    for (i,j),v in q.items(): c[i]+=v*pow(M,j,P)
    return nmod_poly([x%P for x in c],P)
def split(q):
    best=None
    for v0 in q.values():
        iv=pow(v0,P-2,P); r={k:rat(v*iv%P) for k,v in q.items()}; big=max(max(abs(x),y) for x,y in r.values())
        if best is None or big<best[0]: best=(big,r)
    if best[0]>2**22: return []
    den=math.lcm(*[y for _,y in best[1].values()]); o=[]
    for f,x in CT.from_dict({k:x*(den//y) for k,(x,y) in best[1].items()}).factor()[1]:
        d={(int(i),int(j)):int(c) for (i,j),c in f.to_dict().items()}; s=1 if d[max(d)]>0 else -1; d={k:v*s for k,v in d.items()}
        if any(i for i,j in d): o.append(d)
    return o
FL=[]; FA=[]; WM=prep(MM)
def strip(ps):
    ps=list(ps); ex={}
    for n,fa in enumerate(FA):
        k=0
        while all(p.degree()>=f.degree() for p,f in zip(ps,fa)):
            if ps[0]%fa[0]!=0: break
            if any(p%f!=0 for p,f in zip(ps,fa)): break
            ps=[p//f for p,f in zip(ps,fa)]; k+=1
        if k: ex[n]=k
    return ps,ex
def new(q):
    if q not in FL: FL.append(q); FA.append([at(q,M) for M in MM]); print('factor',len(FL)-1,q,flush=True)
PO=[([nmod_poly([int(x) for x in s.split()],P) for s in t],t) for t in U]; PO.sort(key=lambda t:t[0][0].degree()); left=PO; rnd=0
while left:
    nxt=[]; add=len(FL)
    for ps,t in left:
        r,_=strip(ps); dg={p.degree() for p in r}; assert len(dg)==1,('degrees differ',U[t][:2],dg)
        if dg=={0}: continue
        g=r[0].gcd(r[1])
        if g.degree()>0:
            for f,_ in g.factor()[1]: # irreducible modulo P; the product is tried when a factor alone has no small numbers
                for q in split({(i,0):int(c) for i,c in enumerate(f.coeffs()) if int(c)}): new(q)
            for q in split({(i,0):int(c) for i,c in enumerate(g.coeffs()) if int(c)}): new(q)
            r,_=strip(ps)
        d=r[0].degree()
        if d>0:
            r=[p*pow(int(p[p.degree()]),P-2,P) for p in r]; CO=[rf([int(p[k]) for p in r],WM) for k in range(d+1)]
            if min(c[0] for c in CO if c[0]>=0)>=3:
                L=nmod_poly([1],P)
                for c in CO:
                    if c[0]>=0: L=L*c[2]//L.gcd(c[2])
                q={}
                for k,c in enumerate(CO):
                    if c[0]>=0: w=c[1]*(L//c[2]); q.update({(k,j):int(w[j]) for j in range(w.degree()+1) if int(w[j])})
                for f in split(q): new(f)
            r,_=strip(r)
        if r[0].degree()>0: nxt.append((ps,t))
    print('round',rnd,'not yet solved',len(nxt),flush=True); rnd+=1
    if len(FL)==add and nxt: print('NOT SOLVED',[(U[t][0],p[0].degree(),strip(p)[0][0].degree()) for p,t in nxt[:8]]); break
    left=nxt
bad=0
with open(OUT+'.t','w') as o:
    o.write('%d\n'%len(FL)+''.join('%d %s\n'%(len(q),' '.join('%d %d %d'%(a,b,c) for (a,b),c in q.items())) for q in FL))
    for ps,t in PO:
        r,ex=strip(ps); bad+=r[0].degree()>0
        for a,b in U[t]: o.write('%d %d %d%s\n'%(a,b,len(ex),''.join(' %d %d'%x for x in ex.items())))
print('factors',len(FL),'not solved',bad)
if bad: sys.exit(1)
os.rename(OUT+'.t',OUT)
