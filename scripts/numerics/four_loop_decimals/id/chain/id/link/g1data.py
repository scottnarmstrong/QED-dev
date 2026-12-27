"""Gaussian representation of the density of a word: determinant, adjugate, traces."""
import sys,json,itertools; sys.dont_write_bytecode=True; sys.path.insert(0,'../ibp3')
from collections import defaultdict
from trace import tr
n=9; one=(0,)*n
def var(i): return tuple(int(j==i) for j in range(n))
def padd(a,b,s=1):
    r=dict(a)
    for k,c in b.items():
        r[k]=r.get(k,0)+s*c
        if not r[k]: del r[k]
    return r
def pmul(a,b):
    r=defaultdict(int)
    for k,c in a.items():
        for l,e in b.items(): r[tuple(x+y for x,y in zip(k,l))]+=c*e
    return {k:c for k,c in r.items() if c}
def lin(d): return {var(i):c for i,c in d.items() if c}
def det(M):
    if len(M)==0: return {one:1}
    r={}
    for j in range(len(M)):
        if M[0][j]: r=padd(r,pmul(M[0][j],det([row[:j]+row[j+1:] for row in M[1:]])),(-1)**j)
    return r
def adj(M):
    m=len(M); return [[{k:c*(-1)**(i+j) for k,c in det([[M[a][b] for b in range(m) if b!=i] for a in range(m) if a!=j]).items()} for j in range(m)] for i in range(m)]
def trace(w):
    T=[]
    for c,P in tr(w):
        c={(0,):c} if isinstance(c,int) else {tuple(k):int(v) for k,v in c.to_dict().items()}
        cf=[0]*(max(k[0] for k in c)+1)
        for k,v in c.items(): cf[k[0]]+=v
        T.append((cf,[(a-10,b-10) for a,b in P]))
    D=defaultdict(lambda:[0]*4)
    for cf,P in T:
        k=tuple(sorted(tuple(sorted(p)) for p in P))
        for i,x in enumerate(cf): D[k][i]+=x
    return [(c,k) for k,c in D.items() if any(c)]
def matchings(x,dots):
    """all ways to contract some of the vectors in pairs (covariances), the rest are means; returns (number of cycles, contracted pairs, mean pairs)"""
    out=[]
    def rec(rest,con):
        if not rest: out.append(list(con)); return
        a=rest[0]; rec(rest[1:],con)
        for i in range(1,len(rest)): rec(rest[1:i]+rest[i+1:],con+[(a,rest[i])])
    rec(x,[]); res=[]
    for con in out:
        nb=defaultdict(list)
        for a,b in con: nb[a].append(b); nb[b].append(a)
        dt={}
        for a,b in dots: dt[a]=b; dt[b]=a
        seen=set(); mean=[]; cyc=0; fr=[v for v in x if v not in nb]
        for v in fr:
            if v in seen: continue
            u=v; seen.add(u)
            while True:
                u=dt[u]; seen.add(u)
                if u not in nb: mean.append((v,u)); break
                u=nb[u][0]; seen.add(u)
        for v in x:
            if v in seen: continue
            cyc+=1; u=v
            while u not in seen: seen.add(u); u=dt[u]; seen.add(u); u=nb[u][0]
        res.append((cyc,con,mean))
    return res
class Data:
    def __init__(s): s.P=[];s.pi={};s.A=[];s.ai={};s.terms=[]
    def p(s,q):
        k=tuple(sorted(q.items()))
        if k not in s.pi: s.pi[k]=len(s.P); s.P.append(q); assert min(q.values())>0
        return s.pi[k]
    def a(s,N,b):
        k=(tuple(sorted(N.items())),b)
        if k not in s.ai: s.ai[k]=len(s.A); s.A.append((N,b))
        return s.ai[k]
def build(w,blocksets,k,overall=True):
    """blocksets: list of forests; forest = list of blocks (kind, photons, lines, arcs) from inner to outer; arcs: photon -> set of lines that carry it"""
    S=Data(); T=trace(w); pos={c:[i for i in range(6) if w[i]==c] for c in (0,1,2)}
    ONE=S.p({one:1}); sv=S.a({var(8):1},ONE)
    qline=set(range(pos[0][0],pos[0][1]))
    for name,F in blocksets:
        arcs={c:set(range(pos[c][0],pos[c][1])) for c in (1,2)}; sg={1:1,2:1}
        for kind,ph,ln,ar in F:
            for c,x in ar.items():
                if x!=arcs[c]: assert x==set(range(6))-arcs[c],(name,x,arcs); arcs[c]=x; sg[c]=-1
        row={i:[1,sg[1]*(i in arcs[1]),sg[2]*(i in arcs[2]),int(i in qline)] for i in range(6)}; own={}; se=[]; full=[]
        inner=set()
        for b,(kind,ph,ln,ar) in enumerate(F):
            for i in ln:
                if i in own: continue
                own[i]=b; row[i]=[0]+[row[i][c]*(c in ph) for c in (1,2)]+[0]
            if kind=='V': full.append(set(ln))
        loop={0:-1,1:-1,2:-1}
        for b,(kind,ph,ln,ar) in enumerate(F):
            for c in ph:
                if loop[c]==-1: loop[c]=b
        nrow={i:(None,row[i]) for i in range(6)}
        for b,(kind,ph,ln,ar) in enumerate(F):
            if kind=='S':
                i,=ln; c,=ph; UB=S.p(lin({c-1:1,2+i:1})); se.append((i,S.a(lin({c-1:1}),UB),(i-1)%6))
        for i,x,j in se: nrow[i]=(x,row[j])
        groups=defaultdict(list)
        for c in (0,1,2): groups[loop[c]].append(c)
        us=[];C={};Bq={};R=None
        for g,cs in sorted(groups.items()):
            M=[[{} for _ in cs] for _ in cs]; h=[{} for _ in cs]; J={}
            for i in range(6):
                for x,c in enumerate(cs):
                    for y,e in enumerate(cs):
                        if row[i][c]*row[i][e]: M[x][y]=padd(M[x][y],{var(2+i):row[i][c]*row[i][e]})
                    if row[i][c]*row[i][3]: h[x]=padd(h[x],{var(2+i):row[i][c]*row[i][3]})
                if row[i][3] and g==-1: J=padd(J,{var(2+i):1})
            for x,c in enumerate(cs):
                if c: M[x][x]=padd(M[x][x],{var(c-1):1})
            U=det(M); u=S.p(U); us.append(u); Ad=adj(M); groups[g]=(cs,u,U,Ad,h)
            if g==-1 and J:
                N=pmul(J,U)
                for x in range(len(cs)):
                    for y in range(len(cs)): N=padd(N,pmul(pmul(h[x],Ad[x][y]),h[y]),-1)
                R=S.p(pmul({tuple(2*x for x in var(8)):1},N)); RA=S.a(N,u); Ru=u
        def cov(i,j):
            fi,ri=nrow[i]; fj,rj=nrow[j]; N={};uu=None
            for g,(cs,u,U,Ad,h) in groups.items():
                for x,c in enumerate(cs):
                    for y,e in enumerate(cs):
                        if ri[c]*rj[e]: N=padd(N,Ad[x][y],ri[c]*rj[e]); assert uu in (None,u); uu=u
            if not N: return None
            r=[S.a(N,uu)]
            for f in (fi,fj):
                if f is not None: r.append(f)
            return r
        def mean(i):
            fi,ri=nrow[i]; cs,u,U,Ad,h=groups[-1]; N={kk:c*ri[3] for kk,c in U.items()} if ri[3] else {}
            if any(ri[c] for c in range(3) if c not in cs): return None
            for x,c in enumerate(cs):
                if ri[c]:
                    for y in range(len(cs)): N=padd(N,pmul(Ad[x][y],h[y]),-ri[c])
            if not N: return None
            return [S.a(N,u)]+([fi] if fi is not None else [])
        cv={(i,j):cov(i,j) for i in range(6) for j in range(6)}; mv={i:mean(i) for i in range(6)}
        Z=[defaultdict(lambda:[0]*7) for _ in range(4)]
        for cf,P in T:
            lines={i for p in P for i in p}
            if any(not f<=lines for f in full): continue
            m=len(P); x=[i for p in P for i in p]
            for cyc,con,me in matchings(x,P):
                at=[]; ok=True
                for a,b in con:
                    q=cv[a,b]
                    if q is None: ok=False; break
                    at+=q
                if not ok: continue
                for a,b in me:
                    if mv[a] is None or mv[b] is None: ok=False; break
                    at+=mv[a]+mv[b]
                if not ok: continue
                key=tuple(sorted((a,at.count(a)) for a in set(at))); D=Z[len(me)][key]
                for e,c in enumerate(cf): D[e+cyc]+=c*2**(3-len(con))
        inb={i for _,ph,ln,_ in F for i in ln}; phb={c for _,ph,_,_ in F for c in ph}
        ML=lin({**{2+i:1 for i in range(6) if i not in inb},**{c-1:1 for c in phb}}); ex=[[S.p(ML),ONE]]
        def mk(Zs,extra):
            num=defaultdict(lambda:[0]*7)
            for D,sg_,more in Zs:
                for key,c in D.items():
                    q=dict(key)
                    for a,kk in more: q[a]=q.get(a,0)+kk
                    kq=tuple(sorted(q.items()))
                    for e,y in enumerate(c): num[kq][e]+=sg_*y
            r=[]
            for key,c in num.items():
                if any(c):
                    while c and not c[-1]: c=c[:-1]
                    r.append([c,[list(z) for z in key]])
            return r
        sgn=(-1)**len(F); L_=[]
        for j in range(4):
            if j>=2: L_.append((Z[j],j*(j-1),[(sv,2*(j-2))] if j>2 else []))
            if j>=1: L_.append((Z[j],-2*j,[(RA,1)]+([(sv,2*(j-1))] if j>1 else [])))
            L_.append((Z[j],1,[(RA,2)]+([(sv,2*j)] if j else [])))
        S.terms.append(dict(name=name,sign=sgn,us=us,ex=ex+[[R,Ru]],num=mk(L_,None)))
    fm=lambda p:[[list(m),c] for m,c in sorted(p.items())]
    S.terms=[t for t in S.terms if t['num']]
    return dict(name=''.join(map(str,w)),lines=['a1','a2']+['e%d'%i for i in range(6)]+['s'],scale=8,P=[fm(p) for p in S.P],atoms=[[fm(N),b] for N,b in S.A],nu=[1]*9,terms=S.terms)
V=lambda ph,ln,ar:('V',ph,ln,ar)
A=V({2},{2,3},{2:{2,3}}); B=V({1},{5,0},{1:{5,0}}); P=V({1,2},{1,2,3,4},{1:{1,2,3,4},2:{2,3}}); Q=V({1,2},{4,5,0,1},{1:{5,0},2:{4,5,0,1}})
F12=[('1',[]),('A',[A]),('B',[B]),('P',[P]),('Q',[Q]),('AB',[A,B]),('PA',[A,P]),('QB',[B,Q])]
V1=V({1},{1,2},{1:{1,2}}); SE=('S',{2},{4},{2:{4}}); P2=V({1,2},{3,4,5,0},{1:{3,4,5,0},2:{4}})
F01=[('1',[]),('V',[V1]),('S',[SE]),('P',[P2]),('VS',[V1,SE]),('PS',[SE,P2])]
FOR={'012021':((0,1,2,0,2,1),F12),'010122':((0,1,0,1,2,2),F01)}
if __name__=='__main__':
    w,F=FOR[sys.argv[1]]; k=int(sys.argv[2])
    if len(sys.argv)>4: F=[x for x in F if x[0] not in sys.argv[4].split(',')]
    S=build(w,F,k); json.dump(S,open(sys.argv[3],'w'))
    print(S['name'],'polys',len(S['P']),'atoms',len(S['atoms']),'terms',[(t['name'],len(t['num'])) for t in S['terms']])
