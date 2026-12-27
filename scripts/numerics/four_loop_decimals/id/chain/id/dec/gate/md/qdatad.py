"""Data of the words with a mass insertion used by the table generator (md/q_WORD.json)."""
import sys,json,itertools; sys.dont_write_bytecode=True
from collections import defaultdict
sys.path.insert(0,'@W@/id/link'); sys.path.insert(0,'@W@/id/ibp3'); sys.path.insert(0,'md'); from trd import tracepoly
LK='@W@/id/link/'
from g1data import Data,padd,pmul,lin,var,det,adj,trace,matchings,one
NL=5
_t=open(LK+'kernel/massTable.lean.txt').read(); MD=eval(_t[_t.index('[\n',_t.index('def massData')):_t.index('/-- The number of a vertex')].replace('\n',' '))
_e=open('@W@/repo/QED/FourLoop/SetOneD/ElectronTable.lean').read(); _i=_e.index('def matchings'); MT=eval(_e[_e.index(':= [',_i)+3:_e.index('\n\n',_i)].replace('\n',' '))
below=lambda m:[P for P in MT if all(p<m and q<m for p,q in P)]
def forests(w):
    n=len(w); B=[]
    for i in range(n):
        for l in range(2,n):
            A=[(i+k)%n for k in range(l)]; lab=[w[a] for a in A]
            if lab[0]!=1 or lab[-1]!=1 or lab.count(1)!=2: continue
            q=lab.count(0); m=lab.count(3)
            if q+m>1: continue
            B.append(('S' if q+m==0 else 'V',{1},{A[k] for k in range(l-1)},{1:{A[k] for k in range(l-1)}},(A[0]-1)%n))
    return [('1',[])]+[('%s%s'%(b[0],''.join(map(str,sorted(b[2])))),[b]) for b in B]
def build(w,FS):
    S=Data(); T=[(tracepoly(w,P),P) for P in below(len(w))]; pos={c:[i for i in range(NL) if w[i]==c] for c in (0,1)}; ONE=S.p({one:1}); sv=S.a({var(8):1},ONE); q=set(range(*pos[0])); fail=[]
    for name,F in FS:
        arcs={c:set(range(*pos[c])) for c in (1,)}; sg={1:1}
        for kind,ph,ln,ar,_ in F:
            for c,x in ar.items():
                if x!=arcs[c]: assert x==set(range(NL))-arcs[c]; arcs[c]=x; sg[c]=-1
        row={i:{0:1,1:sg[1]*(i in arcs[1]),3:int(i in q)} for i in range(NL)}
        owner={i:-1 for i in range(NL)}; lo={0:-1,1:-1}; parent={}; out={}
        for b in reversed(range(len(F))):
            for i in F[b][2]: owner[i]=b
            for c in F[b][1]: lo[c]=b
        for b,(kind,ph,ln,ar,jj) in enumerate(F):
            parent[b]=next((c for c in range(b+1,len(F)) if ln<F[c][2]),-1)
            if kind=='S':
                nb=[jj,(max(ln)+1)%NL if (max(ln)+1)%NL not in ln else None]; f=lambda i:(i+1)%NL; e=next(i for i in ln if f(i) not in ln); nb[1]=f(e)
                assert row[nb[0]]==row[nb[1]] or True; out[b]=next(j for j in nb if owner[j]==parent[b])
        G={}; bad=False
        for b in [-1]+list(range(len(F))):
            cs=[c for c in (0,1) if lo[c]==b]; L=[i for i in range(NL) if owner[i]==b]; m=len(cs)
            M=[[{} for _ in cs] for _ in cs]; h=[{} for _ in cs]
            src=(lambda i:row[i][3]) if b==-1 else (lambda i:1)
            for i in L:
                if b==-1: assert all(row[i][c]==0 for c in (0,1) if c not in cs),(name,i,row[i])
                for x,c in enumerate(cs):
                    if row[i][c]*src(i): h[x]=padd(h[x],{var(2+i):row[i][c]*src(i)})
                    for y,e in enumerate(cs):
                        if row[i][c]*row[i][e]: M[x][y]=padd(M[x][y],{var(2+i):row[i][c]*row[i][e]})
            for x,c in enumerate(cs):
                if c: M[x][x]=padd(M[x][x],{var(c-1):1})
            U=det(M); u=S.p(U); Ad=adj(M); G[b]=(cs,u,U,Ad,h,L,src)
        def mean(b,i):
            cs,u,U,Ad,h,L,src=G[b]; N={k:c*src(i) for k,c in U.items()} if src(i) else {}
            for x,c in enumerate(cs):
                if row[i][c]:
                    for y in range(len(cs)): N=padd(N,pmul(Ad[x][y],h[y]),-row[i][c])
            return S.a(N,u) if N else None
        def cov(b,i,j):
            cs,u,U,Ad,h,L,src=G[b]; N={}
            for x,c in enumerate(cs):
                for y,e in enumerate(cs):
                    if row[i][c]*row[j][e]: N=padd(N,Ad[x][y],row[i][c]*row[j][e])
            return S.a(N,u) if N else None
        def merge(z,xs):
            N,p=S.A[z]
            for x in xs: N=pmul(N,S.A[x][0]); p=S.p(pmul(S.P[p],S.P[S.A[x][1]]))
            return S.a(N,p)
        cs,u0,U0,Ad,h,L,src=G[-1]; J=lin({2+i:row[i][3] for i in L}); N=pmul(J,U0)
        for x in range(len(cs)):
            for y in range(len(cs)): N=padd(N,pmul(pmul(h[x],Ad[x][y]),h[y]),-1)
        R=S.p(pmul({tuple(2*x for x in var(8)):1},N)); RA=S.a(N,u0)
        Z=[defaultdict(lambda:[0]*9) for _ in range(4)]
        Ss=[b for b,f in enumerate(F) if f[0]=='S']
        for cf,P in T:
            nl=[i for p in P for i in p]; m=len(P)
            def run(b,vec,masses,done):
                """vec: line -> (atoms, representative, owner or None); masses: list of owners of unprocessed masses"""
                if b==len(F): yield vec; return
                kind=F[b][0]; mine=[i for i in vec if vec[i][2] is None and vec[i][3]==b]; mb=masses.count(b); rest=[x for x in masses if x!=b]
                if kind=='V':
                    if mb: return
                    v=dict(vec)
                    for i in mine: v[i]=(vec[i][0],vec[i][1],b,None)
                    yield from run(b+1,v,rest,done); return
                if mb>1: return
                if mb==1:
                    v=dict(vec)
                    for i in mine: v[i]=(vec[i][0],vec[i][1],b,None)
                    yield from run(b+1,v,rest+([parent[b]] if parent[b]>=0 else []),done); return
                for i0 in mine:
                    x=mean(b,vec[i0][1])
                    if x is None: continue
                    v=dict(vec)
                    for i in mine: v[i]=(vec[i][0],vec[i][1],b,None)
                    v[i0]=(vec[i0][0]+[x],out[b],None if parent[b]>=0 else -1,parent[b] if parent[b]>=0 else None)
                    yield from run(b+1,v,rest,done)
            vec={i:([],i,-1 if owner[i]==-1 else None,None if owner[i]==-1 else owner[i]) for i in nl}; ms=[owner[i] for i in range(NL) if i not in nl and owner[i]>=0]
            for V in run(0,vec,ms,None):
                for cyc,con,me in matchings(nl,P):
                    at=[]; ok=True
                    for a,b_ in con:
                        if V[a][2]!=V[b_][2]: ok=False; break
                        z=cov(V[a][2],V[a][1],V[b_][1])
                        if z is None: ok=False; break
                        at+=[merge(z,V[a][0]+V[b_][0])]
                    if not ok: continue
                    for p in me:
                        for a in p:
                            if V[a][2]!=-1: ok=False; break
                            z=mean(-1,V[a][1])
                            if z is None: ok=False; break
                            at+=[merge(z,V[a][0])]
                        if not ok: break
                    if not ok: continue
                    key=tuple(sorted((a,at.count(a)) for a in set(at))); D=Z[len(me)][key]
                    for e,c in enumerate(cf): D[e+cyc]+=c*2**(3-len(con))
        inb={i for f in F for i in f[2]}; phb={c for f in F for c in f[1]}
        ML=lin({**{2+i:1 for i in range(NL) if i not in inb},**{c-1:1 for c in phb}}); ex=[[S.p(ML),ONE],[R,u0]]
        num=defaultdict(lambda:[0]*9)
        def put(D,s,more):
            for key,c in D.items():
                d=dict(key)
                for a,k in more: d[a]=d.get(a,0)+k
                k=tuple(sorted(d.items()))
                for e,y in enumerate(c): num[k][e]+=s*y
        for j in range(4):
            if j>=2: put(Z[j],j*(j-1),[(sv,2*(j-2))] if j>2 else [])
            if j>=1: put(Z[j],-2*j,[(RA,1)]+([(sv,2*(j-1))] if j>1 else []))
            put(Z[j],1,[(RA,2)]+([(sv,2*j)] if j else []))
        r=[]
        for key,c in num.items():
            c=list(c)
            while c and not c[-1]: c.pop()
            if c: r.append([c,[list(z) for z in key]])
        S.terms.append(dict(name=name,sign=(-1)**len(F),us=[G[b][1] for b in G],ex=ex,num=r))
    fm=lambda p:[[list(m),c] for m,c in sorted(p.items())]
    S.terms=[t for t in S.terms if t['num']]
    return dict(name=''.join(map(str,w)),lines=['a1','a2']+['e%d'%i for i in range(NL)]+['y'],scale=8,P=[fm(p) for p in S.P],atoms=[[fm(N),b] for N,b in S.A],nu=[1]*9,terms=S.terms)
if __name__=='__main__':
    for q,_ in MD:
        if q.count(1)!=2 or q.count(3)!=1: continue
        w=(0,)+tuple(q); F=forests(w); S=build(w,F); keep=[0,2,3,4,5,6,8]
        def red(p):
            for m,c in p: assert m[1]==0 and m[7]==0
            return [[[m[k] for k in keep],c] for m,c in p]
        S['P']=[red(p) for p in S['P']]; S['atoms']=[[red(N),b] for N,b in S['atoms']]; S['nu']=[1]*7; S['lines']=['t']+['e%d'%i for i in range(5)]+['y']; nm=S['name']; json.dump(S,open(f'md/q_{nm}.json','w')); print(nm,'polys',len(S['P']),'atoms',len(S['atoms']),'terms',[(t['name'],len(t['num'])) for t in S['terms']])
