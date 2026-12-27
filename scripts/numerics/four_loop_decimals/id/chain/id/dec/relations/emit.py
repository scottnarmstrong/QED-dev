"""Writes Num/Rel/Sectors.lean ("sectors") and Num/Rel/Exist*.lean ("exist NAME sectors")."""
import sys,json,math,itertools
from fractions import Fraction as Fr
ROOT='@W@/id/dec/'; OUT='@W@/repo/QED/FourLoop/SetOneD/Num/Rel/'
ALL=json.load(open(ROOT+'pilot/all.json')); SEC={s['k']:s for s in ALL['sectors']}; R4=range(4); NV=9
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s
/-!
%s
-/

@[expose] public section

%s
namespace QED.FourLoop.QuenchedLoop.Num.Rel

'''
def li(l): return '['+', '.join(map(str,l))+']'
def wrap(s,n=98,ind='  '):
    out=[];cur=''
    for w in s.split(' '):
        if cur and len(cur)+len(w)+1>n: out.append(cur);cur=ind+w
        else: cur=(cur+' '+w) if cur else w
    return '\n'.join(out+[cur]).replace('~',' ')
def nl(k): return len(SEC[k]['lines'])
def var(k,h):
    """(a,b,u,v): constant a+b t, form (u v^T + v u^T)/2"""
    S=SEC[k]; n=nl(k)
    if h<n: m,v=S['lines'][h]; return m,0,v,v
    i,j=S['aux'][h-n]; assert i!=j
    return 0,0,[2*(a==i) for a in R4],[1*(a==j) for a in R4]
def mat(V): _,_,u,v=V; return [[u[a]*v[b]+v[a]*u[b] for b in R4] for a in R4]
def det(A):
    if not A: return 1
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)) if A[0][j])
def lin(cs,e=0,m0=0,m1=0): return ([(b,c) for b,c in cs if c],e,m0,m1)
def linS(l): return f'⟨{li(f"({b}, {c})" for b,c in l[0])}, {l[1]}, {l[2]}, {l[3]}⟩'
def deg(k,h): return 1 if h>=nl(k) else 0
def conv(k,h,k2,den,l):
    """a data form of the variable h (sector k) in the variables of k2, in the doubled basis"""
    cs=[];e=m0=Fr(0)
    for idx,c in l:
        for a,b,x in c:
            assert a==0; y=Fr(x,den)*2**deg(k,h)
            if idx<NV: assert b==0; cs.append((idx,y/2**deg(k2,idx)))
            elif b==1: e+=y
            else: assert b==0; m0+=y
    for x in [c for _,c in cs]+[e,m0]: assert x.denominator==1,(k,h,k2,den,l)
    return lin([(b,int(c)) for b,c in cs],int(e),int(m0))
def checkform(target,a0,l,mats,ms):
    for i in R4:
        for j in R4: assert target[i][j]==sum(c*mats[b][i][j] for b,c in l[0])+(2*l[1] if i==j==3 else 0)
    assert a0==sum(c*ms[b] for b,c in l[0])+l[2]
ORDER=[(i,j) for i in range(3) for j in range(4)]
def move(k,t):
    i,j=ORDER[t]; sh=next(z for a,b,z in SEC[k]['moves'] if (a,b)==(i,j)); T={h:l for h,l in sh}
    V=[var(k,h) for h in range(NV)]; Ms=[mat(v) for v in V]; ls=[]
    for h in range(NV):
        l=conv(k,h,k,2,T.get(h,[])); X=[[(Ms[h][a][i] if b==j else 0)+(Ms[h][i][b] if a==j else 0) for b in R4] for a in R4]
        checkform(X,0,l,Ms,[v[0] for v in V]); ls.append(l)
    return i,j,ls
from importlib import util
def solve(vs,ws,ex):
    for sg in itertools.product((1,-1),repeat=len(vs)):
        A=[[Fr(x) for x in v[:3]]+[Fr(s*w[c]-(ex*v[3] if c==3 else 0)) for c in R4] for s,v,w in zip(sg,vs,ws)]
        r=0
        for c in range(3):
            p=next((t for t in range(r,len(A)) if A[t][c]),None)
            if p is None: break
            A[r],A[p]=A[p],A[r]; z=A[r][c]; A[r]=[x/z for x in A[r]]
            for t in range(len(A)):
                if t!=r and A[t][c]: y=A[t][c]; A[t]=[a-y*b for a,b in zip(A[t],A[r])]
            r+=1
        if r<3 or any(any(x for x in A[t][3:]) for t in range(r,len(A))): continue
        yield [A[t][3:] for t in range(3)]+[[Fr(0)]*3+[Fr(ex)]]
RT={(k,tuple(I),t):(n,v) for n,(k,I,t,v) in enumerate(ALL['routes'])}
ZW={z['route']:z for z in json.load(open(ROOT+'pilot/zero_w.json'))}
def route(k,I,t):
    n,v=RT[k,I,t]; k2,mp=v; n2=nl(k2); V2=[var(k2,b) for b in range(NV)]
    es=[]; src=[None]*n2
    for h in range(NV):
        den,l=mp[h]
        if h in I:
            assert den==1 and len(l)==1 and l[0][1]==[[0,0,1]]; b=l[0][0]; assert b<n2 and src[b] is None; src[b]=h; es.append(('k',b))
        else: es.append(('l',conv(k,h,k2,den,l)))
    assert None not in src
    for ex in (1,-1):
        for M in solve([SEC[k2]['lines'][b][1] for b in range(n2)],[SEC[k]['lines'][src[b]][1] for b in range(n2)],ex):
            if any(x.denominator!=1 for r in M for x in r): continue
            M=[[int(x) for x in r] for r in M]; pl=lambda u:[sum(u[a]*M[a][j] for a in R4) for j in R4]
            pul=[(pl(v[2]),pl(v[3])) for v in V2]; Ms=[mat((0,0,u,w)) for u,w in pul]
            try:
                for h in range(NV):
                    w=var(k,h); l=lin([(es[h][1],1)]) if es[h][0]=='k' else es[h][1]
                    checkform(mat(w),w[0],l,Ms,[v[0] for v in V2])
            except AssertionError: continue
            L=[r[:3] for r in M[:3]]; D=det(L); assert D in (1,-1)
            inv=[[(-1)**(a+b)*D*det([[L[x][y] for y in range(3) if y!=a] for x in range(3) if x!=b]) for b in range(3)] for a in range(3)]
            assert all(sum(L[a][x]*inv[x][b] for x in range(3))==(a==b) for a in range(3) for b in range(3))
            return k,k2,es,src,M,inv,pul
    raise Exception(('no matrix',k,I,t))
def routeS(r):
    k,k2,es,src,M,inv,pul=r
    e=li(f'.kept {x[1]}' if x[0]=='k' else f'.lin {linS(x[1])}' for x in es)
    return f'⟨{k}, {k2}, {e}, {li(src)}, {li(map(li,M))}, {li(map(li,inv))}, {li(f"({li(u)}, {li(v)})" for u,v in pul)}⟩'
def span(us):
    """D and C with C us = D 1 on the loop momenta"""
    for c in itertools.combinations(range(len(us)),3):
        A=[us[i][:3] for i in c]; D=det(A)
        if D: break
    else: raise Exception('no span')
    adj=[[(-1)**(a+b)*det([[A[x][y] for y in range(3) if y!=a] for x in range(3) if x!=b]) for b in range(3)] for a in range(3)]
    return D,[[adj[a][c.index(i)] if i in c else 0 for i in range(len(us))] for a in range(3)]
def zer(k,I,t):
    z=ZW[RT[k,I,t][0]]; assert z['sector']==k and tuple(z['lines'])==I; i=z['i']; J=[j for j in z['g'] if j!=i]; w=z['w'][:3]
    ln=SEC[k]['lines']; rest=[h for h in range(NV) if h!=i and h not in J]
    if i in I: assert ln[i][0]==0
    elif ln[i][0]: rest=sorted(rest+[i])
    assert all(sum(a*b for a,b in zip(ln[j][1],w))==0 for j in J); assert not set(rest)&set(I)
    D,C=span([ln[j][1] for j in [i]+J]); return k,i,J,rest,w,D,C
def zerS(z): k,i,J,rest,w,D,C=z; return f'⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D}, {li(map(li,C))}⟩'
def key(k,e): return sum((x+6)<<(4*j) for j,x in enumerate(e))+(k<<36)
def lost(k,e): return any(e[i]<=0 for i in range(nl(k)))
def chk(e): assert all(-6<=x<=8 for x in e),e
_mv={};_rt={}
def mv(k,t):
    if (k,t) not in _mv: _mv[k,t]=move(k,t)
    return _mv[k,t]
def rt(k,I,t):
    if (k,I,t) not in _rt: _rt[k,I,t]=route(k,I,t)
    return _rt[k,I,t]
def poly_lin(l,k,e):
    """terms of a form applied to a label: (label, coefficient as {(a,b):c}); s = t here"""
    o=[]
    for b,c in l[0]: f=list(e); f[b]-=1; o.append((tuple(f),{(0,0):c}))
    if l[1] or l[2]: o.append((tuple(e),{(0,0):l[2],(0,1):l[1]}))
    return o
def pm(p,q):
    o={}
    for (a,b),c in p.items():
        for (x,y),z in q.items(): o[a+x,b+y]=o.get((a+x,b+y),0)+c*z
    return {k:v for k,v in o.items() if v}
class Tree:
    """the state of the check: polynomials and the bounds which the kernel keeps"""
    def __init__(s): s.v={}; s.n={}; s.all=set(); s.maxn=0; s.ops=0
    def add(s,l,p,n):
        chk(l[1]); s.ops+=1; s.all.add(l); d=s.v.setdefault(l,{})
        for m,c in p.items():
            d[m]=d.get(m,0)+c
            if not d[m]: del d[m]
        s.n[l]=s.n.get(l,0)+n; s.maxn=max(s.maxn,s.n[l])
def expand(T,ls,p,n,k,e):
    if not ls: T.add((k,e),p,n); return
    l=ls[0]
    for f,c in poly_lin(l,k,e):
        z=sum(abs(x) for x in c.values()); expand(T,ls[1:],pm(p,c),n*z,k,f)
def image(r,e):
    f=[0]*NV; ls=[]
    for h,x in enumerate(r[2]):
        if x[0]=='k': f[x[1]]=e[h]
        else: assert e[h]<=0; ls+=[x[1]]*(-e[h])
    return tuple(f),ls
def mulp(p):
    """packed multiplier: H,a,b,g and the bound n"""
    a=max(m[0] for m in p)+1; b=max(m[1] for m in p)+1; mx=max(abs(c) for c in p.values()); H=1
    while not mx<2**(H-1): H+=1
    h=2**(H-1); g=0; sh=0
    for j in reversed(range(b)):
        for i in reversed(range(a)): g|=(p.get((i,j),0)+h)<<sh; sh+=H
    return (H,a,b,g),a*b*h
def cert(C,REL):
    """steps of one certificate"""
    T=Tree(); E={}
    q={(a,b):c for a,b,c in C['q']}
    def pt(p): return {(a,b):c for a,b,c in p}
    for k,e,p in C['target']:
        x=pm(q,pt(p)); d=E.setdefault((k,tuple(e)),{})
        for m,c in x.items(): d[m]=d.get(m,0)+c
    for k,e,p in C['mast']:
        d=E.setdefault((k,tuple(e)),{})
        for a,b,c in p: d[a,b]=d.get((a,b),0)-c
    E={l:{m:c for m,c in p.items() if c} for l,p in E.items()}; E={l:p for l,p in E.items() if p}
    if not E: return None
    num=lambda k,e: -sum(e[nl(k):])
    S=2**max([num(k,e) for k,e in E]+[num(REL[n][0][1],REL[n][0][2]) for n,_ in C['mult']])
    while all(c*(S//2)%2**num(*l)==0 for l,p in E.items() for c in p.values()) and S>1 and all(c*(S//2)*REL[n][1]%2**num(REL[n][0][1],REL[n][0][2])==0 for n,m in C['mult'] for *_,c in m): S//=2
    for sg in (1,-1):
        T=Tree(); EJ=[]
        for (k,e),p in sorted(E.items(),key=lambda x:key(*x[0])):
            pj={m:Fr(c*S,2**num(k,e)) for m,c in p.items()}; assert all(c.denominator==1 for c in pj.values()); pj={m:int(c) for m,c in pj.items()}
            EJ.append((k,e,pj)); T.add((k,e),pj,sum(map(abs,pj.values())))
        mg={};sy={}
        for n,m in C['mult']:
            tag,h=REL[n]; m=pt(m)
            if not m: continue
            if tag[0]=='ibp':
                _,k,e,t=tag; e=tuple(e); y={x:sg*S*h*c for x,c in m.items()}
                f=2**num(k,e); assert all(c%f==0 for c in y.values()) or True
                mg.setdefault((k,t),[]).append((e,y,f))
            else:
                _,k,e,t=tag; e=tuple(e); sy.setdefault((k,tuple(range(nl(k))),t),[]).append((e,{x:-sg*S*h*c for x,c in m.items()},2**num(k,e)))
        bad=[f for v in list(mg.values())+list(sy.values()) for e,y,f in v if any(c%f for c in y.values())]
        if bad: raise Exception(('scale',max(bad)))
        steps=[]
        for (k,t),v in sorted(mg.items()):
            i,j,ls=mv(k,t); o=[]
            for e,y,f in v:
                y={x:c//f for x,c in y.items()}; P,n=mulp(y); o.append((key(k,e),P)); 
                for h in range(NV):
                    if e[h]:
                        g=list(e); g[h]+=1; chk(g); expand(T,[ls[h]],pm(y,{(0,0):e[h]}),n*abs(e[h]),k,tuple(g))
                if i==j: T.add((k,e),pm(y,{(1,0):-1}),n)
            steps.append(('mov',(k,t),o))
        for (k,I,t),v in sorted(sy.items()):
            r=rt(k,I,t); o=[]
            for e,y,f in v:
                y={x:c//f for x,c in y.items()}; P,n=mulp(y); g,ls=image(r,e); o.append((key(k,e),key(r[1],g),P))
                T.add((k,e),pm(y,{(0,0):-1}),n); expand(T,ls,y,n,r[1],g)
            steps.append(('sym',(k,I,t),o))
        for k in sorted(SEC,key=lambda k:(-nl(k),-k)):
            gr={}
            for l in [l for l in T.all if l[0]==k and lost(*l)]: gr.setdefault(tuple(i for i in range(nl(k)) if l[1][i]>0),[]).append(l[1])
            for I,L in sorted(gr.items()):
                if RT[k,I,0][1] is None:
                    for e in L: T.v[k,e]={}; T.n[k,e]=0
                    steps.append(('zer',(k,I,0),[key(k,e) for e in sorted(L)]))
                else:
                    r=rt(k,I,0); o=[]
                    for e in sorted(L):
                        p,n=T.v[k,e],T.n[k,e]; T.v[k,e]={}; T.n[k,e]=0; g,ls=image(r,e); o.append((key(k,e),key(r[1],g))); expand(T,ls,p,n,r[1],g)
                    steps.append(('sub',(k,I,0),o))
        if not any(T.v.values()): return sg,S,EJ,steps,T
    raise Exception('not zero')
def tree(ks):
    if len(ks)==1: return f'.lf {ks[0]} 0 0'
    m=len(ks)//2; return f'.nd {ks[m-1]} ({tree(ks[:m])}) ({tree(ks[m:])})'
def treeDefs(name,ks):
    """the tree as definitions of at most 200 labels each; deep terms exceed the recursion depth of the elaborator"""
    out=[]
    def go(ks):
        if len(ks)<=200: out.append(wrap(f'def {name}_{len(out)} : T := '+tree(ks))); return f'{name}_{len(out)-1}'
        m=len(ks)//2; a=go(ks[:m]); b=go(ks[m:]); return f'.nd {ks[m-1]} ({a}) ({b})'
    if len(ks)<=1000: return [wrap(f'def {name} : T := '+tree(ks))]
    t=go(ks); return out+[wrap(f'def {name} : T := '+t)]
def polS(p): return li(f'({a}, {b}, {c})' for (a,b),c in sorted(p.items()))
def exist(ks):
    sys.path.insert(0,'@W@/cone')
    from game import facets
    from cone import cert as cone
    o=[]
    for k in ks:
        n=nl(k); ln=SEC[k]['lines']; U={};F={}
        for r,D in ((3,U),(4,F)):
            for c in itertools.combinations(range(n),r):
                x=det([ln[i][1][:r] for i in c])**2
                if x: D[tuple(int(i in c) for i in range(n))]=[x] if r==3 else [0,x]
        for e,(x,) in U.items():
            for i in range(n):
                if ln[i][0]: f=tuple(a+(b==i) for b,a in enumerate(e)); F.setdefault(f,[0,0])[0]+=x*ln[i][0]
        E=sorted(U)+sorted(F); fa=[tuple(mu)+(-m,) for mu,m in facets(E)]
        u0,st,V=cone(n,4,E,fa); UU=fa+[u for u in u0 if u not in fa]
        w=[sum(e[i] for e in E) for i in range(n)]; h=len(E); D,C=span([v for _,v in ln])
        o.append(f'''/-- The polynomials of the sector {k}. -/
{wrap(f'def tab{k} : Tab := ⟨'+li(f'({li(e)}, {U[e][0]})' for e in sorted(U))+', '+li(f'({li(e)}, {F[e][0]}, {F[e][1]})' for e in sorted(F))+'⟩')}

/-- The rows of the sector {k}. -/
{wrap(f'def rows{k} : List (List ℤ) := '+li(map(li,UU)))}

/-- The completeness of the rows of the sector {k}. -/
{wrap(f'def cone{k} : List (List ℤ × List (List ℤ)) := '+li(f'({li(p)}, {li(map(li,W))})' for p,W in st))}

/-- The sector {k} has common rows for all positive values of the parameter. -/
theorem famsOn{k} :
    prob.FamsOn {k} ((tab{k}.polyU ++ tab{k}.polyΦ).map Prod.fst) rows{k} :=
  Prob.famsOn_of_ok (τ := tab{k}) (U := rows{k}) (w := {li(w)})
    (h := {h}) (C := cone{k}) (D := {D})
    (A := {li(map(li,C))})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams{k} : prob.Fams {k} := famsOn{k}.fams

/-- Every label of the sector {k} has a value. -/
theorem fine{k} (hd : Irr d) (ht : 0 < t) : prob.Fine d t {k} := fams{k}.fine hd ht
''')
        print(k,'lines',n,'exponents',len(E),'rows',len(UU),'steps',len(st),'vectors',sum(len(W) for _,W in st),flush=True)
    return o
if __name__=='__main__':
    if sys.argv[1]=='sectors':
        V=[]
        for k in sorted(SEC):
            vs=[var(k,h) for h in range(NV)]
            V.append(f'⟨{nl(k)}, {NV-nl(k)}, {li(f"⟨{a}, {b}, {li(u)}, {li(v)}⟩" for a,b,u,v in vs)}⟩')
        s=HEAD%('public import QED.DimReg.GaussCert.Run\npublic import QED.FourLoop.SetOneD.Num.Statement\n','''# The sectors of group I(d)

The lines and numerators of the 44 sectors with three loop momenta. The numerators are the doubled
scalar products `2 p i · p j`; then all relations have integer coefficients.''','open QED.DimReg.GaussCert\n')
        s+='/-- **The sectors.** The second variable is the square of the external momentum. -/\n'+wrap('def prob : Prob := ⟨3, 0, 1, ['+',\n  '.join(V)+']⟩')
        s+='\n\n/-- The sectors as lines and scalar products. -/\n'+wrap('def sectors : List Sector := ['+',\n  '.join(f'⟨3, {li(f"({m}, {li(v)})" for m,v in SEC[k]["lines"])}, {li(f"({a}, {b})" for a,b in SEC[k]["aux"])}⟩' for k in sorted(SEC))+']')
        s+='\n\ntheorem prob_sq {t : ℝ} : prob.sq t = t := by simp [Prob.sq, prob]\n\nend QED.FourLoop.QuenchedLoop.Num.Rel\n'
        open(OUT+'Sectors.lean','w').write(s)
    elif sys.argv[1]=='exist':
        nm,ks=sys.argv[2],list(map(int,sys.argv[3:])); o=exist(ks)
        s=HEAD%('public import QED.DimReg.GaussCert.Pole\npublic import QED.FourLoop.SetOneD.Num.Rel.Sectors\n','''# The labels of the sectors have values

The two polynomials of a sector, the rows of its facets and the proof that they are complete, for
the sector%s %s.'''%('s' if len(ks)>1 else '',', '.join(map(str,ks))),'open QED.DimReg.GaussCert\nopen QED.DimReg.TwoLoopSESector (Irr)\n')
        s+='variable {d t : ℝ}\n\n'+'\n'.join(o)+'\nend QED.FourLoop.QuenchedLoop.Num.Rel\n'; open(OUT+nm+'.lean','w').write(s)
    elif sys.argv[1]=='rel':
        P=json.load(open(sys.argv[2])); nm=sys.argv[3]; REL={n:(t,h) for n,t,h in P['relations']}; CS=[]
        for C in P['certs']:
            r=cert(C,REL)
            if r is None: print(C['name'],'empty'); continue
            sg,S,EJ,st,T=r; D=max([m[0] for p in T.v.values() for m in p]+[P_[1]+2 for s in st if s[0] in('mov','sym') for *_,P_ in s[2]]+[m[0]+1 for _,_,p in EJ for m in p])
            W=T.maxn.bit_length()+1; print(C['name'],'sign',sg,'scale',S,'labels',len(T.all),'steps',{t:sum(len(s[2]) for s in st if s[0]==t) for t in('mov','sym','sub','zer')},'adds',T.ops,'W',W,'D',D,flush=True); CS.append((C,EJ,st,T,W,D))
        json.dump(None,open('/dev/null','w'))
        used={}
        for *_,st,T,W,D in CS:
            for t,a,_ in st: used.setdefault('mov' if t=='mov' else 'zer' if t=='zer' else 'rt',set()).add(a)
        nmr=lambda a:'r%d'%RT[a][0]; nmz=lambda a:'z%d'%RT[a][0]; nmm=lambda a:'m%d_%d'%a; LIM=1300
        def files(pre,first,doc,items):
            """items in files of at most LIM lines, each file imports the one before"""
            fs=[[]];n=0
            for x in items:
                c=x.count('\n')+2
                if n+c>LIM and fs[-1]: fs.append([]);n=0
                fs[-1].append(x);n+=c
            last=first
            for i,f in enumerate(fs):
                open(OUT+f'{nm}{pre}{i}.lean','w').write(HEAD%(f'public import QED.FourLoop.SetOneD.Num.Rel.{last}\n',doc,'open QED.DimReg.GaussCert\n')+'\n\n'.join(f)+'\n\nend QED.FourLoop.QuenchedLoop.Num.Rel\n'); last=f'{nm}{pre}{i}'
            print(pre,'files',len(fs)); return last
        it=[]
        for a in sorted(used['mov']):
            i,j,ls=mv(*a); it.append(wrap(f'def {nmm(a)} : prob.Mov := ⟨⟨{a[0]}, {i}, {j}, {li(map(linS,ls))}⟩, by~decide~+kernel⟩'))
        for a in sorted(used['rt']): it.append(wrap(f'def {nmr(a)} : prob.Route := ⟨{routeS(rt(*a))}, by~decide~+kernel⟩'))
        for a in sorted(used.get('zer',())): it.append(wrap(f'def {nmz(a)} : prob.Zer := ⟨{zerS(zer(*a))}, by~decide~+kernel⟩'))
        last=files('Moves','Sectors',f"""# Relations of the sectors: {nm}

The changes of the momenta which give the relations by integration by parts (`m`), the changes of
routing (`r`) and the vanishing labels (`z`), each with its finite check.""",it); it=[]
        for n,(C,EJ,st,T,W,D) in enumerate(CS):
            x=[]
            for t,a,o in st:
                for c in range(0,len(o),200):
                    q=o[c:c+200]
                    if t=='mov': x.append(f'.mov {nmm(a)} '+li(f'({k}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,p in q))
                    elif t=='sym': x.append(f'.sym {nmr(a)} '+li(f'({k}, {l}, ⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}⟩)' for k,l,p in q))
                    elif t=='sub': x.append(f'.sub {nmr(a)} '+li(f'({k}, {l})' for k,l in q))
                    else: x.append(f'.zer {nmz(a)} '+li(q))
            big=sum(len(p) for *_,p in EJ)>1000; ps=[]
            for i,(k,e,p) in enumerate(EJ):
                if big and len(p)>20: it.append(wrap(f'def {nm}P{n}_{i} : List (ℕ × ℕ × ℤ) := '+polS(p))); ps.append(f'({key(k,e)}, {nm}P{n}_{i})')
                else: ps.append(f'({key(k,e)}, {polS(p)})')
            it.append(wrap(f'def {nm}E{n} : List (ℕ × List (ℕ × ℕ × ℤ)) := '+li(ps)))
            it+=treeDefs(f'{nm}T{n}',sorted(key(*l) for l in T.all))
            parts=[[]];z=0
            for y in x:
                if z+len(y)>60000 and parts[-1]: parts.append([]);z=0
                parts[-1].append(y);z+=len(y)
            for i,p in enumerate(parts): it.append(wrap(f'def {nm}S{n}_{i} : List (Stp prob) := '+li(p)))
            sm=' ++ '.join(f'{nm}S{n}_{i}' for i in range(len(parts)))
            it.append(wrap(f'theorem {nm}C{n} : check {W} {D} {nm}T{n} {nm}E{n} ({sm}) = true := by~decide~+kernel'))
        print('last file',files('Certs',last,f"""# Certificates: {nm}

The combinations `E` of labels and the steps `S` which show that they vanish.""",it))
