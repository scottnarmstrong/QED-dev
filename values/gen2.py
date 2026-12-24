"""Own densities with self-energy blocks and soft letters. python gen2.py NAME [CTRL]  -> S_NAME.txt
Slots: ('S',l) q_l/+1 with propagator; ('Q',l) q_l/ without propagator; ('E',l) eikonal slot p/+1 (+-Delta/2) with propagator; 'MU'.
A group = (levels of lines, levels of photons, exponent type per level: 'o' on-shell, 'a' photon parameters). Monomial = c, y-powers, pairs, Z."""
import sys,itertools
from fractions import Fraction as Fr
_a=sys.argv[:]; sys.argv=['gen.py','1']
_s=open('gen.py').read(); exec(_s[_s.index('import sys,itertools'):_s.index('seg=[]; op=set()')]); exec(_s[_s.index('@functools.lru_cache'):_s.index('from fractions')]); sys.argv=_a
W={'1':[0,0],'1m':[0,0],'2a':[0,1,0,1],'2b':[0,1,1,0],'h':[0,1,1,2,2,0],'j':[0,1,2,2,1,0],'i':[0,1,2,1,2,0],'g':[0,1,2,2,0,1],'b':[0,1,0,2,2,1],'e':[0,1,1,2,0,2]}
nm=sys.argv[1]; CTRL=sys.argv[2] if len(sys.argv)>2 else ''; w=W[nm]; n=len(w)//2; ns=2*n-1
seg=[]; op=set()
for v in w[:-1]: op^={v}; seg.append(tuple(int(i in op) for i in range(n)))
lines=sorted(set(seg),key=seg.index); ln=[lines.index(s) for s in seg]; NE=len(lines); NL=n+NE
PJ=[]
for a in ([],['p']):
    for b in ([],['p']): PJ+=[(1,a+[100,101]+b),(-1,a+[101,100]+b)]
def pairings(S):
    if not S: yield (); return
    yield from pairings(S[1:])
    for i in range(1,len(S)):
        for q in pairings(S[1:i]+S[i+1:]): yield ((S[0],S[i]),)+q
groups={}; SBl=[]
def put(gk,c,y,prs,z,v):
    if v:
        T=groups.setdefault(gk,{}); k=(tuple(c),tuple(y),tuple(sorted(tuple(sorted(p)) for p in prs)),z); T[k]=T.get(k,0)+v
def expand(toks,lev):
    """yield (coef, word, c, y, pairs) for all slot choices without Z; word entries 'p' or indices"""
    pos=[i for i,t in enumerate(toks) if isinstance(t,tuple)]; g=[i for i in pos if toks[i][0] in 'SQ']; c=[0]*NE
    for i in pos: c[toks[i][1]]+=toks[i][0] in 'SE'
    for prs in pairings(g):
        if any(lev[toks[i][1]]!=lev[toks[j][1]] for i,j in prs): continue
        lab={}
        for q,(i,j) in enumerate(prs): lab[i]=lab[j]=1000+q
        fr=[i for i in pos if i not in lab]
        for ch in itertools.product(*[((1,) if toks[i][0]=='Q' else (0,1)) for i in fr]):
            cc=dict(zip(fr,ch)); wd=[]; y=[0]*NE
            for i,t in enumerate(toks):
                if i in lab: wd.append(lab[i])
                elif i in cc:
                    if cc[i]:
                        wd.append('p')
                        if t[0]!='E': y[t[1]]+=1
                else: wd.append(t)
            yield (-1)**len(prs),wd,c,y,[(toks[i][1],toks[j][1]) for i,j in prs]
def T4(pre,wd): return sum(cf*tr(canon(list(pw)+wd)) for cf,pw in pre if (len(pw)+len(wd))%2==0)
def mer(c,y,p,b): return [x+u for x,u in zip(c,b[0])],[x+u for x,u in zip(y,b[1])],list(p)+list(b[2])
B0=([0]*NE,[0]*NE,[])
def emit(gk,toks,co,b=B0):
    """F2 projector of the chain toks (contains 'MU'), times co and the block monomial b=(c,y,pairs)"""
    lev=gk[0]; m=toks.index('MU')
    for new,pre in ((100,[(1,[100])]),('p',[(-4,['p']),(-3,[])])):
        t=toks[:m]+[new]+toks[m+1:]
        for cf,wd,c,y,p in expand(t,lev):
            v=T4(pre,wd)
            if v: put(gk,*mer(c,y,p,b),None,co*cf*v)
    sg=lambda i:1 if i<m else -1
    pr=[i for i,t in enumerate(toks) if isinstance(t,tuple) and t[0] in 'SE']
    sb=tuple(Fr(sum(sg(i) for i in pr if toks[i][1]==l),max(1,sum(1 for i in pr if toks[i][1]==l))) for l in range(NE))
    if sb not in SBl: SBl.append(sb)
    for i,t in enumerate(toks):
        if not isinstance(t,tuple): continue
        u=toks[:i]+[101]+toks[i+1:]; u[m]=100
        for cf,wd,c,y,p in expand(u,lev):
            v=T4(PJ,wd)
            if v:
                c=list(c); c[t[1]]+=t[0] in 'SE'
                put(gk,*mer(c,y,p,b),(SBl.index(sb),-1 if t[0]=='E' else t[1],sg(i)),co*cf*v*Fr(1,4))
def bare(s): 
    t=[]
    for i,v in enumerate(w):
        t.append(v)
        if i<ns: t+= [('S',ln[i])]+(['MU',('S',ln[i])] if i==s else [])
    return t
def unit(l,k=1): return [k*int(i==l) for i in range(NE)]
def badd(*bs):
    r=B0
    for b in bs: r=mer(*r,b)
    return r
def se_rows(toks,g,A,par):
    """one-loop self-energy or vertex letter of photon g, line A on line par: list of (exp type, coef, tokens, block monomial)"""
    i,j=[k for k,t in enumerate(toks) if t==g]; L,M,R=toks[:i],toks[i+1:j],toks[j+1:]
    if 'MU' in M: return [('a',-1,L+[g,900+g,'MU',900+g,g]+R,(unit(A,2),[0]*NE,[(A,A)]))]
    yb=(unit(A),unit(A),[]); ob=(unit(A),[0]*NE,[])
    return [('a',-2,L+[('Q',par)]+R,yb),('a',2,L+R,yb),('o',4,L+R,ob),('o',-2,L+R,yb)]
def eik(toks,ls): return [('E',t[1]) if isinstance(t,tuple) and t[0]=='S' and t[1] in ls else t for t in toks]
O_=lambda lev,ph,ex,sg:(tuple(lev),tuple(ph),tuple(ex),sg)
def Dfac(l): # <D_l> at one more power: c+1 , D = y^2-1-4C ; alpha^{c}/c! convention handled by caller through c
    return [(1,(unit(l),unit(l,2),[])),(-1,(unit(l),[0]*NE,[])),(-4,(unit(l),[0]*NE,[(l,l)]))]
one=[0]*NE
if nm=='1': emit(O_([0],[0],'o',1),bare(0),1)
if nm=='1m':  # unit insertion on the soft line, and the null density
    emit(O_([0],[0],'o',1),[0,('S',0),'MU',('S',0),('S',0),0],1); emit(O_([0],[0],'o',1),[0,('S',0),('S',0),'MU',('S',0),0],1)
if nm=='2a':
    for s in range(ns):
        emit(O_([0]*3,[0]*2,'o',1),bare(s),1)
if nm=='2b':
    for s in range(ns):
        t=bare(s); emit(O_([0,0],[0,0],'o',1),t,1)
        for ex,co,u,b in se_rows(t,1,1,0): emit(O_([0,1],[0,1],'o'+ex,-1),u,co,b)
        if s==1: emit(O_([0,1],[0,1],'oo',-1),eik(t,[0]),1)      # C
if nm=='h':   # lines 0: k0, 1: k0+k1, 2: k0+k2
    for s in range(ns):
        t=bare(s); emit(O_([0]*3,[0]*3,'o',1),t,1)
        RA=se_rows(t,1,1,0)
        for ex,co,u,b in RA:
            emit(O_([0,1,0],[0,1,0],'o'+ex,-1),u,co,b)
            for e2,c2,u2,b2 in se_rows(u,2,2,0): emit(O_([0,1,2],[0,1,2],'o'+ex+e2,1),u2,co*c2,badd(b,b2))
        for e2,c2,u2,b2 in se_rows(t,2,2,0): emit(O_([0,0,2],[0,0,2],'oo'+e2,-1),u2,c2,b2)
    for s,g,A in ((3,1,1),(1,2,2)):       # mu inside the other photon v; g is the self-energy on the soft line
        t=bare(s); i,j=[k for k,x in enumerate(t) if x==g]
        # C (sign -1): S X S -> D*(p/+1)*{...}, X = self-energy minus rows, first order in D
        L=eik(t[:i-1],[0]); R=eik(t[j+1:],[0]); lv=[0,1,2]; ob=(unit(A),one,[]); yb=(unit(A),unit(A),[]); rb=(unit(A,2),unit(A),[])   # rb = alpha*y = a alpha/V
        for cd,db in Dfac(0):
            for ty,co,b in (('o',-2,yb),('o',2*4,rb),('o',2*-2,badd(rb,([0]*NE,unit(A),[]))),('a',2,yb)):
                if CTRL=='nokin' and ty=='a': continue
                ex=['o','o','o']; ex[A]=ty; emit(O_(lv,lv,ex,-1),L+R,co*cd,badd(b,db))
        # D: soft photons 0,g. exact two-loop label from the eikonal chain; soft row; T_C of the letter
        ld=[0,0,0]; ld[3-A]=1; pd=[0,0,0]; pd[3-g]=1
        emit(O_(ld,pd,'oo',-1),eik(t,[0,A]),1)
        E1=eik(t,[0,A])
        # soft row: gamma (p/+1) gamma between eikonal slots = its on-shell value; keep the trace, replace the label by the product
        emit(O_(lv,lv,'ooo',1),E1,1)
        if CTRL!='noDC':
            for cd,db in Dfac(0): emit(O_(lv,lv,'ooo',1),E1,cd,badd(([-1*int(q==A)-int(q==0) for q in range(NE)],one,[]),rb,db))
if nm=='j':   # lines 0: k0, 1: k0+k1, 2: k0+k1+k2
    def lead(toks,par,deg0):
        """leading coefficient of the block slots (lines 1,2) : pairs inside, at most one slot left; yields (coef,tokens,block monomial)"""
        pos=[i for i,t in enumerate(toks) if isinstance(t,tuple) and t[1] in deg0]; c=[0]*NE
        for i in pos: c[toks[i][1]]+=toks[i][0]=='S'
        for prs in pairings(pos):
            d=2*len(deg0)+sum(c[l]-1 for l in deg0)-2*len(deg0)-len(prs)
            if d<0: raise SystemExit('power divergence')
            if d>0: continue
            lab={}
            for q,(i,j) in enumerate(prs): lab[i]=lab[j]=800+q
            fr=[i for i in pos if i not in lab]
            for ch in itertools.product(*[((1,) if toks[i][0]=='Q' else (0,1)) for i in fr]):
                cc=dict(zip(fr,ch)); u=[]; y=[0]*NE
                for i,t in enumerate(toks):
                    if i in lab: u.append(lab[i])
                    elif i in cc:
                        if cc[i]: u.append(('Q',par)); y[t[1]]+=1
                    else: u.append(t)
                yield (-1)**len(prs),u,(c,y,[(toks[i][1],toks[j][1]) for i,j in prs])
    def scal(gk,X,co,b):
        """tr[(p/+1)X]/tr 1 of the hard block X on shell"""
        for cf,wd,c,y,p in expand(X,gk[0]):
            v=T4([(1,[]),(1,['p'])],wd)
            if v: put(gk,*mer(c,y,p,b),None,co*cf*v)
    KN=Fr(0) if CTRL=='nonull' else None
    if KN is None: import json; KN=Fr(json.load(open('null.json')))
    nul=[(cd,badd(db,(unit(0,2),one,[]))) for cd,db in Dfac(0)]+[(1,(unit(0,2),one,[]))]   # alpha^2/2 <D> + alpha
    for s in range(ns):
        t=bare(s); inn=1<=s<=3
        L=[(('o','o','o'),[0,0,0],1,t,B0)]
        emit(O_([0]*3,[0]*3,'o',1),t,1)
        RA=se_rows(t,2,2,1)
        for ex,co,u,b in RA: emit(O_([0,0,1],[0,0,1],'o'+ex,-1),u,co,b)
        for co,u,b in lead(t,0,(1,2)): emit(O_([0,1,1],[0,1,1],'oa',-1),u,co,b)
        PA=[(ex,co*c1,u1,badd(b,b1)) for ex,co,u,b in RA for c1,u1,b1 in lead(u,0,(1,))]
        for ex,co,u,b in PA: emit(O_([0,1,2],[0,1,2],'oa'+ex,1),u,co,b)
        # C, soft photon 0
        if inn:
            e=eik(t,[0]); emit(O_([0,1,1],[0,1,1],'oo',-1),e,1)
            for ex,co,u,b in RA: emit(O_([0,1,2],[0,1,2],'oo'+ex,1),eik(u,[0]),co,b)
            for co,u,b in lead(t,0,(1,2)): emit(O_([0,1,1],[0,1,1],'oa',1),[('E',0) if x==('Q',0) else x for x in eik(u,[0])],co,b)
            if s==2:   # D: photons 0,1 soft; DC: product label
                e=eik(t,[0,1]); emit(O_([0,0,1],[0,0,1],'oo',-1),e,1); emit(O_([0,1,2],[0,1,2],'ooo',1),e,1)
        elif s==0:    # null density for the residual mass on the soft line (both mirror positions of mu together)
            i,j=[k for k,x in enumerate(t) if x==1]
            for cn,nb in nul:
                X=lambda u:u[2+2:-2]      # tokens between the soft slots: 0 S MU S [X] S 0
                scal(O_([0,1,1],[0,1,1],'oo',1),X(t),-cn*KN,nb)
                for ex,co,u,b in RA: scal(O_([0,1,2],[0,1,2],'oo'+ex,-1),X(u),-cn*KN*co,badd(b,nb))
                for co,u,b in lead(t,1,(1,2)): scal(O_([0,1,1],[0,1,1],'oa',-1),[('E',9) if x==('Q',1) else x for x in X(u)],-cn*KN*co,badd(b,nb)) if 0 else None
                for sgn,LL in ((-1,[('a',None,co,u,b) for co,u,b in lead(t,0,(1,2))]),(1,PA_:=[(('a'+ex),1,co,u,b) for ex,co,u,b in PA])):
                    for exx,pa,co,u,b in LL:
                        gk=O_([0,1,1] if pa is None else [0,1,2],[0,1,1] if pa is None else [0,1,2],'o'+exx,sgn)
                        scal(gk,['p' if x==('Q',0) else x for x in X(u)],-cn*KN*co,badd(b,nb))
CT=[3000]
def LEAD(toks,par,deg0,nph):
    """leading UV coefficient (degree 0) of the block with electron lines deg0 and nph photons"""
    pos=[i for i,t in enumerate(toks) if isinstance(t,tuple) and t[1] in deg0]; c=[0]*NE
    for i in pos: c[toks[i][1]]+=toks[i][0]=='S'
    for prs in pairings(pos):
        d=sum(c)-nph-len(prs)
        if d<0: raise SystemExit('power divergence')
        if d>0: continue
        lab={}
        for i,j in prs: CT[0]+=1; lab[i]=lab[j]=CT[0]
        fr=[i for i in pos if i not in lab]
        for ch in itertools.product(*[((1,) if toks[i][0]=='Q' else (0,1)) for i in fr]):
            cc=dict(zip(fr,ch)); u=[]; y=[0]*NE
            for i,t in enumerate(toks):
                if i in lab: u.append(lab[i])
                elif i in cc:
                    if cc[i]: u.append(('Q',par)); y[t[1]]+=1
                else: u.append(t)
            yield (-1)**len(prs),u,(c,y,[(toks[i][1],toks[j][1]) for i,j in prs])
def many(gk,L): 
    for co,u,b in L: emit(gk,u,co,b)
def then(L,par,deg0,nph): return [(co*c1,u1,badd(b,b1)) for co,u,b in L for c1,u1,b1 in LEAD(u,par,deg0,nph)]
if nm=='i':   # lines 0:k0 1:k01 2:k012 3:k02 ; A photon 1 (1,2), B photon 2 (2,3), P photons 1,2
    assert lines==[(1,0,0),(1,1,0),(1,1,1),(1,0,1)]
    for s in range(ns):
        t=bare(s); a=list(LEAD(t,0,(1,2),1)); b=list(LEAD(t,0,(2,3),1)); p=list(LEAD(t,0,(1,2,3),2)); pa=then(a,0,(3,),1); pb=then(b,0,(1,),1)
        emit(O_([0]*4,[0]*3,'o',1),t,1)
        many(O_([0,1,1,0],[0,1,0],'oa',-1),a); many(O_([0,0,1,1],[0,0,1],'oa',-1),b); many(O_([0,1,1,1],[0,1,1],'oa',-1),p)
        many(O_([0,2,2,1],[0,2,1],'oaa',1),pa); many(O_([0,1,2,2],[0,1,2],'oaa',1),pb)
        if 1<=s<=3:
            emit(O_([0,1,1,1],[0,1,1],'oo',-1),eik(t,[0]),1)
            many(O_([0,2,2,1],[0,2,1],'ooa',1),[(c,eik(u,[0]),x) for c,u,x in a]); many(O_([0,1,2,2],[0,1,2],'ooa',1),[(c,eik(u,[0]),x) for c,u,x in b])
if nm=='g':   # lines 0:k0 1:k01 2:k012 3:k1 ; A = self-energy photon 2 on line 1; P photons 0,2 ; Q photons 1,2 ; D photons 0,1
    assert lines==[(1,0,0),(1,1,0),(1,1,1),(0,1,0)]
    for s in range(ns):
        t=bare(s); emit(O_([0]*4,[0]*3,'o',1),t,1)
        RA=se_rows(t,2,2,1)
        for ex,co,u,b in RA:
            emit(O_([0,0,1,0],[0,0,1],'o'+ex,-1),u,co,b)
            many(O_([1,1,2,0],[1,0,2],'oa'+ex,1),then([(co,u,b)],0,(0,1),1)); many(O_([0,1,2,1],[0,1,2],'oa'+ex,1),then([(co,u,b)],0,(1,3),1))
        many(O_([1,1,1,0],[1,0,1],'oa',-1),LEAD(t,0,(0,1,2),2)); many(O_([0,1,1,1],[0,1,1],'oa',-1),LEAD(t,0,(1,2,3),2))
        if s==2: emit(O_([0,0,1,0],[0,0,1],'oo',-1),eik(t,[0,1,3]),1)
if nm=='b':   # lines 0:k0 1:k01 2:k1 3:k12 ; A = self-energy photon 2 on line 2; B vertex photon 0 (0,1); P photons 1,2 (1,2,3); D soft 0,1; E soft 1
    assert lines==[(1,0,0),(1,1,0),(0,1,0),(0,1,1)]
    for s in range(ns):
        t=bare(s); emit(O_([0]*4,[0]*3,'o',1),t,1)
        B=list(LEAD(t,None,(0,1),1)); many(O_([1,1,0,0],[1,0,0],'oa',-1),B)
        many(O_([0,1,1,1],[0,1,1],'oa',-1),LEAD(t,None,(1,2,3),2))
        for ex,co,u,b in se_rows(t,2,3,2):
            emit(O_([0,0,0,1],[0,0,1],'o'+ex,-1),u,co,b)
            many(O_([1,1,0,2],[1,0,2],'oa'+ex,1),then([(co,u,b)],None,(0,1),1))
            many(O_([0,1,1,2],[0,1,2],'oa'+ex,1),then([(co,u,b)],None,(1,2),1))
        if s==3:
            emit(O_([0,0,0,1],[0,0,1],'oo',-1),eik(t,[0,1,2]),1)                 # D
            emit(O_([1,1,0,2],[1,0,2],'ooo',-1),eik(t,[2]),1)                     # E: end block of photon 0 at zero soft momentum
            emit(O_([1,1,0,2],[1,0,2],'ooo',1),eik(t,[0,1,2]),1)                  # E(D)
            many(O_([1,1,0,2],[1,0,2],'oao',1),[(c,eik(u,[2]),x) for c,u,x in B]) # E B
if nm=='e':   # lines 0:k0 1:k01 2:k02 3:k2 ; B = self-energy photon 1 on line 0; A vertex photon 2 (2,3); P photons 0,1 (0,1,2); D soft 0,2; E soft 0
    assert lines==[(1,0,0),(1,1,0),(1,0,1),(0,0,1)]
    for s in range(ns):
        t=bare(s); emit(O_([0]*4,[0]*3,'o',1),t,1)
        A=list(LEAD(t,None,(2,3),1)); many(O_([0,0,1,1],[0,0,1],'oa',-1),A)
        many(O_([1,1,1,0],[1,1,0],'oa',-1),LEAD(t,None,(0,1,2),2))
        for ex,co,u,b in se_rows(t,1,1,0):
            emit(O_([0,1,0,0],[0,1,0],'o'+ex,-1),u,co,b)
            many(O_([0,2,1,1],[0,2,1],'oa'+ex,1),then([(co,u,b)],None,(2,3),1))
            many(O_([1,2,1,0],[1,2,0],'oa'+ex,1),then([(co,u,b)],None,(0,2),1))
        if s==1:
            emit(O_([0,1,0,0],[0,1,0],'oo',-1),eik(t,[0,2,3]),1)
            emit(O_([0,2,1,1],[0,2,1],'ooo',-1),eik(t,[0]),1)
            emit(O_([0,2,1,1],[0,2,1],'ooo',1),eik(t,[0,2,3]),1)
            many(O_([0,2,1,1],[0,2,1],'oao',1),[(c,eik(u,[0]),x) for c,u,x in A])
out=[f'{n} {NE} {len(groups)} {max(1,len(SBl))}']+[' '.join(map(str,l)) for l in lines]+[' '.join(str(float(x)) for x in r) for r in (SBl or [(0,)*NE])]
tot=0
for (lev,ph,ex,sg),T in groups.items():
    T={k:v for k,v in T.items() if v}; tot+=len(T); out.append(f'{sg} {len(T)} '+' '.join(map(str,lev))+' '+' '.join(map(str,ph))+' '+' '.join(str(int(x=="a")) for x in list(ex)+['o']*(3-len(ex))))
    for (c,y,p,z),v in T.items(): out.append(' '.join(map(str,c))+' '+' '.join(map(str,y))+f' {len(p)} '+' '.join(f'{a} {b}' for a,b in p)+(' -9 0 0' if z is None else ' %d %d %d'%z)+f' {float(v)!r}')
open(f'S_{nm}{CTRL}.txt','w').write('\n'.join(out)+'\n'); print(nm,'groups',len(groups),[(k,len([1 for v in T.values() if v])) for k,T in groups.items()] if len(groups)<30 else '','monomials',tot)
