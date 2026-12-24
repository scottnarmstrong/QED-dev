"""Exact checker for a certificate of Theorem R. Reads one JSON file (integers only), imports nothing of plans/m3/work.
Function names and order follow LEAN.md section 3. Integers and dictionaries only; no floating point, no computer algebra library."""
import json,sys,time
class Bad(Exception): pass
CNT={}
SUBST={}      # per ray: list of (i,k), a_i := b_i - b_k ; part of the certificate
REL={}        # per ray: atom -> list of (coefficient, [(atom, power)]) with the same leading fraction ; part of the certificate
SLOW=False   # True: clear denominators of the whole series (any negative order); False: order -1 with symbols
def cnt(k,n=1): CNT[k]=CNT.get(k,0)+n
def need(b,msg):
    if not b: raise Bad(msg)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
# ---------- polynomials: dict exponent tuple -> int
def padd(a,b,s=1):
    r=dict(a)
    for k,c in b.items():
        c=r.get(k,0)+s*c
        if c: r[k]=c
        else: r.pop(k,None)
    return r
def pmul(a,b,tag='poly products'):
    cnt(tag,len(a)*len(b)); r={}
    for k,c in a.items():
        for l,e in b.items(): q=tuple(x+y for x,y in zip(k,l)); r[q]=r.get(q,0)+c*e
    return {k:c for k,c in r.items() if c}
def ppow(a,k,one):
    r=one
    for _ in range(k): r=pmul(r,a)
    return r
# ---------- check
def check_wf(S,n):
    need(all(isinstance(v,int) and v>=1 for v in S['nu']) and len(S['nu'])==n,'nu')
    for p in S['P']: need(len(p)>0 and all(len(m)==n and min(m)>=0 and c>0 for m,c in p),'P coefficients')
    np_,na=len(S['P']),len(S['atoms'])
    for N,b in S['atoms']: need(0<=b<np_ and all(len(m)==n and min(m)>=0 for m,c in N) and len(N)>0,'atoms')
    for X in S['terms']:
        need(X['sign'] in (1,-1) and all(0<=u<np_ for u in X['us']) and all(0<=a<np_ and 0<=b<np_ for a,b in X['ex']) and all(0<=a<na and k>0 for c,m in X['num'] for a,k in m) and len(X['num'])>0,'term')
def order_table(S,rays):
    T=[]
    for v in rays:
        cnt('order table: inner products',sum(map(len,S['P']))+sum(len(N) for N,_ in S['atoms']))
        T.append(([[dot(m,v) for m,c in p] for p in S['P']],[[dot(m,v) for m,c in N] for N,_ in S['atoms']]))
    ordP=[[min(x) for x in t[0]] for t in T]; ordA=[[min(x)-ordP[j][S['atoms'][a][1]] for a,x in enumerate(t[1])] for j,t in enumerate(T)]
    return T,ordP,ordA
def check_tree(t,path,rays,cones,n,seen,depth=0):
    CNT['tree depth']=max(CNT.get('tree depth',0),depth)
    if t[0]=='N':
        cnt('tree nodes'); need(len(t[1])==n and any(t[1]),'node'); check_tree(t[2],path+[t[1]],rays,cones,n,seen,depth+1); check_tree(t[3],path+[[-x for x in t[1]]],rays,cones,n,seen,depth+1); return
    if len(t)==5: _,c,De,D,F=t; sx=cones[c]
    else: _,c,sx,De,D,F=t; need(set(sx)<=set(cones[c]) and len(sx)==n,'leaf: simplex not in its cone')   # (F) and groups restrict to subsets
    cnt('tree leaves'); need(0<=c<len(cones) and De>0 and len(D)==n and len(F)==n,'leaf'); seen.add(c)
    for i in range(n):                                             # sum_j D_j (x) v_j = De * 1
        for k in range(n): need(sum(D[j][i]*rays[sx[j]][k] for j in range(n))==(De if i==k else 0),'leaf: not the dual basis')
    cnt('leaf: integer products',n**3)
    for j in range(n):
        mu,co=F[j]; need(mu>0 and all(x>=0 and 0<=k<len(path) for k,x in co),'leaf: sign'); cnt('leaf: integer products',n*(len(co)+1)); CNT['leaf: largest coefficient']=max([CNT.get('leaf: largest coefficient',0),mu]+[x for _,x in co])
        need(all(mu*D[j][i]==sum(x*path[k][i] for k,x in co) for i in range(n)),'leaf: combination')
def check_cone(S,t,minm,T,ordP):                                    # (F)
    for p in range(len(S['P'])):
        for j in t: cnt('(F): comparisons',len(S['P'][p])); need(T[j][0][p][minm[p]]==ordP[j][p],'(F) no common minimal monomial')
    for a,b in {tuple(e) for X in S['terms'] for e in X['ex']}:
        e=[ordP[j][a]-ordP[j][b] for j in t]; cnt('(F): signs',len(t)); need(min(e)>=0 or max(e)<=0,'(F) exponent of mixed sign')
flat=lambda X,o:any(o[a]<o[b] for a,b in X['ex'])
kappa=lambda X,o:sum(o[u] for u in X['us'])
def check_groups(S,t,groups,classes,ordP):
    TT=S['terms']; need(sorted(i for g in groups for i in g)==list(range(len(TT))),'groups: partition')
    for g in groups:
        for j in t:
            f={flat(TT[i],ordP[j]) for i in g}; need(len(f)==1 and len({kappa(TT[i],ordP[j]) for i in g})==1,'group: kappa or flat'); cnt('groups: comparisons',len(g))
            if not f.pop():
                s=set(g)
                for c in classes[j]: need(set(c)<=s or not (set(c)&s),'class cut by a group'); cnt('groups: comparisons',len(c))
def lead(p,vals,o): return {tuple(m)+(0,):c for (m,c),x in zip(p,vals) if x==o}
def check_ray(S,j,v,classes,T,ordP,ordA,n):                         # (V), order 0 only
    TT=S['terms']; one={(0,)*(n+1):1}; nf=[i for i,X in enumerate(TT) if not flat(X,ordP[j])]; need(sorted(i for c in classes for i in c)==nf,'classes: partition')
    LP=lambda p:lead(S['P'][p],T[j][0][p],ordP[j][p]); LA=lambda a:lead(S['atoms'][a][0],T[j][1][a],ordA[j][a]+ordP[j][S['atoms'][a][1]]); lp={}; crit=False; can={}; reps=[]
    def canon(a):
        if a not in can:
            N,D=LA(a),LPc(S['atoms'][a][1]); can[a]=None if N==D else next((b for b in reps if pmul(N,LPc(S['atoms'][b][1]),'(V) identification: products')==pmul(LA(b),D,'(V) identification: products')),a)
            if can[a]==a: reps.append(a)
        return can[a]
    def LPc(p):
        if p not in lp: lp[p]=LP(p)
        return lp[p]
    for c in classes:
        need(len(c)>0,'empty class'); lo=[]
        for i in c:
            X=TT[i]; b=dot(S['nu'],v)-2*kappa(X,ordP[j]); lo.append([b+sum(k*ordA[j][a] for a,k in m) for _,m in X['num']])
        mn=min(min(x) for x in lo)
        if mn<=-1:
            crit=True; (first_order_class if mn==-1 and not SLOW else deep_class)(S,j,v,c,lo,mn,T,ordP,ordA,n); CNT['(V) lowest order']=min(CNT.get('(V) lowest order',0),mn); continue
        if mn>=1: continue
        crit=True; U=[]; E=[]
        for i in c:                                                 # equal leading U products, equal leading exponents
            u=one
            for p in TT[i]['us']: u=pmul(u,LPc(p),'(V) class test: products')
            num,den={},one
            for a,b in TT[i]['ex']:
                if ordP[j][a]==ordP[j][b]: num=padd(pmul(num,LPc(b),'(V) class test: products'),pmul(LPc(a),den,'(V) class test: products')); den=pmul(den,LPc(b),'(V) class test: products')
            U.append(u); E.append((num,den))
        for k in range(1,len(c)): need(U[k]==U[0],'class: U'); need(pmul(E[k][0],E[0][1],'(V) class test: products')==pmul(E[0][0],E[k][1],'(V) class test: products'),'class: exponent')
        # common denominator: for each P index the largest power of 1/P that occurs in the class
        # first: atoms with equal leading fractions (cross-multiplied) are identified, fractions equal to 1 dropped; monomials added in d only
        by={}; rl=REL.get(tuple(v),{}); sy={}
        def symp(a):                                                # atom as polynomial in symbols {monomial: integer}
            if a not in sy:
                if a in rl:
                    r={}
                    for cc,m in rl[a]:
                        need(all(b not in rl for b,_ in m),'relation: not in base atoms'); z={}
                        for b,k in m:
                            x=canon(b)
                            if x is not None: z[x]=z.get(x,0)+k
                        z=tuple(sorted(z.items())); r[z]=r.get(z,0)+cc
                    # exact: N_a * prod D = P_a * sum
                    mxd={}; 
                    for cc,m in rl[a]:
                        q={}
                        for b,k in m: q[S['atoms'][b][1]]=q.get(S['atoms'][b][1],0)+k
                        for p,k in q.items(): mxd[p]=max(mxd.get(p,0),k)
                    R={}; Dn=one; tg='(V) relations: products'
                    for p,k in mxd.items(): Dn=pmul(Dn,ppow(LPc(p),k,one),tg)
                    for cc,m in rl[a]:
                        q={}; z={(0,)*(n+1):cc}
                        for b,k in m: q[S['atoms'][b][1]]=q.get(S['atoms'][b][1],0)+k; z=pmul(z,ppow(LA(b),k,one),tg)
                        for p,k in mxd.items(): z=pmul(z,ppow(LPc(p),k-q.get(p,0),one),tg)
                        R=padd(R,z)
                    need(pmul(LA(a),Dn,tg)==pmul(R,LPc(S['atoms'][a][1]),tg),'relation between atoms is false')
                    sy[a]={k:x for k,x in r.items() if x}
                else: x=canon(a); sy[a]={() if x is None else ((x,1),):1}
            return sy[a]
        def smulp(A,B):
            cnt('(V) symbol products',len(A)*len(B)); r={}
            for x,p in A.items():
                for y,q in B.items():
                    z=dict(x)
                    for b,k in y: z[b]=z.get(b,0)+k
                    z=tuple(sorted(z.items())); r[z]=r.get(z,0)+p*q
            return {k:x for k,x in r.items() if x}
        spw={}
        def spower(a,k):
            if (a,k) not in spw: spw[a,k]=symp(a) if k==1 else smulp(spower(a,k-1),symp(a))
            return spw[a,k]
        for i,l in zip(c,lo):
            for o,(cf,m) in zip(l,TT[i]['num']):
                if o!=0: continue
                z={():1}; q={}
                for a,k in m:
                    if a in rl: z=smulp(z,spower(a,k))
                    else:
                        x=canon(a)
                        if x is not None: q[x]=q.get(x,0)+k
                sg=TT[i]['sign']; cnt('(V) monomials before identification')
                for mz,cz in z.items():
                    qq=dict(q)
                    for b,k in mz: qq[b]=qq.get(b,0)+k
                    k_=tuple(sorted(qq.items())); w=by.setdefault(k_,[]); w+=[0]*(len(cf)-len(w)); cnt('(V) symbol monomials added')
                    for e,x in enumerate(cf): w[e]+=sg*cz*x
        mons=[(k_,w) for k_,w in sorted(by.items()) if any(w)]; cnt('(V) monomials left after identification',len(mons)); mx={}
        if not mons: cnt('(V) critical classes'); cnt('(V) classes closed by identification'); continue
        for m,_ in mons:
            q={}
            for a,k in m: q[S['atoms'][a][1]]=q.get(S['atoms'][a][1],0)+k
            for p,k in q.items():
                if LPc(p)!=one: mx[p]=max(mx.get(p,0),k)
        tot={}; raw=0; memo={}
        for m,cf in mons:
            key=m
            if key not in memo:
                q={}; w=one
                for a,k in m: q[S['atoms'][a][1]]=q.get(S['atoms'][a][1],0)+k; w=pmul(w,ppow(LA(a),k,one),'(V) sum: products')
                for p,k in mx.items(): w=pmul(w,ppow(LPc(p),k-q.get(p,0),one),'(V) sum: products')
                memo[key]=w
            w=pmul(memo[key],{(0,)*n+(e,):x for e,x in enumerate(cf) if x},'(V) sum: products'); raw+=len(w); tot=padd(tot,w); CNT['(V) largest intermediate sum']=max(CNT.get('(V) largest intermediate sum',0),len(tot))
        cnt('(V) critical classes'); CNT['(V) largest number of monomials added']=max(CNT.get('(V) largest number of monomials added',0),raw); cnt('(V) monomials added',raw)
        CNT['(V) largest total degree']=max(CNT.get('(V) largest total degree',0),max((sum(k[:-1]) for w in memo.values() for k in w),default=0))
        need(not tot,f'(V) fails on ray {v}: {len(tot)} monomials left')
    if crit: cnt('(V) critical rays')
def first_order_class(S,j,v,c,lo,mn,T,ordP,ordA,n):
    """class with lowest order -1. Leading and next coefficients of atoms, U's, exponent pieces are rational functions; equal ones (cross-multiplied) get one symbol. Sums are formed in the symbols, only the rest is cleared."""
    TT=S['terms']; one={(0,)*(n+1):1}; tag='(V) order -1: products'
    def two(p,vals,o): return [{tuple(m)+(0,):cf for (m,cf),x in zip(p,vals) if x==o+h} for h in (0,1)]
    memoP={}
    def SP(p):
        if p not in memoP: memoP[p]=two(S['P'][p],T[j][0][p],ordP[j][p])
        return memoP[p]
    SA=lambda a:two(S['atoms'][a][0],T[j][1][a],ordA[j][a]+ordP[j][S['atoms'][a][1]])
    U=[];E=[]
    for i in c:
        u=one
        for p in TT[i]['us']: u=pmul(u,SP(p)[0],tag)
        num,den={},one
        for a,b in TT[i]['ex']:
            if ordP[j][a]==ordP[j][b]: num=padd(pmul(num,SP(b)[0],tag),pmul(SP(a)[0],den,tag)); den=pmul(den,SP(b)[0],tag)
        U.append(u);E.append((num,den))
    for k in range(1,len(c)): need(U[k]==U[0],'class: U'); need(pmul(E[k][0],E[0][1],tag)==pmul(E[0][0],E[k][1],tag),'class: exponent')
    syms=[]                                                        # (numerator, factors of the denominator, expanded denominator)
    def sym(N,ps):
        if not N: return 0
        D=one
        for p in ps:
            if SP(p)[0]!=one: D=pmul(D,SP(p)[0],tag)
        if N==D: return None
        for q,(M,_,G) in enumerate(syms):
            if pmul(N,G,tag)==pmul(M,D,tag): return q+1
        syms.append((N,[p for p in ps if SP(p)[0]!=one],D)); return len(syms)
    quot1=lambda A,p:(padd(pmul(A[1],SP(p)[0],tag),pmul(A[0],SP(p)[1],tag),-1),[p,p])     # (A/P)_1
    ma={}
    def at(a):
        if a not in ma: A=SA(a); p=S['atoms'][a][1]; ma[a]=(sym(A[0],[p]),sym(*quot1(A,p)))
        return ma[a]
    tot=[{},{}]
    def put(l,mon,w):
        if 0 in mon: return
        q={}
        for x,k in mon.items():
            if x is not None and k: q[x]=k
        k_=tuple(sorted(q.items())); d_=tot[l].setdefault(k_,[]); d_+=[0]*(len(w)-len(d_))
        for e,x in enumerate(w): d_[e]+=x
        cnt('(V) order -1: symbol monomials formed')
    def times(m,*xs):
        r=dict(m)
        for x in xs: r[x]=r.get(x,0)+1
        return r
    for i,l in zip(c,lo):
        if min(l)>0: continue
        X=TT[i]; u1=[sym(SP(p)[1],[p]) for p in X['us']]; e1=[]
        for a,b in X['ex']:
            h=ordP[j][a]-ordP[j][b]
            if h==0: e1.append(sym(*quot1(SP(a),b)))
            elif h==1: e1.append(sym(SP(a)[0],[b]))
        for o,(cf,m) in zip(l,X['num']):
            if o>0: continue
            w=[2*X['sign']*x for x in cf]; A0={}                   # everything times 2 because of d/2
            for a,k in m: x=at(a)[0]; A0[x]=A0.get(x,0)+k
            if o==0: put(1,A0,w); continue
            put(0,A0,w)
            for a,k in m: B=dict(A0); B[at(a)[0]]-=1; put(1,times(B,at(a)[1]),[k*x for x in w])
            for x in u1: put(1,times(A0,x),[0]+[-y//2 for y in w])
            for x in e1: put(1,times(A0,x),[-y for y in w])
    # substitution a_i := b_i - b_k (listed per ray): an identity in b gives the identity in a. Denominators that become a monomial are divided out by exponents.
    sub=SUBST.get(tuple(v),[]); 
    def sb(p):
        for i,k in sub:
            r={}
            for m,cf in p.items():
                e=m[i]; b=1
                for h in range(e+1):                               # (b_i-b_k)^e
                    q=list(m); q[i]=e-h; q[k]+=h; q=tuple(q); r[q]=r.get(q,0)+cf*b*(-1)**h; b=b*(e-h)//(h+1)
            cnt(tag,len(p)); p={m:x for m,x in r.items() if x}
        return p
    PS={p:sb(SP(p)[0]) for x in syms for p in x[1]}; isM={p:len(q)==1 and next(iter(q.values()))==1 for p,q in PS.items()}; NS=[sb(x[0]) for x in syms]; pwN={}
    def NP(x,e):
        if (x,e) not in pwN: pwN[x,e]=NS[x-1] if e==1 else pmul(NP(x,e-1),NS[x-1],tag)
        return pwN[x,e]
    def shift(z,m,k): return {tuple(a-k*b for a,b in zip(q,m)):y for q,y in z.items()}
    for l in (0,1):
        mons=[(k,w) for k,w in sorted(tot[l].items()) if any(w)]; cnt('(V) order -1: symbol monomials left',len(mons)); mx={}; Q=[]
        for k,w in mons:
            q={}
            for x,e in k:
                for p in syms[x-1][1]: q[p]=q.get(p,0)+e
            Q.append(q)
            for p,e in q.items():
                if not isM[p]: mx[p]=max(mx.get(p,0),e)
        R={}
        for (k,w),q in zip(mons,Q):
            z=one
            for x,e in k: z=pmul(z,NP(x,e),tag)
            for p,e in q.items():
                if isM[p]: z=shift(z,next(iter(PS[p])),e)
            for p,e in mx.items():
                if e>q.get(p,0): z=pmul(z,ppow(PS[p],e-q.get(p,0),one),tag)
            z=pmul(z,{(0,)*n+(e,):x for e,x in enumerate(w) if x},tag); R=padd(R,z); CNT['(V) order -1: largest intermediate sum']=max(CNT.get('(V) order -1: largest intermediate sum',0),len(R))
        need(not R,f'(V) fails on ray {v} at order {l-1}: {len(R)} monomials left')
    CNT['(V) lowest order']=-1; cnt('(V) critical classes'); cnt('(V) classes of order<0')
def deep_class(S,j,v,c,lo,mn,T,ordP,ordA,n):
    """class with terms of order mn<0: all coefficients of orders mn..0 vanish. Series in tau, truncated at K=1-mn, lists of polynomials."""
    TT=S['terms']; K=1-mn; one={(0,)*(n+1):1}; tag='(V) order<0: products'
    def ser(p,vals,o,L):
        r=[{} for _ in range(L)]
        for (m,cf),x in zip(p,vals):
            if x-o<L: r[x-o][tuple(m)+(0,)]=cf
        return r
    SP=lambda p:ser(S['P'][p],T[j][0][p],ordP[j][p],K+1); SA=lambda a:ser(S['atoms'][a][0],T[j][1][a],ordA[j][a]+ordP[j][S['atoms'][a][1]],K)
    def smul(a,b,L=K):
        r=[{} for _ in range(L)]
        for i,x in enumerate(a):
            for k,y in enumerate(b):
                if x and y and i+k<L: r[i+k]=padd(r[i+k],pmul(x,y,tag))
        return r
    scal=lambda p,q:{k:q*x for k,x in p.items()}
    lead0=lambda p:SP(p)[0]
    # class test: equal lead of prod U and of the exponent
    U=[];E=[]
    for i in c:
        u=one
        for p in TT[i]['us']: u=pmul(u,lead0(p),tag)
        num,den={},one
        for a,b in TT[i]['ex']:
            if ordP[j][a]==ordP[j][b]: num=padd(pmul(num,lead0(b),tag),pmul(lead0(a),den,tag)); den=pmul(den,lead0(b),tag)
        U.append(u);E.append((num,den))
    for k in range(1,len(c)): need(U[k]==U[0],'class: U'); need(pmul(E[k][0],E[0][1],tag)==pmul(E[0][0],E[k][1],tag),'class: exponent')
    act=[(i,l) for i,l in zip(c,lo) if min(l)<=0]                  # terms that reach order <= 0
    # B: common multiple of the denominators of the logarithmic derivative ; B^k*G_{k-1} is a polynomial
    pw={}
    for i,l in act:
        q={}
        for p in TT[i]['us']: q[p]=1
        for a,b in TT[i]['ex']: q[b]=2
        for p,k in q.items():
            if lead0(p)!=one: pw[p]=max(pw.get(p,0),k)
    B=one
    for p,k in pw.items(): B=pmul(B,ppow(lead0(p),k,one),tag)
    red=lambda ps:_prod([ppow(lead0(p),k,one) for p,k in ps.items() if k],one,tag)
    dvar={(0,)*n+(1,):1}; tot=[{} for _ in range(K)]; mx={}
    dens=lambda m:_count((S['atoms'][a][1],k) for a,k in m)
    for i,l in act:
        for o,(cf,m) in zip(l,TT[i]['num']):
            if o<=0:
                for p,k in dens(m).items(): mx[p]=max(mx.get(p,0),k)
    fact=[1]
    for k in range(1,K+1): fact.append(fact[-1]*k)
    for i,l in act:
        X=TT[i]; L=1-min(l)
        # Gh[k] = 2^k B^k G_{k-1}, k=1..L-1 , G = d/dtau( -(d/2) log prod U - E )
        Gh=[None]+[{} for _ in range(1,L)]
        if L>1:
            cntU={}
            for p in X['us']: cntU[p]=cntU.get(p,0)+1
            for k in range(1,L):
                g={}
                for p,mult in cntU.items():                        # p_{k-1} of U'/U times U0^k : recursion c_k=(k*u_k*u0^{k-1}) - sum u_i u0^{i-1} c_{k-i}
                    u=SP(p); cc=[None]
                    for q in range(1,k+1):
                        z=scal(pmul(u[q],ppow(u[0],q-1,one),tag),q)
                        for w in range(1,q): z=padd(z,pmul(pmul(u[w],ppow(u[0],w-1,one),tag),cc[q-w],tag),-1)
                        cc.append(z)
                    r={q:e*k for q,e in pw.items()}; 
                    if p in r: r[p]-=k
                    g=padd(g,scal(pmul(pmul(cc[k],red(r),tag),dvar,tag),-mult*2**(k-1)))
                for a,b in X['ex']:                                # k*(a/b)_k with b0^{k+1} cleared
                    h=ordP[j][a]-ordP[j][b]
                    if h>k: continue
                    A=[{} for _ in range(h)]+SP(a); A=A[:k+1]; bb=SP(b); q_=[]      # q_[m]= (a/b)_m*b0^{m+1}
                    for q in range(k+1):
                        z=pmul(A[q],ppow(bb[0],q,one),tag) if A[q] else {}
                        for w in range(1,q+1):
                            if bb[w] and q_[q-w]: z=padd(z,pmul(pmul(bb[w],ppow(bb[0],w-1,one),tag),q_[q-w],tag),-1)
                        q_.append(z)
                    r={q:e*k for q,e in pw.items()}
                    if b in r: r[b]-=k+1
                    g=padd(g,scal(pmul(q_[k],red(r),tag),-k*2**k))
                Gh[k]=g
        Fh=[one]                                                   # Fh[k]=k!(2B)^k F_k
        for k in range(1,L):
            z={}
            for q in range(1,k+1): z=padd(z,scal(pmul(Gh[q],Fh[k-q],tag),fact[k-1]//fact[k-q]))
            Fh.append(z)
        memo={}; N=[{} for _ in range(K)]
        for o,(cf,m) in zip(l,X['num']):
            if o>0: continue
            LL=1-o; key=tuple(map(tuple,m))
            if key not in memo:
                w=[one]+[{}]*(LL-1)
                for a,k in m:
                    for _ in range(k): w=smul(w,SA(a)[:LL],LL)
                q=dens(m)
                for p,k in mx.items():
                    for _ in range(k-q.get(p,0)): w=smul(w,SP(p)[:LL],LL)
                memo[key]=w
            w=memo[key]; cd={(0,)*n+(e,):X['sign']*x for e,x in enumerate(cf) if x}
            for k in range(LL): N[o-mn+k]=padd(N[o-mn+k],pmul(w[k],cd,tag))
        # order mn+s : sum_k N[s-k] F_k ; clear with (K-1)!(2B)^{s}
        for s_ in range(K):
            for k in range(min(s_,L-1)+1):
                if N[s_-k] and Fh[k]:
                    w=scal(pmul(pmul(N[s_-k],Fh[k],tag),ppow(B,s_-k,one),tag),2**(s_-k)*(fact[K-1]//fact[k])); tot[s_]=padd(tot[s_],w); CNT['(V) order<0: largest intermediate sum']=max(CNT.get('(V) order<0: largest intermediate sum',0),len(tot[s_]))
    cnt('(V) critical classes'); cnt('(V) classes of order<0')
    for s_ in range(K): need(not tot[s_],f'(V) fails on ray {v} at order {mn+s_}: {len(tot[s_])} monomials left')
def _prod(l,one,tag):
    r=one
    for x in l: r=pmul(r,x,tag)
    return r
def _count(it):
    r={}
    for p,k in it: r[p]=r.get(p,0)+k
    return r
def check(J):
    CNT.clear(); S,C=J['S'],J['cert']; REL.clear(); REL.update({tuple(C['rays'][int(j)]):{int(a):[(c,m) for c,m in r] for a,r in x.items()} for j,x in C.get('rel',{}).items()}); SUBST.clear(); SUBST.update({tuple(C['rays'][int(j)]):x for j,x in C.get('subst',{}).items()}); n=len(S['nu']); R=C['rays']; check_wf(S,n); need(all(len(v)==n and any(v) for v in R),'rays'); T,oP,oA=order_table(S,R)
    seen=set(); check_tree(C['tree'],[],R,C['cones'],n,seen); need(len(C['cones'])==len(C['minm'])==len(C['groups']) and len(C['classes'])==len(R),'lengths')
    for t,m,g in zip(C['cones'],C['minm'],C['groups']):
        need(len(set(t))==len(t)>=n and len(m)==len(S['P']),'cone'); check_cone(S,t,m,T,oP); check_groups(S,t,g,C['classes'],oP)
    for j,v in enumerate(R): check_ray(S,j,v,C['classes'][j],T,oP,oA,n)
    a,b=C['delta']; p,q=C.get('radius',[1,4]); need(a>0 and b>0 and p>0 and q>0,'delta')   # |d-4|<=p/q ; delta=a/b ; delta*|v|_1 <= 1-|kappa|*(p/q)/2
    for j,v in enumerate(R):
        for X in S['terms']:
            if not flat(X,oP[j]): need(2*q*a*sum(map(abs,v))<=b*(2*q-p*abs(kappa(X,oP[j]))),'delta too large')
    CNT.update({'rays':len(R),'cones':len(C['cones']),'cones used by the tree':len(seen),'terms':len(S['terms']),'numerator monomials':sum(len(X['num']) for X in S['terms']),'monomials of P':sum(map(len,S['P'])),'delta':f'{a}/{b}'}); return True
def ints(x): return 1 if isinstance(x,int) else sum(map(ints,x.values() if isinstance(x,dict) else x)) if isinstance(x,(list,dict)) else 0
if __name__=='__main__':
    for fn in sys.argv[1:]:
        J=json.load(open(fn)); t=time.time()
        try: check(J); r='ACCEPTED'
        except Bad as e: r='REJECTED: '+str(e)
        print(fn,r,round(time.time()-t,2),'s'); print('   integers: data',ints(J['S']),'certificate',ints(J['cert']),{k:ints(v) for k,v in J['cert'].items()}); print('  ',CNT,flush=True)
