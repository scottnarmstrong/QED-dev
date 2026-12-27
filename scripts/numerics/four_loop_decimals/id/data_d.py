"""As data_d4.py, in the dimension d: the data of the subtraction terms for the check in
QED/FourLoop/SetOneD/Num/InnerCheck.lean. Every identity is checked here before it is used."""
import re,itertools
from words import TB,CL
from terms import T
from weights import code,weight
import traces
from functools import lru_cache
import flint
NV=['a','b','e0','e1','e2','e3','e4','e5','y','d']; ctx=flint.fmpz_mpoly_ctx.get(NV,'lex'); X=dict(zip(NV,ctx.gens())); a,b=X['a'],X['b']; al=[X[f'e{i}'] for i in range(6)]; ONE=ctx.constant(1); ONE_=set(); ZERO=ctx.constant(0); d_=X['d']
def poly(p): return ctx.from_dict({tuple(m)+(0,)*(10-len(m)):c for m,c in p}) if p else ZERO
def matinfo(w,t,V):
    """adjugate, determinant, covariances (times det), means (times det), rate (times det) for the word without first leg; three loop momenta, parameter 1 for missing photons"""
    W=(0,)+w; m=len(W); ph=sorted({c for c in w if c in (1,2)}); n=len(ph)
    row=[[1]+[int(W[:i+1].count(c)==1) for c in ph] for i in range(m)]; ext=[int(W[:i+1].count(0)==1) for i in range(m)]; N=n+1
    A=[[sum((V[k]*row[k][i]*row[k][j] for k in range(m)),ZERO)+(t[i-1] if i==j and i else ZERO) for j in range(N)] for i in range(N)]
    if N==1: det=A[0][0]; adj=[[ONE]]
    else: det=A[0][0]*A[1][1]-A[0][1]*A[1][0]; adj=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    h=[sum((V[k]*ext[k]*row[k][i] for k in range(m)),ZERO) for i in range(N)]; s=[sum((adj[i][j]*h[j] for j in range(N)),ZERO) for i in range(N)]
    cov=[[sum((adj[i][j]*p[i]*q[j] for i in range(N) for j in range(N)),ZERO) for q in row] for p in row]; mean=[det*e-sum((s[i]*p[i] for i in range(N)),ZERO) for e,p in zip(ext,row)]
    rad=sum((V[k]*ext[k] for k in range(m)),ZERO)*det-sum((x*z for x,z in zip(h,s)),ZERO)
    return det,cov,mean,rad
def div(p,q):
    d,r=divmod(p,q); return d if r==0 else None
class L:  # polynomials in the letters: dict monomial(sorted tuple)->int
    pass
def ladd(p,q,c=1):
    r=dict(p)
    for m,v in q.items():
        r[m]=r.get(m,0)+c*v
        if not r[m]: del r[m]
    return r
def lmul(p,q):
    r={}
    for m,v in p.items():
        for n,w in q.items():
            k=tuple(sorted(m+n)); r[k]=r.get(k,0)+v*w
    return {k:v for k,v in r.items() if v}
def dp(*c):
    """polynomial in d, lowest coefficient first, in the letters"""
    return {(2,)*i:v for i,v in enumerate(c) if v}
def lprod(*ps):
    r={():1}
    for p in ps: r=lmul(r,p)
    return r
@lru_cache(None)
def trw(w): return list(zip(traces.word(w[1:]),traces.below(len(w))))
def tab(s):
    m=re.match(r'cutTable (\d) \((.*)\)$',s)
    if m: return [z for c,P in tab(m[2]) for z in (([-v for v in c],P),([-v for v in c],P+[(int(m[1]),)*2]))]
    w=tuple(code[k] for k in re.findall(r"a'|e|x",s[s.index('['):])); return [(c,list(P)) for c,P in trw((0,)+w)]
def lscale(c,p,mon=()): return {tuple(sorted(m+mon)):c*v for m,v in p.items()}
def lsum(ps):
    r={}
    for p in ps: r=ladd(r,p)
    return r
def wickL(pairs,cov,mean):
    """coefficients 8*pairCoeff in the letters; cov = twice the covariance"""
    n=len(pairs); lab=[x for p in pairs for x in p]; res=[{} for _ in range(4)]
    def rec(free,con,v,h):
        if not v: return
        if not free:
            seen=set(); cyc=0; k=0
            for s in range(2*n):
                if s in seen: continue
                comp=set(); st=[s]
                while st:
                    b=st.pop()
                    if b in comp: continue
                    comp.add(b); st.append(b^1)
                    if b in con: st.append(con[b])
                seen|=comp
                if all(b in con for b in comp): cyc+=1
                else: k+=1
            assert 8%2**h==0; res[k]=ladd(res[k],lscale(1,v,(2,)*cyc),8//2**h); return
        a=free[0]; rec(free[1:],con,lmul(v,mean[lab[a]]),h)
        for b in free[1:]:
            c=dict(con); c[a]=b; c[b]=a; rec([x for x in free[1:] if x!=b],c,lmul(v,cov[lab[a]][lab[b]]),h+1)
    rec(list(range(2*n)),{},{():1},0); return res
def secondL(q):
    R,Z=(0,),(1,)
    return lsum([lscale(1,q[0],R*2),lscale(1,q[1],R*2+Z),lscale(-2,q[1],R),lscale(1,q[2],R*2+Z*2),lscale(-4,q[2],R+Z),lscale(2,q[2]),lscale(1,q[3],R*2+Z*3),lscale(-6,q[3],R+Z*2),lscale(6,q[3],Z)])
def split_sums(ps):
    """argument strings of the block functions"""
def term(w,i):
    """data for term i+1 of table w"""
    E,ps=T[w][i]; Po,A,TT=TB[w]; u,ex,num=TT[i if w in ONE_ else i+1]; env=dict(a=a,b=b,al=al)
    letters=[None,(X['y']**2,0,0),(d_,0,0)]; loops=[]; Uo=None
    sums=lambda ln:[tuple(int(c) for c in re.findall(r'α (\d)',s)) for s in ln.split(',')]
    outl=set(k for q in sums(ps[0][4]) for k in q); blk=[k for k in range(6) if k not in outl]
    names=lambda s:re.findall(r'\b(\w+(?:Weight|Wave|Mark|Vertex))\b',s)
    first=ps[0][0]; fn=names(first)
    # block determinant and block letters
    two=[f for f in fn if f[:7] in('crossed','nestedW','endVert','midVert','outerVe') or f=='innerVertex']
    def args(s): return s
    B={}  # block letters: name -> index
    def newletter(p,ii,oo): letters.append((p,ii,oo)); return len(letters)-1
    if not two:
        fac=[]  # (photon, sum)
        if fn and fn[0] in('innerMark','selfVertex'):
            m=re.match(r'\w+ a b (\([^)]*\)|α \d) (\([^)]*\)|α \d)$',first); ww,yy=[sum((al[int(c)] for c in re.findall(r'α (\d)',s)),ZERO) for s in m.groups()]; fac=[(b,yy),(a,ww)]
        else:
            for m in re.finditer(r'(\w+)(?:Weight) ([ab]) (\([^)]*\))',first): fac.append((dict(a=a,b=b)[m[2]],sum((al[int(c)] for c in re.findall(r'α (\d)',m[3])),ZERO)))
        D=ONE
        for t,x in fac: D*=t+x
        r=[];ta=[]
        for k,(t,x) in enumerate(fac): o=div(D,t+x); r.append(newletter(o,1,0)); ta.append(newletter(t*o,1,0))
        lw=lambda kind,k:{'mark':ladd(dp(0,-2),lmul(dp(-4,2),{(ta[k],):1})),'wave':lmul(dp(-4,2),{(ta[k],):1}),'vertex':lmul(dp(4,-4,1),{(r[k],):1}),'inside':lmul(dp(0,0,1),{(r[k],):1})}[kind]  # twice the weight
        def omega(s):
            f=names(s)
            if not f: return {():4}
            if f[0][:5]=='inner': wv=lmul(lprod({():-2},dp(4,-4,1),dp(2,1)),{(ta[0],ta[1],r[1]):1})
            if f[0]=='innerMark': return ladd(wv,lprod({():-2},dp(0,0,1),{(r[1],):1},ladd(dp(0,1),lmul(dp(4,-2),{(ta[0],):1}))))
            if f[0]=='innerWave': return wv
            if f[0]=='selfVertex': return lprod({():-1},dp(-2,1),dp(4,-4,1),dp(2,1),{(ta[0],r[1],r[1]):1})
            p={():4}; n=0
            for k,m in enumerate(re.finditer(r'(\w+)Weight ([ab]) (\([^)]*\))',s)): p=lmul(p,lw(m[1],k)); n+=1
            assert all(v%2**n==0 for v in p.values()); p={q:v//2**n for q,v in p.items()}
            return p
        def block(P):
            """P/D in the block letters"""
            for ch in itertools.product((0,1,2),repeat=len(fac)):
                q=ONE; mon=()
                for (t,x),c,k in zip(fac,ch,range(9)): q*=(t+x,ONE,t)[c]; mon+=((),(r[k],),(ta[k],))[c]
                d=div(P,q)
                if d is not None and d.total_degree()<=0: return {tuple(sorted(mon)):int(d.leading_coefficient())}
            return None
        zero=None
    else:
        s=first; m=re.match(r"\w+ ([ab]) ([ab]) (.*)$",s); pa,pb=m[1],m[2]; ar=re.findall(r'\(?α \d(?: \+ α \d)*\)?',m[3]); m0=m[3]; xs=[tuple(int(c) for c in re.findall(r'α (\d)',q)) for q in ar]; xv=[sum((al[c] for c in q),ZERO) for q in xs]
        ta_,tb_=dict(a=a,b=b)[pa],dict(a=a,b=b)[pb]
        if two[0][:7] in('crossed','endVert','midVert'): D=(ta_+xv[0]+xv[1])*(tb_+xv[1]+xv[2])-xv[1]**2; form=lambda A,B_,x:lsum([lmul(lsum([A,x[0],x[1]]),lsum([B_,x[1],x[2]])),lscale(-1,lmul(x[1],x[1]))])
        elif two[0]=='nestedWeight': D=(ta_+xv[0]+xv[1]+xv[2])*(tb_+xv[1])-xv[1]**2; form=lambda A,B_,x:lsum([lmul(lsum([A]+x),lsum([B_,x[1]])),lscale(-1,lmul(x[1],x[1]))])
        else: D=(ta_+xv[0]+xv[1])*(tb_+xv[1])-xv[1]**2; form=lambda A,B_,x:lsum([lmul(lsum([A]+x),lsum([B_,x[1]])),lscale(-1,lmul(x[1],x[1]))])
        q=newletter(ONE,1,0); la,lb=newletter(a,0,0),newletter(b,0,0); lx=[newletter(v,0,0) for v in xv]; g=lambda k:{(k,):1}
        A_,B_=dict(a=g(la),b=g(lb))[pa],dict(a=g(la),b=g(lb))[pb]; XX=[g(k) for k in lx]; det=form(A_,B_,XX)
        zero=ladd(lmul(det,g(q)),{():-1})
        rep={0:la,1:lb,9:2}; rep.update({2+x[0]:k for x,k in zip(xs,lx)})
        def raw(P):
            r_={}
            for mm,c in P.to_dict().items():
                if all(e==0 or v in rep for v,e in enumerate(mm)): k=tuple(sorted(sum(((rep[v],)*e for v,e in enumerate(mm) if e),()))); r_[k]=int(c)
            return r_
        def block(P):
            if any(e and v not in rep and (v-2) not in blk for mm in P.to_dict() for v,e in enumerate(mm)): return None
            d=div(P,D)
            if d is not None and d.total_degree()<=0: return {():int(d.leading_coefficient())}
            return lscale(1,raw(P),(q,))
        def omega(s): return None
    wf=[]
    for wt,word,tb,ph,ln in ps:
        W=tuple(code[k] for k in re.findall(r"a'|e|x",word)); V=[sum((al[k] for k in q),ZERO) for q in sums(ln)]; t=[] if ph is None else [X[ph]]
        det,cov,mean,rad=matinfo(W,t,V)
        if Uo is None: Uo=det; letters[0]=(rad,0,1)
        assert det==Uo and rad==letters[0][0]
        def let(p):
            if p==0: return {}
            for k,(n,ii,oo) in enumerate(letters):
                if k and ii==0 and oo==1:
                    if n==p: return {(k,):1}
                    if n==-p: return {(k,):-1}
            return {(newletter(p,0,1),):1}
        c_=[[let(x) for x in r_] for r_ in cov]; m_=[let(x) for x in mean]
        full=eval_full(wt,env,D); om=omega(wt); deg=max(sum(letters[z][1] for z in m) for m in (om or {():1}))
        if om is None:  # weight: full = W D^4 = c1 D + c2 with c2/D^4 ; use W D^2 = f1*q + f2*q^2
            om=omega2(wt,full,D,raw,q,xv,ta_,tb_); deg=2
        loops.append(dict(word=word,tb=tb,ph=ph,ln=sums(ln),cov=c_,mean=m_,om=om,full=div(full,D**(2-deg)) if deg<=2 else full*D**(deg-2),deg=deg,W=W))
    # atoms
    used=sorted({x for cf,m in num for x,k in m}); at={}; yi=[k for k,(n,d) in enumerate(A) if poly(n)==X['y'] and poly(Po[d])==1][0]
    for x in used:
        if x==yi: continue
        N,P=poly(A[x][0]),poly(Po[A[x][1]]); M=div(N*D*Uo,P); assert M is not None,(w,i,x)
        d=div(M,Uo); r_=block(d) if d is not None else None
        if r_ is None:
            for k,(n,ii,oo) in enumerate(letters):
                if ii==0 and oo==1:
                    d=div(M,n); r_=block(d) if d is not None else None
                    if r_ is not None: r_=lscale(1,r_,(k,)); break
        assert r_ is not None,(w,i,x,N,P); at[x]=r_
    lhs={}
    for cf,m in num:
        p=lscale(4,dp(*cf))
        for x,k in m:
            if x==yi: assert k%2==0; p=lscale(1,p,(1,)*(k//2))
            else:
                for _ in range(k): p=lmul(p,at[x])
        lhs=ladd(lhs,p)
    rhs={}
    for l in loops: rhs=ladd(rhs,lmul(l['om'],lsum(lmul(dp(*c),secondL(wickL(P,l['cov'],l['mean']))) for c,P in tab(l['tb']))))
    diff=ladd(lhs,rhs,-1); H=None
    if diff:
        assert zero,(w,i,'difference without relation',len(diff))
        # divide by zero = det*q - 1: in powers of q
        byq={}
        for m,c in diff.items(): k=m.count(q); byq.setdefault(k,{})[tuple(z for z in m if z!=q)]=c
        H={}; cur={}  # diff = H*(det q-1): h_k: -h_k + det h_{k-1} = d_k
        for k in range(0,max(byq)+1): cur=ladd(lmul(cur,det),byq.get(k,{}),-1); H=ladd(H,lscale(1,cur,(q,)*k))
        assert not cur,(w,i,'division'); assert not ladd(diff,lmul(H,zero),-1)
    mx=max(len(m) for m in list(lhs)+list(rhs)+(list(lmul(H,zero)) if H else []))
    return dict(two=(two[0],pa,pb,[m0] if '![' in m0 else re.findall(r'\([^)]*\)',m0)) if two else None,D=D,U=Uo,letters=letters,atoms=at,y=yi,E=E,loops=loops,zeros=[(zero,H)] if H else [],size=(len(num),len(lhs),len(rhs),len(H or {}),mx,len(letters)))
def eval_full(wt,env,D):
    """4 D^2 times the rational part of the weight, a polynomial"""
    class F:
        def __init__(s,n,d=ONE): s.n,s.d=n,d
        def __add__(s,o): o=o if isinstance(o,F) else F(ONE*o); return F(s.n*o.d+o.n*s.d,s.d*o.d)
        __radd__=__add__
        def __neg__(s): return F(-s.n,s.d)
        def __sub__(s,o): return s+(-o if isinstance(o,F) else F(-ONE*o))
        def __rsub__(s,o): return (-s)+o
        def __mul__(s,o): o=o if isinstance(o,F) else F(ONE*o); return F(s.n*o.n,s.d*o.d)
        __rmul__=__mul__
        def __truediv__(s,o): o=o if isinstance(o,F) else F(ONE*o); return F(s.n*o.d,s.d*o.n)
        def __rtruediv__(s,o): return F(ONE*o)/s
        def __pow__(s,k): return F(s.n**k,s.d**k)
    d=F(d_); cD=lambda a,b,x:(a+x[0]+x[1])*(b+x[1]+x[2])-x[1]*x[1]; nD=lambda a,b,w,y:(a+w+y)*(b+y)-y*y
    cW=lambda a,b,x:-(d-2)*((d-2)**2*(a*a*(x[1]+x[2])+b*b*(x[0]+x[1])+(a+b)*(x[0]*x[1]+x[0]*x[2]+x[1]*x[2])+a*b*(a+b+x[0]+x[2]))+(d*d-10*d+8)*(a*b*x[1])+d*(d+2)*(x[0]*x[1]*x[2]))/(2*cD(a,b,x)**2)
    nW=lambda a,b,x:(d-2)**2*(d+2)*(a*b*(b+x[1]))/(2*nD(a,b,x[0]+x[2],x[1])**2)
    sW=lambda a,b,w,y:-(d-2)**2*(d+2)*(a*b)/(2*(a+w)**2*(b+y))
    if wt=='1': return 4*D**2
    G=dict(insideWeight=lambda t,x:d*d/(2*(t+x)),markWeight=lambda t,x:-d+(d-2)*t/(t+x),waveWeight=lambda t,x:(d-2)*t/(t+x),vertexWeight=lambda t,x:(d-2)**2/(2*(t+x)),
     crossedWave=cW,nestedWave=nW,innerWave=sW,
     crossedWeight=lambda a,b,x:d*((d-2)**2*(a+b+x[0]+x[2])+(d*d-6*d+4)*x[1])/(2*cD(a,b,x))+cW(a,b,x),
     nestedWeight=lambda a,b,x:d*d*((4-d)*b+d*x[1])/(2*nD(a,b,x[0]+x[2],x[1]))+nW(a,b,x),
     innerMark=lambda a,b,w,y:-d*d*((4-d)*b+d*y)/(2*(a+w)*(b+y))+sW(a,b,w,y),
     endVertex=lambda a,b,x:-(d-2)*((d-2)**3*(a*b+a*(x[1]+x[2])+b*x[0]+x[0]*x[1]+x[0]*x[2])-2*(d*d-10*d+8)*(x[1]*(b+x[2])))/(4*cD(a,b,x)**2),
     midVertex=lambda a,b,x:-(d-2)*((d**3-12*d*d+28*d-16)*(x[1]*(a+b+x[0]+x[2]))-(6*d*d-36*d+32)*((a+x[0])*(b+x[2])))/(4*cD(a,b,x)**2),
     outerVertex=lambda a,b,w,y:(d-2)**3*(d+2)*(b*(b+y))/(4*nD(a,b,w,y)**2),
     innerVertex=lambda a,b,w,y:-(d-2)**2*((d-2)**2*(a*b+(a+b)*y+b*w+w*y)+d*(d+2)*b*b)/(4*nD(a,b,w,y)**2),
     selfVertex=lambda a,b,w,y:-(d-2)**3*(d+2)*b/(4*(a+w)**2*(b+y)))
    v=eval(weight(wt),G,dict(a=F(a),b=F(b),al=[F(z) for z in al])); r=div(4*v.n*D**2,v.d); assert r is not None,wt; return r
def omega2(wt,full,D,raw,q,xv,ta_,tb_):
    """full = f1*D + f2, the weight is f1 q + f2 q^2"""
    f=wt.split()[0]; lin={'crossedWeight':2*d_*((d_-2)**2*(ta_+tb_+xv[0]+xv[2 if len(xv)>2 else 0])+(d_**2-6*d_+4)*xv[1]),'nestedWeight':2*d_**2*((4-d_)*tb_+d_*xv[1])}.get(f,ZERO)
    f2=full-lin*D; return ladd(lscale(1,raw(lin),(q,)),lscale(1,raw(f2),(q,q)))
