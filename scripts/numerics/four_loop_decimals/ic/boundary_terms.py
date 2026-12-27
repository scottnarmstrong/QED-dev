"""Series of the basis functions at L = 0 and L = infinity, for the boundary terms of the reduction."""
from l_convergence import *
import rational_fit as ent
VV=['E','F','N','Q','A']
def matL(P):
    """rational functions of L for d_L v = sum c_{v,x}(L) x, x in V+1,JK,JL"""
    r={}
    for v in VV:
        for x in VV+['1','JK','JL']:
            ys=[o.D['L',v].get(x,0) for o in P]
            if any(ys):
                n,d,g=ent.ratrec([o.L for o in P[:30]],ys[:30]); assert g<26,(v,x,g); r[v,x]=([int(c) for c in n.coeffs()],[int(c) for c in d.coeffs()])
    return r
def lau0(n,d,m):
    """Laurent at 0 of n/d : (val,[m coefs])"""
    vn=next(i for i,c in enumerate(n) if c); vd=next(i for i,c in enumerate(d) if c); n=n[vn:]+[0]*m; d=d[vd:]+[0]*m; i0=inv(d[0]); r=[]
    for k in range(m): r.append((n[k]-sum(d[j]*r[k-j] for j in range(1,k+1)))*i0%p)
    return vn-vd,r
def lauinf(n,d,m):
    v,r=lau0(n[::-1],d[::-1],m); return v+(len(d)-1)-(len(n)-1),r   # in x=1/L
def solve_series(R,K,kind,M=9):
    """returns S[comp][sector(1|JK)] = dict (k,j)->coef ; kind '0': L^k ; 'inf': L^-k l^j"""
    jmax=0 if kind=='0' else 2; comps=VV+['J']; R=dict(R)
    R['J','1']=([2],[0,4,1]); R['J','J']=([-2%p,p-1],[0,4,1])
    k0=0; out={}
    unk=[(c,k,j) for c in comps for k in range(k0,M+1) for j in range(jmax+1)]; ix={u:i for i,u in enumerate(unk)}; rows=[]
    m=M+4; ns=len(unk)
    # equation: v' - sum R x = 0 ; rhs sectors
    eq={}
    def add(c,k,j,col,x):
        eq.setdefault((c,k,j),{}); eq[c,k,j][col]=(eq[c,k,j].get(col,0)+x)%p
    for c in comps:
        for k in range(k0,M+1):
            for j in range(jmax+1):
                i=ix[c,k,j]
                if kind=='0': 
                    if k: add(c,k-1,0,i,k)
                else:
                    add(c,k+1,j,i,-k)
                    if j: add(c,k+1,j-1,i,j)
        for x in comps+['1','JK']:
            key=(c,'JL' if x=='J' and c!='J' else x)
            if key not in R: continue
            v,r=(lau0 if kind=='0' else lauinf)(*R[key],m+6)
            for t,co in enumerate(r):
                if not co: continue
                if x in ('1','JK'): add(c,v+t,0,'c'+x,-co)
                else:
                    for k in range(k0,M+1):
                        for j in range(jmax+1): add(c,v+t+k,j,ix[x,k,j],-co)
    # keep only equations not touched by the truncation
    lim={c:min([ (lau0 if kind=='0' else lauinf)(*R[key],1)[0] for key in R if key[0]==c and key[1] not in('1','JK')]) for c in comps}
    A=[]
    for (c,k,j),d in eq.items():
        if k<=M+min(lim[c],-1 if kind=='0' else 1): A.append(d)
    def fix(c,k,j,v1,vJ): A.append({ix[c,k,j]:1,'c1':-v1,'cJK':-vJ})
    if kind=='0':
        fix('E',0,0,0,h); fix('J',0,0,1,0)
        for c in 'NAF': fix(c,0,0,0,0)
    else:
        for c in comps:
            for j in range(jmax+1):
                if c!='F': fix(c,0,j,0,0)
        for j in (0,1,2):
            fix('E',1,j,int(j==1),0); fix('N',1,j,{0:-2*K,1:2*K,2:0}[j],0); fix('F',0,j,2*K*int(j==1),0); fix('J',1,j,2*int(j==1),0); fix('Q',1,j,0,0); fix('Q',2,j,0,h*int(j==0)); fix('A',1,j,{0:K,1:K,2:0}[j],-K*(K+4)*h*int(j==0))
    mat=nmod_mat(len(A),ns+2,[x%p for d in A for x in ([d.get(i,0) for i in range(ns)]+[d.get('c1',0),d.get('cJK',0)])],p); E,rk=mat.rref()
    piv=[];c=0;val={}
    for i in range(rk):
        while int(E[i,c])==0: c+=1
        assert c<ns,'inconsistent '+kind; piv.append(c)
        free=[int(E[i,q]) for q in range(c+1,ns)]; val[unk[c]]=None if any(free) else (-int(E[i,ns])%p,-int(E[i,ns+1])%p); c+=1
    S={c:{} for c in comps}
    for c in comps:
        for k in range(k0,M+1):
            if any(val.get((c,k,j)) is None for j in range(jmax+1)): break
            for j in range(jmax+1): S[c][k,j]=val[c,k,j]
        S[c]['K']=k if any(val.get((c,k,j)) is None for j in range(jmax+1)) else k+1
    return S
def expand(S,m,kind):
    """expansion of a form: {(power of L, j): (coef1, coefJK)} ; power ascending from the dominating side"""
    c,k,e=m; e=dict(e); big=60
    def mul(a,b,known_a,known_b):
        pass
    one={(0,0):(1,0)}; T=[]
    if c in VV: T.append(S[c])
    elif c=='1': T.append({(0,0):(1,0),'K':big})
    else: T.append({(0,0):(0,1),'K':big})
    T+=[S['J']]*k
    # (L+4)^m
    a=e.get('M',0); nt=12; ser=[1]
    for i in range(1,nt): ser.append(ser[-1]*(a-i+1)%p*inv(i)%p)
    if kind=='0': TM={(i,0):(ser[i]*pow(4,a-i,p)%p if a-i>=0 else ser[i]*pow(inv(4),i-a,p)%p,0) for i in range(nt)}; TM['K']=nt; sh=e.get('L',0)
    else: TM={(i,0):(ser[i]*pow(4,i,p)%p,0) for i in range(nt)}; TM['K']=nt; sh=-(e.get('L',0)+a)
    T.append(TM); r={(0,0):(1,0)}; Kn=big
    for t in T:
        n={}
        va=min(x[0] for x in r); vb=min((x[0] for x in t if x!='K' and t[x]!=(0,0)),default=0)
        for (i,j),(x,y) in r.items():
            for u,w in t.items():
                if u=='K' or w==(0,0): continue
                q=n.get((i+u[0],j+u[1]),(0,0)); n[i+u[0],j+u[1]]=((q[0]+x*w[0])%p,(q[1]+x*w[1]+y*w[0])%p)
        Kn=min(Kn+vb,t['K']+va); r={x:v for x,v in n.items() if x[0]<Kn}
        if not r: return {},Kn+sh
    return {(i+sh,j):v for (i,j),v in r.items() if v!=(0,0)},Kn+sh
def bdrow(S0,Si,m):
    """value [inf]-[0] and divergent coefficients"""
    div={}; val=[0,0]
    for S,kind,sg in ((S0,'0',-1),(Si,'inf',1)):
        x,Kn=expand(S,m,kind); assert Kn>0,('need more terms',m,kind,Kn)
        for (i,j),v in x.items():
            if i==0 and j==0: val[0]+=sg*v[0]; val[1]+=sg*v[1]
            elif i<0 or i==0:
                for s in (0,1):
                    if v[s]: div[kind,i,j,s]=v[s]
    return div,[x%p for x in val]
