"""ends_search.py LIST.ix OUT.json [NPROC] [ids ...]: which of the general theorems of QED/FourLoop/Ends cover the functions of a list at both ends?
LIST: lines "id lines host mask kind dots powers name conv" (kind 0: no numerator, C: v.w, Q: (v.w)^2; conv 1: finite at t = 0).
For each function the forms that Lean proves are tried, in this order; the linear program only proposes, the check is in integers over all sets of lines (the same conditions as Cert.ok).
 t = 0:  A      labOk with rate 1/4 (exists_shell_rate)          for conv = 1, at most one numerator v.w
         A<a>   the same theorem with a smaller rate
         B<b>   edgeOk, growth t^-b (exists_edge_rate)           for conv = 0, no numerator
 t = oo: const  shiftOk (exists_const_of_shift)                  no p after a shift, no numerator
         plain  farPlain, rate k - b (far_rate)                  no numerator
         num    farNum with constants a, b (0,0 = the row form of set 3)
         prod   farProd, v = c times a line without p
         grow   farGrow, growth t^g (far_grow_rate)
"none" = no form of the library fits; "paper" = the bound exists by the same linear program with several numerators, but there is no Lean theorem for it."""
import sys,json,itertools,math,os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import numpy as np, multiprocessing as mp
from fractions import Fraction as Fr
from scipy.optimize import linprog
sys.path.insert(0,((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/pilot3/src'))
from numbound import readmap,parse
HOSTS=os.environ.get('HOSTS',((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/pilot3/set3/w/hosts.map')); HS,L=readmap(HOSTS); N=11; M=np.arange(1<<N)
BIT=np.array([[m>>a&1 for a in range(N)] for m in range(1<<N)],dtype=np.int64)          # masks x lines
def line(f,a): v,p=HS[f].lines[a][:2]; return tuple(v)+(p,)
_R={}
def ranks(f):
    if f not in _R:
        u=np.array([line(f,a)[:L] for a in range(N)],float); _R[f]=np.linalg.matrix_rank(BIT[:,:,None]*u[None]).astype(np.int64)
    return _R[f]
def rk(vs):
    m=[list(map(Fr,v)) for v in vs]; r=0
    for c in range(len(m[0]) if m else 0):
        p=next((i for i in range(r,len(m)) if m[i][c]),None)
        if p is None: continue
        m[r],m[p]=m[p],m[r]
        for i in range(r+1,len(m)):
            if m[i][c]: q=m[i][c]/m[r][c]; m[i]=[x-q*y for x,y in zip(m[i],m[r])]
        r+=1
    return r
def solve(vs,v):
    """coefficients of v in the independent vectors vs, or None"""
    n=len(vs); m=[[Fr(vs[c][r]) for c in range(n)]+[Fr(v[r])] for r in range(len(v))]; k=0
    for c in range(n):
        p=next((r for r in range(k,len(m)) if m[r][c]),None)
        if p is None: return None
        m[k],m[p]=m[p],m[k]; q=m[k][c]; m[k]=[x/q for x in m[k]]
        for r in range(len(m)):
            if r!=k and m[r][c]: g=m[r][c]; m[r]=[x-g*y for x,y in zip(m[r],m[k])]
        k+=1
    return None if any(m[r][n] for r in range(n,len(m))) else [m[r][n] for r in range(n)]
_C={}
def circ(f,on,v,ext):
    """circuits: minimal sets of lines that represent v with nonzero integer coefficients; ext: with the part of p. Entries [lines, coefficients, part of p]"""
    key=(f,on,tuple(v),ext)
    if key not in _C:
        out=[]; d=L+1 if ext else L
        for r in range(1,d+1):
            for c in itertools.combinations(on,r):
                x=solve([line(f,a)[:d] for a in c],v[:d])
                if x is None or not all(x): continue
                if any(y.denominator!=1 for y in x): out.append((c,None,None)); continue
                out.append((c,[int(y) for y in x],sum(int(y)*line(f,a)[L] for y,a in zip(x,c))))
        _C[key]=[o for o in out if o[1] is not None]
    return _C[key]
class Fn:
    def __init__(s,t):
        s.id,s.f,s.kind,s.conv=int(t[0]),int(t[2]),t[4],int(t[8]); nu=[int(x) for x in t[6].split(',')]; assert not any(nu[N:]),t
        s.nu=np.array(nu[:N]); s.on=tuple(a for a in range(N) if nu[a]>0); s.key='%d:%s'%(s.f,'.'.join(map(str,nu[:N])))
        s.fac=[parse(x,L) for x in t[7].split('.')] if s.kind!='0' else []; s.pw={'0':0,'C':1,'Q':2}[s.kind]
        if s.fac: s.key+=''.join('/'+'.'.join(map(str,v)) for v in s.fac*s.pw)
        s.el=np.array([1 if line(s.f,a)[L] else 0 for a in range(N)]); s.w8=np.where(s.el==1,1,2); on=np.zeros(N,int); on[list(s.on)]=1; s.onv=on; s.om=int((on<<np.arange(N)).sum())
        s.sub=(M&~s.om)==0; s.sub[0]=False; s.R=ranks(s.f); s.phot=(BIT*(s.el*on)[None]).sum(1)==0
        s.lo=(BIT*s.nu).sum(1)-2*(L-s.R[s.om&~M]); s.hi=4*s.R-(BIT*(s.nu*s.w8)).sum(1)
    def met(s,c):
        """for all sets S: 1 if the circuit meets S; smallest lowering of 2 photons + electrons"""
        z=BIT[:,list(c)]; return (z.sum(1)>0).astype(np.int64),(z*s.w8[list(c)][None]).min(1)
def check(F,far,up,D,low):
    a=F.lo*D; b=F.hi*D-(int(up*D)*(~F.phot) if not far else 0)
    for c,w in low: x,y=F.met(c); a=a-w*x; b=b+w*y
    m=a[F.sub].min(); q=F.sub&F.phot if far else F.sub; return int(min(m,b[q].min())) if q.any() else int(m)
def program(F,far,up,gr):
    """gr: [(total weight, circuits)]; the largest smallest slack and the weights"""
    idx=[(q,c) for q,(_,cs) in enumerate(gr) for c in cs]; n=len(idx)
    if any(not cs and tot>0 for tot,cs in gr): return None
    if not n: return (0,[]) if check(F,far,up,1024,[])>0 else None
    X=[F.met(c[0]) for q,c in idx]; A=np.array([x for x,y in X]).T; B=-np.array([y for x,y in X]).T; q=F.sub&F.phot if far else F.sub
    r=np.concatenate([np.c_[A,F.lo][F.sub],np.c_[B,F.hi-(float(up)*(~F.phot) if not far else 0)][q]]).astype(float); r=np.unique(r,axis=0)
    s=linprog([0.]*n+[-1.],A_ub=np.c_[r[:,:n],np.ones(len(r))],b_ub=r[:,n],A_eq=[[float(q0==g) for q0,c in idx]+[0.] for g in range(len(gr))],b_eq=[float(t) for t,_ in gr],bounds=[(0,None)]*n+[(None,1)],method='highs')
    return (-s.fun,[[(j,s.x[j]) for j in range(n) if idx[j][0]==g and s.x[j]>1e-9] for g in range(len(gr))],idx) if s.status==0 and -s.fun>1e-7 else None
def cert(F,far,up,gr,Ds=(4,16,32,48,64,96,128,192,256,384,768,1536,3072)):
    """exact weights or None: (D, slack, [[(circuit, weight)..]..])"""
    p=program(F,far,up,gr)
    if p is None: return None
    if not any(cs for _,cs in gr): D=16; return D,check(F,far,Fr(up),D,[]),[[] for _ in gr]
    for D in Ds:
        if (Fr(up)*D).denominator!=1 or any((Fr(t)*D).denominator!=1 for t,_ in gr): continue
        g=[]
        for (tot,cs),ws in zip(gr,p[1]):
            a=[[p[2][j][1],round(x*D)] for j,x in ws]; d=int(Fr(tot)*D)-sum(y for _,y in a)
            if a: j=max(range(len(a)),key=lambda j:a[j][1]); a[j][1]+=d
            elif d: a=None
            if a is None or any(y<0 for _,y in a): g=None; break
            g.append([x for x in a if x[1]>0])
        if g is None: continue
        m=check(F,far,Fr(up),D,[(c[0],y) for x in g for c,y in x])
        if m>0: return D,m,[[[list(c[0]),c[1],c[2],y] for c,y in x] for x in g]
    return ('float',round(p[0],5),None)      # the program has a solution, no small denominator
def joint(F,gr,checks,Ds=(16,32,48,64,96,128,192,256,384,768,1536,3072)):
    """one choice of weights for the groups gr = [(total weight, circuits)] that passes several checks at infinity, each with some of the groups: (D, slack, circuits of the groups) or None"""
    idx=[(q,c) for q,(_,cs) in enumerate(gr) for c in cs]; n=len(idx); X=[F.met(c[0]) for q,c in idx]; q=F.sub&F.phot; rows=[]
    if any(not cs for _,cs in gr): return None
    for ch in checks:
        m=np.array([float(g in ch) for g,_ in idx]); A=np.array([x for x,y in X]).T*m; B=-np.array([y for x,y in X]).T*m; rows+=[np.c_[A,F.lo][F.sub],np.c_[B,F.hi][q]]
    r=np.unique(np.concatenate(rows).astype(float),axis=0)
    s=linprog([0.]*n+[-1.],A_ub=np.c_[r[:,:n],np.ones(len(r))],b_ub=r[:,n],A_eq=[[float(q0==g) for q0,c in idx]+[0.] for g in range(len(gr))],b_eq=[float(t) for t,_ in gr],bounds=[(0,None)]*n+[(None,1)],method='highs')
    if s.status or -s.fun<1e-7: return None
    for D in Ds:
        if any((Fr(t)*D).denominator!=1 for t,_ in gr): continue
        g=[]
        for k,(tot,cs) in enumerate(gr):
            a=[[idx[j][1],round(s.x[j]*D)] for j in range(n) if idx[j][0]==k]; j=max(range(len(a)),key=lambda j:a[j][1]); a[j][1]+=int(Fr(tot)*D)-sum(y for _,y in a); g.append([x for x in a if x[1]])
        if any(y<0 for x in g for _,y in x): continue
        m=min(check(F,True,Fr(0),D,[(c[0],y) for k in ch for c,y in g[k]]) for ch in checks)
        if m>0: return D,m,[[[list(c[0]),c[1],c[2],y] for c,y in x] for x in g]
h=Fr(1,2)
def free(F):
    """a shift c of the loop momenta that removes p from all lines"""
    A=[line(F.f,a) for a in F.on]
    for c in itertools.product((0,-1,1,-2,2),repeat=L):
        if all(sum(x*y for x,y in zip(c,v))+v[L]==0 for v in A): return list(c)
def growth(F):
    """k: F = O(|z|^-k log) at infinity, power counting"""
    a=0; vec=[line(F.f,x) for x in F.on]; p=(0,)*L+(1,); seen=set(); w=8-int(F.nu.sum())+F.pw
    for r in range(1,L+1):
        for c in itertools.combinations(F.on,r):
            vs=[line(F.f,x) for x in c]
            if rk(vs)<r or rk(vs+[p])==r: continue
            S=tuple(x for x in F.on if rk(vs+[line(F.f,x)])==r)
            if S in seen: continue
            seen.add(S); g=int(sum(F.nu[x] for x in S))-2*r-.5*F.pw*sum(rk(vs+[tuple(v)+(0,)])==r for v in F.fac); a=max(a,math.floor(g))
    return -w-a
BS=(Fr(1,16),Fr(1,8),Fr(1,4),Fr(3,8),Fr(7,16),Fr(1,2),Fr(3,4),Fr(15,16))
def shell(F):
    fs=[(h,circ(F.f,F.on,tuple(v),False)) for v in F.fac]*F.pw
    if F.conv:
        for a in (Fr(1,4),Fr(1,8),Fr(1,16),Fr(1,32)):
            c=cert(F,False,a,fs)
            if c: return ('A' if F.pw<2 else 'paper A')+('' if a==Fr(1,4) else str(a)),str(a),c
        return 'none',None,None
    el=[((a,),None,None) for a in F.on if F.el[a]]
    for b in BS[:5]:
        c=cert(F,False,Fr(0),[(b,el)]+fs)
        if c: return ('B' if not F.pw else 'paper B')+('' if b==BS[0] else str(b)),str(b),c
    return 'none',None,None
def far(F,k):
    cp=circ(F.f,F.on,(0,)*L+(1,),True); R=lambda q:(q,cp)
    if not F.pw:
        s=free(F)
        if s and F.conv: return 'const',0,s
        for b in BS:
            q=k-b; c=cert(F,True,0,[R(q)] if q>0 else [])
            if c and q>=0: return 'plain',q,c
            if c: return 'plain',Fr(0),c
        return 'none',None,None
    by=[{} for _ in F.fac]                                              # circuits of the loop parts by their constant
    for j,v in enumerate(F.fac):
        for a in sorted({0}|{c[2] for c in circ(F.f,F.on,tuple(v),False)},key=abs):      # all circuits for v + a p, also those that are not minimal without p
            x=circ(F.f,F.on,tuple(v)+(a,),True)
            if x: by[j][a]=x
    AB=sorted(((a,b) for a in by[0] for b in by[-1]),key=lambda x:(abs(x[0])+abs(x[1]),abs(x[0]),x)) if F.pw==1 else []
    for b0 in BS:
        q=k-b0
        for a,b in AB:
            if q>=0:                                                     # farNum
                c=cert(F,True,0,[R(q),(h,by[0][a]),(h,by[1][b])] if q else [(h,by[0][a]),(h,by[1][b])]); x=[c]
                if c is None: continue
                if a*b: x.append(cert(F,True,0,[R(q+1)]))
                if a: x.append(x[-1] and cert(F,True,0,[R(q+h),(h,by[1][b])]))
                if b: x.append(x[-1] and cert(F,True,0,[R(q+h),(h,by[0][a])]))
                if all(x): return 'num'+('' if (a,b)==(0,0) else '(%d,%d)'%(a,b)),q,x
        for v,w,j0 in ((0,1,0),(1,0,1)) if F.pw==1 and q>=0 else ():      # farProd, also with v and w exchanged
            for i in F.on:
                l=line(F.f,i); t=F.fac[v]
                if l[L]: continue
                n=next(x for x in range(L) if l[x]); cc=Fr(t[n],l[n])
                if cc.denominator!=1 or not cc or any(cc*l[x]!=t[x] for x in range(L)): continue
                for a,b in AB:
                    c=cert(F,True,0,[R(q)]*(q>0)+[(h,by[0][a]),(h,by[1][b])])
                    if c is None: continue
                    for r in (Fr(15,16),Fr(7,8),Fr(1),Fr(3,4),h,Fr(1,4)):
                        if q+1-r<0: continue
                        d=cert(F,True,0,([R(q+1-r)] if q+1-r>0 else [])+[(r,[((i,),None,None)])])
                        if d: return 'prod'+('' if v==0 else ' exchanged'),q,[c,d,i,str(r),int(cc),a,b]
        if q<0:                                                          # farGrow with growth g = -q
            g=-q
            for a,b in AB:
                if g>=h: continue
                x=[cert(F,True,0,[(h,by[0][a]),(h,by[1][b])])]
                for gr in ([R(1-g)],[R(h-g),(h,by[1][b])],[R(h-g),(h,by[0][a])]): x.append(x[-1] and cert(F,True,0,gr))
                if all(x):                                               # the four checks of the library: v w, const const, const w, v const
                    j=joint(F,[(h,by[0][a]),(h,by[1][b]),R(1-g),R(h-g),R(h-g)],[(0,1),(2,),(3,1),(4,0)])
                    if j: return 'grow',q,[j,str(g),a,b]
    if F.pw==2:
        for b in BS:
            c=cert(F,True,0,([R(k-b)] if k-b>0 else [])+[(h,circ(F.f,F.on,tuple(v)+(0,),True)) for v in F.fac]*2)
            if c: return 'paper',max(k-b,Fr(0)),c
    return 'none',None,None
def one(t):
    try:
        F=Fn(t); assert F.R[F.om]==L,'rank'; k=growth(F); s=shell(F); r=far(F,k)
        return dict(id=F.id,key=F.key,lines=len(F.on),kind=F.kind,conv=F.conv,k=k,shell=s[0],shell_rate=s[1],shell_cert=s[2],far=r[0],far_rate=None if r[1] is None else str(r[1]),far_cert=r[2])
    except Exception as e: return dict(id=int(t[0]),kind=t[4],conv=int(t[8]),error=repr(e))
if __name__=='__main__':
    T=[l.split() for l in open(sys.argv[1]) if l.strip() and l[0]!='#']; ids=set(map(int,sys.argv[4:])); T=[t for t in T if not ids or int(t[0]) in ids]
    with mp.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv)>3 else 1) as p:
        out=[]
        for n,o in enumerate(p.imap(one,T)): out.append(o); (n+1)%50 or print(n+1,flush=True)
    json.dump(out,open(sys.argv[2],'w'),default=str)
    from collections import Counter
    print('functions',len(out),'errors',[(o['id'],o['error']) for o in out if 'error' in o][:5]); ok=[o for o in out if 'error' not in o]
    for q in ('shell','far'): print(q,sorted(Counter((o['kind'],o['conv'],o[q]) for o in ok).items()))
    print('rate minus k at infinity',sorted(Counter(str(Fr(o['far_rate'])-o['k']) for o in ok if o['far_rate'] and o['far']!='const').items()))
    print('not covered',[(o['id'],o['key'],'conv',o['conv'],'shell',o['shell'],'far',o['far'],'k',o['k']) for o in ok if o['shell'][:4] in ('none','pape') or o['far'] in ('none','paper')])
