"""generic atom-form builder: forest terms derived from the full term.  num: {((atomkey,pow),..): {dpow:Fraction}} ; atomkey = index in ATS"""
from basis import *
from fractions import Fraction as Fr
import json,math
def pk(p): return tuple(sorted(p.items()))
class B(Fam):
    def __init__(s,X):
        super().__init__(X); s.Px=fmpq_mpoly_ctx.get(['a%d'%i for i in range(s.n)],Ordering.degrevlex); s.ATS=[]; s.ix={}; s.cc={}; s.org={}; s.graphs=[]; s.how={}
    def frac(s,N,D):
        k=(pk(N),pk(D))
        if k in s.cc: return s.cc[k]
        a=s.Px.from_dict({e:fmpq(v) for e,v in N.items()}); b=s.Px.from_dict({e:fmpq(v) for e,v in D.items()}); g=a.gcd(b); a,b=a/g,b/g
        f=lambda X:{tuple(map(int,e)):c for e,c in X.to_dict().items()}; a,b=f(a),f(b); m=math.lcm(*[int(c.q) for c in [*a.values(),*b.values()]]); a={e:int(c.p*(m//c.q)) for e,c in a.items()}; b={e:int(c.p*(m//c.q)) for e,c in b.items()}
        h=math.gcd(*a.values(),*b.values()); h=-h if next(iter(b.values()))<0 else h; r=({e:v//h for e,v in a.items()},{e:v//h for e,v in b.items()}); s.cc[k]=r; return r
    def graph(s,V,loops,lines,label):
        g=dict(label=label,lines=[list(map(int,V[l])) for l in range(s.n)],loops=list(loops),set=list(lines))
        if g not in s.graphs: s.graphs.append(g)
        return s.graphs.index(g)
    def atom(s,N,D,orig=None):
        """-> (sign/constant, key or None)"""
        N,D=s.frac(N,D); neg=sum(v>0 for v in N.values())*2<len(N) or (sum(v>0 for v in N.values())*2==len(N) and N[max(N)]<0); sg=-1 if neg else 1; N=psc(N,sg)
        c=math.gcd(*N.values()); c2=math.gcd(*D.values()); N1={e:v//c for e,v in N.items()}; D1={e:v//c2 for e,v in D.items()}
        if N1==D1: return Fr(sg*c,c2),None
        k=(pk(N1),pk(D1))
        if k not in s.ix: s.ix[k]=len(s.ATS); s.ATS.append((N1,D1))
        if orig is not None:
            o=[str(Fr(sg*c,c2)),orig]
            if o not in s.org.setdefault(s.ix[k],[]): s.org[s.ix[k]].append(o)
        return Fr(sg*c,c2),s.ix[k]
    def subst(s,Q,names,frs,claims=None):
        """AT polynomial, names of gauss atoms -> fractions (N,D)"""
        t={z:s.atom(*f,orig=(claims or {}).get(z)) if f[0] else (0,None) for z,f in frs.items()}; out={}; I=[AN.index(z) for z in names]
        for e,c in Q.to_dict().items():
            v=Fr(int(c.p),int(c.q)); m={}
            assert all(int(e[i])==0 or i in I for i in range(1,len(AN)))
            for z,i in zip(names,I):
                k=int(e[i])
                if k:
                    v*=t[z][0]**k
                    if t[z][1] is not None: m[t[z][1]]=m.get(t[z][1],0)+k
            if v: q=out.setdefault(tuple(sorted(m.items())),{}); q[int(e[0])]=q.get(int(e[0]),0)+v
        return s.cl(out)
    def cl(s,N): N={m:{k:v for k,v in c.items() if v} for m,c in N.items()}; return {m:c for m,c in N.items() if c}
    def derive(s,N,U,u,want=0):
        oU,LU=lead(U,u); b=sum(x*y for x,y in zip(s.NU,u))-2*oU; o={}; L={}; out={}
        for m in N:
            for a,_ in m:
                if a not in o: (x,ln),(y,ld)=lead(s.ATS[a][0],u),lead(s.ATS[a][1],u); o[a]=x-y; L[a]=s.atom(ln,ld,orig=['lead',list(map(int,u)),'t%d'%a])
        for m,c in N.items():
            z=b+sum(k*o[a] for a,k in m); assert z>=want,('order',z)
            if z==want:
                v=Fr(1); r={}
                for a,k in m:
                    v*=L[a][0]**k
                    if L[a][1] is not None: r[L[a][1]]=r.get(L[a][1],0)+k
                q=out.setdefault(tuple(sorted(r.items())),{})
                for k,x in c.items(): q[k]=q.get(k,0)+x*v
        return s.cl(out),LU
    def flint(s,*Ns):
        at=sorted({a for N in Ns for m in N for a,_ in m}); C=fmpq_mpoly_ctx.get(['d']+['t%d'%a for a in at],Ordering.degrevlex); r=[]
        for N in Ns:
            D={}
            for m,c in N.items():
                e=[0]*(1+len(at))
                for a,k in m: e[1+at.index(a)]=k
                for k,v in c.items(): e[0]=k; D[tuple(e)]=fmpq(v.numerator,v.denominator)
            r.append(C.from_dict(D))
        return at,r
    def back(s,at,Q):
        out={}
        for e,c in Q.to_dict().items(): out.setdefault(tuple((a,int(k)) for a,k in zip(at,e[1:]) if k),{})[int(e[0])]=Fr(int(c.p),int(c.q))
        return out
    def mul(s,A_,B_):
        at,(x,y)=s.flint(A_,B_); return s.back(at,x*y)
    def div(s,A_,B_):
        at,(x,y)=s.flint(A_,B_); q,r=divmod(x,y); assert r==0,'soft lead is not a multiple of the lead of the lift'; return s.back(at,q)
    def EL(s,loops,lines,prod):
        """E of the product of D_l over the soft block, atoms of the block"""
        U,adj,nn,F=s.block(loops,lines); Q=Mz.constant(1); 
        V=[[ (v[a] if a in loops else 0) for a in range(3)]+[v[3]] for v in s.V]
        for l in prod: Q=Q*Dpol(V[l],s.m2[l])
        nm=[['r00','r01','r02'],['r01','r11','r12'],['r02','r12','r22']]; k=range(len(loops)); mean={loops[i]:{'p':-a_['m%d'%i]} for i in k}; cov={(loops[i],loops[j]):a_[nm[i][j]] for i in k for j in k if i<=j}
        E=scal(stein(toX(Q),loops,mean,cov)); G=s.graph(V,loops,lines,'soft block'); cl={**{'m%d'%i:['m',G,i] for i in k},**{nm[i][j]:['r',G,i,j] for i in k for j in k if i<=j}}; fr={**{'m%d'%i:(nn[i],U) for i in k},**{nm[i][j]:(adj[i][j],U) for i in k for j in k if i<=j}}; return s.subst(E,list(fr),fr,cl)
    def leadE(s,E,u):
        """leading part of a lift along u (any order)"""
        o={a:lead(s.ATS[a][0],u)[0]-lead(s.ATS[a][1],u)[0] for m in E for a,_ in m}; mi=min(sum(k*o[a] for a,k in m) for m in E); NU=s.NU; 
        b=sum(x*y for x,y in zip(NU,u)); r,_=s.derive(E,s.ONE,u,b+mi); return r
def upoly(s,b):
    U,F=s.FD['UF'][tuple(b)]; em=lambda q:{tuple(e[list(b).index(i)] if i in b else 0 for i in range(s.n)):c for e,c in q.items() if c}; return em(U),em(F)
_src=open('export_g.py').read(); exec(_src[_src.index('def export('):_src.index("if __name__")].replace("family='f3g'","family='f3'+FAMX"))
def write(s,terms,specs,fn,RAYS=None):
    """terms: list (name,U,which,forest,num,sign)"""
    P={'1':s.ONE}; back={pk(s.ONE):'1'}
    def pn(p,h):
        k=pk(p)
        if k not in back: back[k]=h; P[h]=p
        return back[k]
    T=[]
    for nm,U,which,fo,N,sg in terms:
        sp=next(t for t in specs if set(t['f'])==set(fo)); parts=dict(map(lambda z:(z[0],z[1]),sp['parts'])); ex=[]; Up=s.ONE
        for k,b in parts[which]:
            Ub,Fb=upoly(s,b); Up=pmul(Up,Ub)
            if k=='S': ex+=[(pn(s.var(l),'a%d'%l),'1') for l in b if l<3]
            else: ex.append((pn(Fb,'F'+''.join(map(str,b))),pn(Ub,'U'+''.join(map(str,b)))))
        assert Up==U,(nm,'U'); T.append((nm,pn(U,'U:'+nm),ex,{tuple(('t%d'%a,k) for a,k in m):c for m,c in N.items()},sg))
    used=sorted({a for t in T for m in t[3] for a,_ in m},key=lambda z:int(z[1:])); AT_={z:(s.ATS[int(z[1:])][0],pn(s.ATS[int(z[1:])][1],'D'+z)) for z in used}
    global FAMX; FAMX=s.X; r=export(P,AT_,T,s.NU,RAYS or s.RAYS,fn)
    J=json.load(open(fn)); need=list(J['atomnames']); aux={}
    i=0
    while i<len(need):
        for c,o in s.org.get(int(need[i][1:]),[]):
            if o[0]=='lead' and o[2] not in need: need.append(o[2])
        i+=1
    for z in need:
        if z not in J['atomnames']: N_,D_=s.ATS[int(z[1:])]; aux[z]=[sorted([list(e),c] for e,c in N_.items()),sorted([list(e),c] for e,c in D_.items())]
    J['atom_origin']=[s.org.get(int(z[1:]),[]) for z in J['atomnames']]; J['aux_atoms']=aux; J['aux_origin']={z:s.org.get(int(z[1:]),[]) for z in aux}; J['graphs']=s.graphs
    J['term_origin']=[s.how.get(X['name'],'') for X in J['terms']]; J['P_origin']=[POR(k) for k in J['Pnames']]; J['conventions']=CONV
    json.dump(J,open(fn,'w'),separators=(',',':')); return r

def POR(k):
    if k=='1': return 'constant 1'
    if k[0]=='a': return 'alpha_%s'%k[1:]
    if k.startswith('U:'): return 'product of the U of the blocks of the forest term %s (fan/scan blocks)'%k[2:]
    if k[0] in 'UF' and k[1:].isdigit(): return '%s of the block (graph) with the lines %s: first Symanzik polynomial / on-shell second Symanzik polynomial F (p^2=-1, masses m^2=1 on electron lines)'%(k[0],','.join(k[1:]))
    if k.startswith('Dt'): return 'reduced denominator of the leading part of an atom (see atom_origin of %s)'%k[1:]
    return k
CONV=("Atoms: value = N/P. atom_origin[i] lists [c, claim] meaning claim = c * atom_i. Claims: ['r',g,a,b]: (adj M)_ab/det M ; ['m',g,a]: (adj M . b)_a/det M, "
 "for the graph graphs[g]: M_ab = sum over its lines l of alpha_l L_la L_lb (a,b over its loops), b_a = sum alpha_l L_la L_l3, with L = graphs[g].lines (columns k_a and p; lines outside 'set' omitted, "
 "loop components outside 'loops' ignored). Lean: c_ab = r_ab/2 (gC), s_a = -m_a when L_l3 = -e_l. ['lead',u,t]: leading part along the ray u of numerator and denominator of atom t (exact quotient). "
 "['frac',N,D]: N/D as polynomials. ['sum',[[c,claim],...]]: linear combination. Terms: value = sum num * prod atoms^k, times prod alpha^(nu-1) U^(-d/2) exp(-sum ex), divided by scale; sign of the forest included in num.")
