"""One soft photon, all hard blocks one-loop."""
from core import *
from lower import Graph,selfmass
def avg_pow(q,n): # E[(u.e)^q]=(q-1)!!/(n(n+2)...) for unit u in n dims, times |..|^q
    if q%2: return 0
    r=dfact(q-1)
    for i in range(q//2): r=r*iv(n+2*i)%P
    return r%P
class Exp:
    """terms given as product of (vector, const mass, power): expansions in k. hard loops h1,(h2).
    monomials: exponents (kap,D3; tau1,tau2,tau12 ; L1,E1,L2,E2) , kap=k^2, D3=(p-k)^2-1, Li=li^2, Ei=li^2-2li.p"""
    def __init__(s,d,M2): s.d=d; s.n=(d-1)%P; s.I=[One(m,d) for m in M2]
    e0=(0,)*9
    def u(s,**k):
        n=['k','D','t1','t2','t12','L1','E1','L2','E2']; return tuple(k.get(x,0) for x in n)
    def dots(s):
        u=s.u; kp={u(k=1):H2,u(D=1):P-H2}; l1p={u(L1=1):H2,u(E1=1):P-H2}; l2p={u(L2=1):H2,u(E2=1):P-H2}
        D={('k','k'):{u(k=1):1},('k','p'):kp,('p','p'):{u():1},(1,1):{u(L1=1):1},(2,2):{u(L2=1):1},(1,'p'):l1p,(2,'p'):l2p}
        D['k',1]=padd({u(t1=1):1},pmul(kp,l1p)); D['k',2]=padd({u(t2=1):1},pmul(kp,l2p)); D[1,2]=padd({u(t12=1):1},pmul(l1p,l2p))
        return {**D,**{(b,a):v for (a,b),v in D.items()}}
    @staticmethod
    def order(e): return 2*e[0]+e[1]+e[2]+e[3]
    def finish(s,poly):
        """average over transverse directions, integrate hard loops; {(kap,D3):{masters}}"""
        out=defaultdict(lambda:defaultdict(int)); n=s.n; J1,J2=s.I[0].J,(s.I[1].J if len(s.I)>1 else None); sm=defaultdict(int)
        u=s.u; kT=padd({u(k=1):1},pmul(s.DT['k','p'],s.DT['k','p']),-1); l1T=padd({u(L1=1):1},pmul(s.DT[1,'p'],s.DT[1,'p']),-1); l2T=padd({u(L2=1):1},pmul(s.DT[2,'p'],s.DT[2,'p']),-1)
        grp=defaultdict(dict)
        for e,c in poly.items(): grp[e[2:5]][e[:2]+(0,0,0)+e[5:]]=c
        tot={}
        for (a,b,c),q in grp.items():
            # average over l1 of (l1.k)^a (l1.l2)^c
            if (a+c)%2 or (b+c)%2 or (a+b)%2: continue
            den=1
            for i in range((a+c)//2): den=den*iv(n+2*i)%P
            W={}
            for m in range(min(a,c)+1):   # m cross pairings
                if (a-m)%2 or (c-m)%2: continue
                w=comb(a,m)*comb(c,m)*__import__('math').factorial(m)*dfact(a-m-1)*dfact(c-m-1)%P*den%P*avg_pow(b+m,n)%P
                if not w: continue
                t={u():w}
                for f,pw in ((l1T,(a+c)//2),(kT,(a-m)//2+(b+m)//2),(l2T,(c-m)//2+(b+m)//2)):
                    for _ in range(pw): t=pmul(t,f)
                W=padd(W,t)
            tot=padd(tot,pmul(q,W))
        for e,c in tot.items():
            r1=J1(e[5],-e[6]) ; r2=J2(e[7],-e[8]) if J2 else (1,)
            for i,x in enumerate(r1):
                if x:
                    for j,y in enumerate(r2):
                        if y: out[e[0],e[1]][i,j]=(out[e[0],e[1]][i,j]+c*x*y)%P
        return {k:{a:b for a,b in v.items() if b} for k,v in out.items() if any(v.values())}
    def expand(s,terms,lines,soft,wmax):
        """terms {label:coef}; lines: list of (vector over (k,1,2,p), mass) with photon flag; returns polynomial kept to order<=wmax
        lines[i]=dict(v={'k':..,1:..,2:..,'p':..},ms=0/1,ph=index of photon loop or None)"""
        s.DT=s.dots(); DT=s.DT; res={}; cache={}
        sq=lambda v:__import__('functools').reduce(lambda A,B:padd(A,B),[ {k:c*v[a]*v[b]%P for k,c in DT[a,b].items()} for a in v for b in v if v[a]*v[b]],{})
        def fac(i,t):
            if (i,t) in cache: return cache[i,t]
            L=lines[i]; v={a:c for a,c in L['v'].items() if c}
            full=padd(sq(v),{s.e0:L['ms']},-1) if L['ms'] else sq(v)
            h=[a for a in v if a in(1,2)]
            if L.get('ph'):      # photon line: (q^2)^(1-t)
                assert t<=1; r={s.e0:1}
                for _ in range(1-t): r=pmul(r,full)
            elif t<=0:
                r={s.e0:1}
                for _ in range(-t): r=pmul(r,full)
            elif not h:          # soft electron p-k
                assert full=={s.u(D=1):1},full; r={s.u(D=-t):1}
            else:
                assert len(h)==1 and L['ms']; hn='E%d'%h[0]; base=s.u(**{hn:1}); rest=padd(full,{base:1},-1)
                assert all(s.order(e)>=1 for e in rest),(i,rest)
                r={}; pw={s.e0:1}
                for n in range(0,7):
                    r=padd(r,{tuple(x+y for x,y in zip(e,s.u(**{hn:-t-n}))):c*binom(-t,n)%P for e,c in pw.items()})
                    pw={e:c for e,c in pmul(pw,rest).items() if s.order(e)<=6}
                    if not pw: break
            r={e:c for e,c in r.items()}
            cache[i,t]=r; return r
        for l,c in terms.items():
            if not c%P: continue
            F=[fac(i,t) for i,t in enumerate(l) if (t or lines[i].get('ph'))]
            mn=[min(map(s.order,f)) if f else 99 for f in F]
            if any(not f for f in F): continue
            tot=sum(mn)
            if tot>wmax: continue
            q={s.e0:c%P}; rem=tot
            F2=sorted(zip(F,mn),key=lambda z:len(z[0])); done=0
            for f,mi in F2:
                rem-=mi; q=pmul(q,f); q={e:x for e,x in q.items() if s.order(e)+rem<=wmax}
            res=padd(res,q)
        return s.finish(res)
def fam_lines(x,ren):
    """ren: map loop index 0,1,2 -> name 'k',1,2"""
    _,_,C,M=common.kin(FAM.index(x)); out=[]
    for i in range(9):
        v=defaultdict(int)
        for r in range(3): v[ren[r]]+=C[i][r]
        v['p']+=C[i][3]
        out.append(dict(v=dict(v),ms=M[i],ph=(i<3)))
    return out
def graph_terms(seg,vert,kind,d,names):
    """lower graph as labels over lines [photons..., electrons..., all s_ij via numerators]: returns (terms, lines). numerators in invariants are turned into extra 'lines' of power -e"""
    nl=max([v for v in vert if v!='I'])+1; g=Graph(nl,seg,vert); N=g.run(kind); el=sorted(set(seg))
    lines=[dict(v={names[i]:1},ms=0,ph=True) for i in range(nl)]+[dict(v={'p':1,**{names[i]:-1 for i in q}},ms=1) for q in el]
    # invariants: s_ii = photon i squared (absorbed in the photon power), s_ip and s_ij as pseudo-lines through polarisation
    inv=[]; 
    for (i,j) in g.pairs: inv.append((names[i],names[j]))
    for i in range(nl): inv.append((names[i],'p'))
    base=[1]*nl; terms=defaultdict(int)
    for key,pol in N.items():
        pw=[key.count(q) for q in el]
        for e,c in pol.to_dict().items():
            cc=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P
            terms[tuple(base+pw+[-int(x) for x in e[1:]])]+=cc
    lines+= [dict(dot=q) for q in inv]
    return {k:v%P for k,v in terms.items() if v%P},lines
