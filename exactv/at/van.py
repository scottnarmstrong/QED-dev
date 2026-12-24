"""checks of he6's format on all rays: F-orders, all orders >=0 for non-flat terms, classes (equal lead U and exponent, as polynomials), leading atoms identified by cross multiplication, sum of the order-0 monomials = 0"""
import collections
def lead(p,w):
    o=min(sum(a*b for a,b in zip(e,w)) for e in p); return o,{e:c for e,c in p.items() if sum(a*b for a,b in zip(e,w))==o}
def run(P,ATs,TERMS,NU,RAYS,order,pmul,padd,psc,verbose=True,only=None):
    fails=[]; low=[]; stat=collections.Counter(); groups={}; tabs={}
    for w in RAYS:
        LP={k:lead(p,w) for k,p in P.items()}; LA={k:lead(N_,w) for k,(N_,u) in ATs.items()}; oA={k:LA[k][0]-LP[ATs[k][1]][0] for k in ATs}; base=sum(a*b for a,b in zip(NU,w))
        # representatives
        rep={}; reps=[]
        for k in ATs:
            n1,d1=LA[k][1],LP[ATs[k][1]][1]
            if n1==d1: rep[k]=None; continue
            for r in reps:
                if oA[r]==oA[k] and pmul(n1,LP[ATs[r][1]][1])==pmul(LA[r][1],d1): rep[k]=r; break
            else: rep[k]=k; reps.append(k)
        cls=[]
        for i,(nm,U,ex,N_,s) in enumerate(TERMS):
            if any(LP[a][0]<LP[b][0] for a,b in ex): stat['flat']+=1; continue
            b0=base-2*LP[U][0]; crit=[]
            for m,c in N_.items():
                o=b0+sum(k*oA[a] for a,k in m)
                if o<0: low.append((w,nm,m,o))
                elif o==0: crit.append((m,c))
            if not crit: continue
            num,den={},{(0,)*len(w):1}
            for a,b in ex:
                if LP[a][0]==LP[b][0]: num=padd(pmul(num,LP[b][1]),pmul(LP[a][1],den)); den=pmul(den,LP[b][1])
            for c in cls:
                if c['U']==LP[U][1] and pmul(num,c['den'])==pmul(c['num'],den): break
            else: c=dict(U=LP[U][1],num=num,den=den,t=[],S={},kap=LP[U][0]); cls.append(c)
            c['t'].append(i)
            for m,co in crit:
                r=collections.Counter()
                for a,k in m:
                    if rep[a] is not None: r[rep[a]]+=k
                key=tuple(sorted(r.items())); t=c['S'].setdefault(key,{})
                for k,v in co.items(): t[k]=t.get(k,0)+s*v
        for c in cls:
            left={m:{k:v for k,v in co.items() if v} for m,co in c['S'].items()}; left={m:co for m,co in left.items() if co}; stat['classes']+=1
            ok=not left; stat['ok' if ok else 'FAIL']+=1; names=[TERMS[i][0] for i in c['t']]
            groups.setdefault(w,[]).append(names)
            if not ok: fails.append((w,names,len(left),rep,left,LA,LP,oA))
        tabs[w]=dict(rep=rep,cls=[c['t'] for c in cls])
    return low,fails,stat,groups,tabs
