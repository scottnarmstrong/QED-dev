"""Reduction certificates of a word with common factors; used by writeF.py."""
import sys,re,os,flint
from math import gcd
w,NP=sys.argv[1],int(sys.argv[2]); WRITE='write' in sys.argv
R='@W@/id/dec/relations/'; HERE='@W@/tab/fac/'; sys.path.insert(0,R); sys.dont_write_bytecode=True
s=open('@W@/id/dec/relations/wrel.py').read().split("if __name__=='__main__'")[0]
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
rep("ST=ROOT+'relations/words/stat/'","ST='%ssmall/stat/%s/'"%(HERE,w))
rep("P_,n=mulp(y); o.append((key(k_,e),P_)); deg=max(deg,P_[1]+2)","P_,n=mulF(y); o.append((key(k_,e),P_)); deg=max(deg,P_[1]+P_[5]+2)")
rep("P_,n=mulp(y); deg=max(deg,P_[1]+2);","P_,n=mulF(y); deg=max(deg,P_[1]+P_[5]+2);")
rep("    for sg in (1,-1):\n        T=Tree()\n        for p,nn,ls in tg","    choose(q,[ii(m) for _,m in mu])\n    for sg in (1,-1):\n        T=Tree()\n        for p,nn,ls in tg")
argv_=sys.argv; sys.argv=['wrel.py']; exec(compile(s,'wrel','exec')); sys.argv=argv_
ctx=flint.fmpz_mpoly_ctx.get(('d','s'),flint.Ordering.lex); one_=ctx.constant(1)
po=lambda p: ctx.from_dict({k:v for k,v in p.items() if v}); un=lambda m:{tuple(map(int,k)):int(v) for k,v in m.to_dict().items()}
def div(m,f):
    a,b=divmod(m,f); return a if b==0 else None
def size(m):
    a,b=m.degrees(); return (a+1)*(b+1)*(max(abs(int(c)) for c in m.coeffs()).bit_length()+1)//4+30
PR=[]; CH={}
def choose(q,ms):
    """the products, greedily by the size of the source"""
    fs=[(h,e) for h,e in po(q).factor()[1]]; L=[]; cand={}
    for m in ms:
        m=po(m); x=m; ex=[]
        for h,e in fs:
            c=0
            while c<e:
                y=div(x,h)
                if y is None: break
                x=y; c+=1
            ex.append(c)
        L.append((m,tuple(ex))); cand[tuple(ex)]=cand.get(tuple(ex),0)+size(m)
    def pr(t):
        f=one_
        for (h,_),e in zip(fs,t): f*=h**e
        return f
    z=tuple([0]*len(fs)); best=[size(m) for m,_ in L]; who=[z]*len(L); C=sorted(cand,key=lambda t:-cand[t])[:60]; T=[z]; tab={}
    for t in C: f=pr(t); tab[t]=[size(div(m,f)) if all(a<=b for a,b in zip(t,e)) else None for m,e in L]
    print('now',sum(best)//1000,'kB in',len(L),'multipliers;',len(cand),'exact products',flush=True)
    while len(T)<NP+1:
        r=[(sum(min(b,x) if x else b for b,x in zip(best,tab[t]))+3*len(pr(t))*8,t) for t in C if t not in T]
        if not r: break
        v,t=min(r)
        if v>=sum(best): break
        T.append(t)
        for i,x in enumerate(tab[t]):
            if x and x<best[i]: best[i]=x; who[i]=t
    T=[t for t in T if t==z or t in who]; cn={t:0 for t in T}
    for (m,_),t in zip(L,who): cn[t]=gcd(cn[t],int(m.content() if hasattr(m,'content') else m.factor()[0]))
    for i,t in enumerate(T):
        f=pr(t)*(max(cn[t],1) if i else 1); d=un(f); PR.append((f,max(a for a,_ in d),sum(map(abs,d.values()))))
    ix={t:i for i,t in enumerate(T)}
    for (m,_),t in zip(L,who): CH[frozenset(un(m).items())]=ix[t]
    print('products',len(T),'multipliers after',sum(best)//1000,'kB; degrees in d',[p[1] for p in PR],flush=True)
def mulF(y):
    i=CH.get(frozenset(y.items()))
    if i is None: i=CH[frozenset((m,-c) for m,c in y.items())]
    f,df,N=PR[i]; P_,n=mulp(un(div(po(y),f))); return P_+(i,df),n*N
def groups(steps):
    G=[[] for _ in PR]; last=[]
    for t,a,o in steps:
        if t in('mov','sym'):
            for i in range(len(PR)):
                v=[x for x in o if x[-1][4]==i]
                if v: (last if i==0 else G[i]).append((t,a,v))
        else: last.append((t,a,o))
    return [(i,g) for i,g in enumerate(G) if g]+[(0,last)]
def text(t,a,q):
    if t=='mov': return f'.mov {nmm(a)} '+li(f'({k}, {mu4(p)})' for k,p in q)
    if t=='sym': return f'.sym {nmr(a)} '+li(f'({k}, {l}, {mu4(p)})' for k,l,p in q)
    if t=='sub': return f'.sub {nmr(a)} '+li(f'({k}, {l})' for k,l in q)
    return f'.zer {nmz(a)} '+li(q)
def defs(R_):
    """definitions of the groups: redF<i> products, redS<j> lists of steps, and the text of the list of groups"""
    it=[]; gs=[]; j=0
    for i,g in groups(R_['steps']):
        x=[text(t,a,o[c:c+200]) for t,a,o in g for c in range(0,len(o),200)]; parts=[[]]; z=0
        for y in x:
            if parts[-1] and (z+len(y)>60000 or len(parts[-1])>=60): parts.append([]); z=0
            parts[-1].append(y); z+=len(y)
        it.append('/-- A common factor of multipliers. -/\n'+wrap(f'def redF{i} : List (ℕ × ℕ × ℤ) := '+polS(un(PR[i][0]))))
        nm=[]
        for p in parts: it.append('/-- Steps of the check. -/\n'+wrap(f'def redS{j} : List (Stp prob) := '+li(p))); nm.append(f'redS{j}'); j+=1
        gs.append(f'({PR[i][1]}, redF{i}, {" ++ ".join(nm)})')
    return it,'['+', '.join(gs)+']'
if __name__=='__main__':
    R_=wcert(w); it,g=defs(R_); print('size of products and steps',sum(len(x.encode()) for x in it)//1000,'kB; groups',g.count('redF'),'W',R_['W'],'D',R_['D'],'A',R_['A'])
