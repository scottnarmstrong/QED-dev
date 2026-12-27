import pickle, sympy as sp, itertools, sys, collections
x=sp.symbols('x0:9'); T=sp.Symbol('T')
cache={}
def poly(tag,idm):
    U,F=pickle.load(open(tag+'.uf','rb'))[idm] if (tag) not in cache else cache[tag][idm]
    return U,F
def load(tag):
    if tag not in cache: cache[tag]=pickle.load(open(tag+'.uf','rb'))
def terms(tag,lab):
    load(tag); idm=sum(1<<i for i in range(9) if lab[i]>0); U,F=cache[tag][idm]
    sub=[i for i in range(9) if lab[i]>0]; loc={str(s):s for s in x}; loc['T']=T
    out=[]
    for w,P in (('U',U),('F',F)):
        P=sp.sympify(P,locals=loc)
        if P==0: continue
        for m,c in sp.Poly(P,*[x[i] for i in sub],domain='ZZ[T]').terms(): out.append((m,w+str(c)))
    return sub,out
def canon(tag,lab):
    sub,te=terms(tag,lab); n=len(sub); dots=tuple(lab[i] for i in sub)
    # colour refinement of variables ignoring dots
    col=[0]*n
    for _ in range(4):
        new=[]
        for i in range(n):
            new.append((col[i],tuple(sorted((c,m[i],tuple(sorted((col[j],m[j]) for j in range(n) if j!=i and m[j]))) for m,c in te if m[i]))))
        key={k:r for r,k in enumerate(sorted(set(new)))}
        col=[key[k] for k in new]
    groups=[[i for i in range(n) if col[i]==c] for c in sorted(set(col))]
    best=None
    for ps in itertools.product(*[itertools.permutations(g) for g in groups]):
        p=[i for g in ps for i in g]
        f=tuple(sorted((tuple(m[i] for i in p),c) for m,c in te))
        d=tuple(dots[i] for i in p)
        if best is None or (f,d)<best: best=(f,d)
    return best[0],best[1],tuple(lab[i] for i in range(9) if lab[i]<0)
if __name__=='__main__':
    S={};cnt=collections.defaultdict(set);who=collections.defaultdict(set)
    for tag in 'a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 g0 g1 g2 h0 h1 h2 i0 i1 i2 j0 j1 j2'.split():
        l=open(tag+'.find').readline().split()[1:]
        for a in l:
            lab=tuple(map(int,a.split(':')[0].split(',')))
            f,d,neg=canon(tag,lab); cnt[f].add((d,neg)); who[f].add(tag); S.setdefault(f,(tag,lab))
    pickle.dump((dict(cnt),dict(who),S),open('canon.pkl','wb'))
    tot=0
    for f in sorted(cnt,key=lambda f:(-len(f[0][0]),-len(cnt[f]))):
        n=len(f[0][0]); hasT=any('T' in c for m,c in f)
        print(n,'lines','T' if hasT else '-', 'masters<=',len(cnt[f]),S[f],sorted(cnt[f]),len(who[f])); tot+=len(cnt[f])
    print('sectors',len(cnt),'upper bound',tot,'T-dependent',sum(len(v) for f,v in cnt.items() if any('T' in c for m,c in f)))
