"""Pairs of equal integrals without numerators and with at most two dots, all sectors of a family.

usage: symmetries.py TAG     reads ibp/TAG.uf, writes ibp/TAG.sym
"""
import sys, itertools, collections
import graphpoly as C
import paths
tag=sys.argv[1]; C.load(tag); by=collections.defaultdict(list); tc={}
def fast(lab):
    idm=sum(1<<i for i in range(9) if lab[i]>0)
    if idm not in tc:
        sub,te=C.terms(tag,lab); n=len(sub); col=[0]*n
        for _ in range(4):
            new=[(col[i],tuple(sorted((c,m[i],tuple(sorted((col[j],m[j]) for j in range(n) if j!=i and m[j]))) for m,c in te if m[i]))) for i in range(n)]
            key={k:r for r,k in enumerate(sorted(set(new)))}; col=[key[k] for k in new]
        groups=[[i for i in range(n) if col[i]==c] for c in sorted(set(col))]
        best=None; ps_=[]
        for ps in itertools.product(*[itertools.permutations(g) for g in groups]):
            p=[i for g in ps for i in g]; f=tuple(sorted((tuple(m[i] for i in p),c) for m,c in te))
            if best is None or f<best: best=f; ps_=[p]
            elif f==best: ps_.append(p)
        tc[idm]=(sub,best,ps_)
    sub,best,ps_=tc[idm]; dots=[lab[i] for i in sub]
    return best,min(tuple(dots[i] for i in p) for p in ps_)
if __name__=='__main__':
    for idm in C.cache[tag]:
        sub=[i for i in range(9) if idm>>i&1]
        if len(sub)>7: continue
        for r in range(3):
            for add in itertools.combinations_with_replacement(sub,r):
                lab=[1 if i in sub else 0 for i in range(9)]
                for a in add: lab[a]+=1
                by[fast(tuple(lab))].append(tuple(lab))
    n=0
    with open(paths.IBP/(tag+'.sym'),'w') as g:
        for k,v in by.items():
            for w in v[1:]: g.write(' '.join(map(str,v[0]+w))+'\n'); n+=1
    print(tag,'dotted labels',sum(map(len,by.values())),'relations',n)
