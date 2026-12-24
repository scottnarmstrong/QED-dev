from data import *
def isz(F,l): return any(all(l[i]<=0 for i in S) for S in F['zero'])
for x in 'abcdefghij':
    F=setE(x); print(x,'T',len(F['T']),'T in zero sector',sum(isz(F,l) for l,c in F['T']),'S in zero',sum(isz(F,l) for l,c in F['S']),'/',len(F['S']),'overlap',len({tuple(l) for l,_ in F['T']}&{tuple(l) for l,_ in F['S']}),'zero',F['zero'][:4])
