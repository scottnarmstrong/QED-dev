"""how many cells the exported polynomials need: cones with the same minimal vertex of every P and the same sign of every piece"""
from cone import *
for x in 'gibj':
    J,R,C=load(x); TB=tables(J,R); S=set(); n=len(J['nu']); pcs=sorted({tuple(e) for t in J['terms'] for e in t['ex']})
    for c in C:
        k=[]
        for q in range(len(J['P'])):
            m=-1
            for r in c: m&=TB[r]['ms'][q]
            k.append(m)
        for a,b in pcs: s=[TB[r]['oP'][a]-TB[r]['oP'][b] for r in c]; k.append((max(s)>0)-(min(s)<0))
        S.add(tuple(k))
    use=sorted({a for t in J['terms'] for a in [t['u']]+[z for e in t['ex'] for z in e]}|{a[1] for a in J['atoms']}); print('f3'+x,'cones',len(C),'different cells of the data',len(S),'P used',len(use),'of',len(J['P']))
