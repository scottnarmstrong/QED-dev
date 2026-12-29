"""mk.py OUT TMIN [-c CAND.d ..] [-t FILE:FACTOR,FILE:FACTOR.. ]... : targets 1,2,.. (signed sums of files; sums formed label by label), then candidates. Only labels with at least TMIN lines."""
import sys
from fractions import Fraction as Fr
o=open(sys.argv[1],'w'); tmin=int(sys.argv[2]); a=sys.argv[3:]; cand=[]; tg=[]; i=0
while i<len(a):
    if a[i]=='-c':
        i+=1
        while i<len(a) and a[i][0]!='-': cand.append(a[i]); i+=1
    else: tg.append(a[i+1]); i+=2
memo={}
def load(fn):
    if fn not in memo:
        L=[]
        for l in open(fn):
            t=l.split(); e=t[1:16]
            if sum(int(x)>0 for x in e[1:])>=tmin: n=int(t[16]); L.append((' '.join(e),[(int(t[17+3*k]),Fr(t[19+3*k])) for k in range(n)]))
        memo[fn]=L
    return memo[fn]
for k,s in enumerate(tg):
    S={}
    for x in s.split(','):
        fn,c=x.split(':'); c=Fr(c)
        for e,q in load(fn):
            v=S.setdefault(e,{})
            for p,y in q: v[p]=v.get(p,0)+c*y
    n=0
    for e,v in S.items():
        r=[(p,y) for p,y in sorted(v.items()) if y]
        if r: n+=1; o.write('%d %s %d %s\n'%(k+1,e,len(r),' '.join('%d 0 %s'%y for y in r)))
    print('target',k+1,s[:80],'labels',n)
for fn in cand:
    for l in open(fn):
        if sum(int(x)>0 for x in l.split()[2:16])>=tmin: o.write(l)
