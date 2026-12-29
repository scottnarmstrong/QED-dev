"""mkgrow.py : all884.reg, all884.mc -> growth884.txt (order of basis/path884.ix) and growth857.txt, path857.ix (order of basis/path884.closed)
columns: k w a id l pw class k_num l_num key ; k w a as in pilot3/set3/w/growth.txt
k: F = O(x^k log^l x), x = -1/z, z -> -infinity; w, a: k = -w - a; id: number in path884.ix; l: upper bound for the logarithms at order k; pw: factors v.w (0, 1, 2 for a square)
class: const = free of p; hard = only the massless integral at p^2 gives order k; vac = only regions with all four loop momenta soft; softN = only regions of rank N (N = largest smallest rank); log = several nested regions, logarithms; +half = degree half an odd integer, rounded down
k_num, l_num: measured by Monte Carlo (sch.cpp), '>1' = the term of order k is zero within the errors; key = host:kind:powers:numerator"""
from fractions import Fraction as Fr
from regions import study,flats
P=[l.split() for l in open('../basis/path884.ix')]; C=[l.split()[0] for l in open('../basis/path884.closed')]; cs=set(C); O=[l for l in open('../basis/path884.ix')]
M={}
for l in open('all884.mc'): t=l.split(); M[t[0]]=(t[5],'3-4' if (t[7],t[9])==('4','3') else t[9])
M['101411']=(M['101411'][0],'2-4')
# seven functions with strong cancellation: measured at log|z| = 6 .. 14 (half.py), the values from 20 on are not usable for them
M.update({'106811':('1','3-4'),'1087732':('3','3-4'),'111719':('1','1'),'700108':('2','1'),'1114040':('2','0-1'),'700198':('>1','-'),'112146':('>1','-')})
hd='# k w a id l pw class k_num l_num key\n'; out=[]
for t in P:
    r=study(t); n={'0':0,'C':1,'Q':2}[t[4]]; full=r['rk']; hard=0 in r['top']; four=r['rk'][1]==4
    c='const' if r['free'] else 'log' if r['l'] else 'hard' if hard else 'vac' if r['rk'][0]==4 else 'soft%d'%r['rk'][0]
    m=M.get(t[0],('-','-')); out.append((t[0],'%d %d %d %s %d %d %s %s %s %s:%s:%s:%s'%(r['k'],r['w'],r['a'],t[0],r['l'],n,c+('+half' if r['half'] else ''),m[0],m[1],t[2],t[4],t[6].replace(',','.'),t[7] if n else '1')))
open('growth884.txt','w').write(''.join(x+'\n' for _,x in out)); g=dict(out); open('growth857.txt','w').write(''.join(g[i]+'\n' for i in C)); L={x.split()[0]:x for x in O}; open('path857.ix','w').write(''.join(L[i] for i in C))
from collections import Counter
for f in ('growth884.txt','growth857.txt'):
    X=[l.split() for l in open(f)]; print(f,len(X),'k',sorted(Counter(x[0] for x in X).items()),'l',sorted(Counter(x[4] for x in X).items()),'pw',sorted(Counter(x[5] for x in X).items()),'class',sorted(Counter(x[6] for x in X).items()))
