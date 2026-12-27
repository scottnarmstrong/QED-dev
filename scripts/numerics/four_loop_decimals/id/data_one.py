"""The two terms of each of the twelve tables with one photon and one mass insertion, with the
variables of the tables with two photons: photon a, lines 0 to 4; line 5 and photon b are absent."""
import data_d as gend
from data_d import *
from lean_load import load
from paths import SRC as W_
L7=lambda m:[m[0],0,m[1],m[2],m[3],m[4],m[5],0,m[6]]
lp=lambda p:[(L7(m),c) for m,c in p]
# code: kind, inner lines, word of the remaining loop, its lines, word with a second insertion, position of the merged lines
O={'00113':('self','2','e, x','e, x, x',1),'00131':('inside','2 3','e, x','0 1 4'),'00311':('self','3','e, x','e, x, x',2),'01013':('vertex','1 2','e, x','0 3 4'),
 '01031':('vertex','4 0','e, x','1 2 3'),'01103':('self','1','e, x','x, e, x',0),'01130':('self','1','x, e','x, x, e',0),'01301':('vertex','4 0','x, e','1 2 3'),
 '01310':('inside','1 2','x, e','0 3 4'),'03011':('self','3','x, e','x, e, x',2),'03101':('vertex','2 3','x, e','0 1 4'),'03110':('self','2','x, e','x, x, e',1)}
LET={'0':'e','1':"a'",'3':'x'}
def reg(w):
    A=load(W_+f'ElectronMassTable{w}.lean'); N=load(W_+f'Num/Table{w}.lean'); 
    P=[lp(p) for p in A['polys']]; at=[(lp(p),k) for p,k in A['ats']]
    TB[w]=(P,at,[(1,[(3,0),(2,1)],N['num0']),EX[w](N)]); gend.ONE_.add(w)
    word='['+', '.join(LET[c] for c in w[1:])+']'; al=lambda q:' + '.join(f'α {c}' for c in q)
    o=O[w]; t0=('0',[('1',word,f'traceTable {word}','a',', '.join(f'α {i}' for i in range(5)))])
    if o[0]=='self':
        k=int(o[1]); r=[i for i in range(5) if i!=k]; j=o[4]; m=[[i] for i in r]; m[j]=m[j]+m.pop(j+1)
        t1=('a',[(f'markWeight a ((α {k}))',f'[{o[3]}]',f'traceTable [{o[3]}]',None,', '.join(al([i]) for i in r)),(f'waveWeight a ((α {k}))',f'[{o[2]}]',f'cutTable {j} (traceTable [{o[2]}])',None,', '.join(map(al,m)))])
    else: t1=('a',[(f'{o[0]}Weight a ({al(o[1].split())})',f'[{o[2]}]',f'traceTable [{o[2]}]',None,', '.join(al([i]) for i in o[3].split()))])
    T[w]=[t0,t1]
def EX(): pass
import re as _re
class _E(dict):
    def __missing__(s,w):
        txt=open(W_+f'Num/Table{w}.lean').read(); m=_re.search(r'def data : Data := .*?\n  (⟨1, .*?⟩),\n  (⟨.*?⟩)\]⟩',txt,_re.S)
        f=lambda q:_re.match(r'⟨(\d+), (\[.*?\]), (num\d)⟩',q)
        q0,q1=f(m[1]),f(m[2]); assert q0[1]=='1' and eval(q0[2])==[(3,0),(2,1)] and q0[3]=='num0' and q1[3]=='num1'
        return lambda N:(int(q1[1]),eval(q1[2]),N['num1'])
EX=_E()
for w in O: reg(w)
