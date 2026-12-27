"""LinearSystem.lean from equations.pkl"""
import pickle; from fractions import Fraction as Fr
from place import STORE,output; from sysd import *
eq=pickle.load(open(STORE+'equations.pkl','rb'))
# the last equation is 2^200 x_25 = 2^(sigma-100), scaled so that the entries of the inverse are short
last=eq['last']; form=(last['M'],last['beta'],last['delta']); kn=([0]*25+[1<<200],1<<(eq['sigma']-100),0,[0]*26); best=None
for skip in ({('inf',0,5),('zero',-3,0)},):
    rows=[r[1:] for r in eq['rows'] if r[0] not in skip]+[kn]
    for g in (100,120,140,160,180,200,240,300,400):
        S=solve(rows,form,g,g)
        if S is None: print(g,'does not close'); continue
        rad=Fr(S['e'],2**g)/last['scale']; print('g',g,'radius %.3e'%float(rad),'R bits',max(abs(x) for r in S['R'] for x in r).bit_length())
        if best is None or rad<best[0]*Fr(99,100): best=(rad,g,S,rows)
rad,g,S,rows=best; 
for G in range(200,g+1,2):   # the shortest combination for the form
    S1=solve(rows,form,g,G); r1=Fr(S1['e'],2**G)/last['scale']
    if r1<=rad*Fr(101,100): rad,S=r1,S1; print('G',G); break
v=Fr(S['val'],2**g)/last['scale']+Fr(last['z'],3072*2**300); s=lean(rows,form,S); open(output('LinearSystem.lean'),'w').write(s)
print('chosen g',g,'radius %.3e'%float(rad),'N=50: factor %.0f'%float(Fr(1,10**50)/rad)); print('value',v.numerator*10**58//v.denominator,'/ 10^58'); print('bytes',len(s.encode()),'longest line',max(map(len,s.split('\n'))),'left out',sorted(map(str,skip)))
