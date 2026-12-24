"""New f3h C2 as ONE polynomial K: every w_i carries (E_i - S_i), every i without w_i carries E_i. usage: c2_compact.py d"""
import sys; d=sys.argv[1]; sys.argv=['x',d,'2','all']
from hs import *
K=C2[('F','F')]; ok=True
def eq(a,b): return lin((a,1),(b,-1))=={}
ok&=all(k[0]<=1 and k[2]<=1 for k in K)
ok&=eq(C2[('S','F')],{k:-v for k,v in K.items() if k[0]})
ok&=eq(C2[('F','S')],{k:-v for k,v in K.items() if k[2]})
ok&=eq(C2[('S','S')],{k:v for k,v in K.items() if k[0] and k[2]})
print('d',d,'one-polynomial form holds:',ok,'| all labels D0^0 D3^2:',all(k[4:6]==(0,2) for p in C2.values() for k in p),'| symmetric:',eq(K,sw8(K)),'| terms',len(K))
if d=='4':
    for k,v in sorted(K.items()):
        if (k[0],k[1],k[6])>=(k[2],k[3],k[7]):
            c_=(v.v+PP//2)%PP-PP//2; assert c_%768==0; print(c_//768, k[:4]+k[6:], '' if (k[0],k[1],k[6])==(k[2],k[3],k[7]) else '+ (1<->2)')
