"""Which truncation rule does the engine's two-soft letter use?  Test object 2 k1.k2 [3,1,1] = [3,1,0]-[2,1,1]-[3,0,1] (exact), true order 1, each piece order 0."""
import os
from sh import *; from uv import IRel
V,m2=geo('2a'); nu=[1,1,0,3,1,1,0,0,0]
lab=lambda i,j,k,c:((1,1,0,i,k,j,0,0,0),(c,))      # [i,j,k]: D1=line3, D2=line5, D12=line4
obj={'[3,1,0]':[lab(3,1,0,1)],'[2,1,1]':[lab(2,1,1,1)],'[3,0,1]':[lab(3,0,1,1)],'sum = 2k1.k2[3,1,1]':[lab(3,1,0,1),lab(2,1,1,-1),lab(3,0,1,-1)],'control, wrong sign':[lab(3,1,0,1),lab(2,1,1,-1),lab(3,0,1,1)],
 'Z = [3,0,1]-[3,1,0]+[2,1,1]+sum':[]}
for n,N in obj.items():
    if not N: continue
    f=lift('t',N,V,m2,nu); f.L=[l for l in f.L if l!=2]; D=IRel(f,(0,1),(3,4,5)); f.L=sorted(f.L+[2]); r=[]
    for seed in (1,2,3):
        rr,al,_=raw(f,(D,),[0]*9,seed,2,(1,)*9); r.append(None if rr is None else rr[0])
    w=[-2,-2,0,-1,-1,-1,0,0,0]; r2=[]
    for seed in (1,2,3):
        rr,al,_=raw(f,(),w,seed,6,(1,)*9); r2.append(None if rr is None else rr[0]-6)
    print('d',DIMD,n,'| letter T_D (None = zero):',r,'| order of the density on the D ray, up to a common shift:',r2)
