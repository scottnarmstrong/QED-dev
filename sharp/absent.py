"""Soft order of UV terms along the ray of a soft letter, UV first, sharp factors taken outside. order > 0 : the soft letter of that term is zero."""
import sys
x,ufs=sys.argv[1],sys.argv[2].split(','); sys.argv=['scan.py',x,'1','0/1']
exec(open('scan.py').read().split("t0=time.time(); ps,specs")[0])
def expo(s,w,al): return 0,[0]*K        # exponentials stay outside
def ordspec(s,w): return 0
for q in [k for k in e if e[k].kind=='IR']:
    S=e[q].set; w=[0]*9
    for l in S: w[l]=-2 if l<3 else -1
    r={}
    for t in ufs:
        els_=() if t=='1' else tuple(e[c] for c in t); m=99
        for seed in (1,2,3):
            v,_=value([els_],tuple(w),seed); m=min([m]+[z[0] for z in v])
        r[t]=m
    print('RES f3'+x,'d',DIMD,'letter',q,'soft lines',sorted(S),'order of',r,flush=True)
