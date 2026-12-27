"""Samples the system in K at points modulo a prime.  Usage: sample_system.py FIRST LAST TAG; writes samples_TAG_FIRST.pkl."""
import sys,pickle
from system_basis import *
i0,i1,tag=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; out={}
LO,HI,ML=-3,5,-4
cols=rng(COMP,LO,HI,ML); base=[m for m in sorted(rng(COMP,LO-1,HI,ML-1),key=cost2) if conv1(m)]
one=[m for m in base if m[0] in('1','JK')]
M1,M2,M3=(('M',-1),),(('M',-2),),(('M',-3),)
second={'a':('F',0,M2),'b':('N',0,M2),'c':('E',0,M3)}[tag[0]]
pre=['E0',('E',0,M1),second,('N',0,M1),('N',0,(('L',-1),)),('E',1,()),('E',1,M1),('N',1,()),('N',1,M1),('F',1,M1)]
if tag[1:]=='J': pre=pre[:-1]+[('E',1,M2)]
forms=one+pre+[X]+[m for m in base if m not in one+pre]
if __name__=='__main__':
    for i in range(i0,i1):
        K=(1000003*(i+7)**3+12345*i+987654321987)%p; out[K]=Sys(K,npt=60).close(cols,forms,show=False)
    pickle.dump(out,open('samples_%s_%d.pkl'%(tag,i0),'wb'))
