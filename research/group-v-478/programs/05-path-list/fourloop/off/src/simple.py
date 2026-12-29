"""simple.py OUT DOTS NUM SUM: all labels of the sectors of secs3.txt with at most so many dots/numerators, one random combination; also w/none.allowed"""
import sys,random; sys.path.insert(0,'src')
from cand import *
Hs,rec,(NF,L,N,n0)=readmap('w/hosts.map'); random.seed(3); o=open(sys.argv[1],'w'); R,S,Q=map(int,sys.argv[2:5])
secs=[tuple(map(int,l.split())) for l in open('w/secs3.txt')]
for f,m in secs:
    on=[a for a in range(n0) if m>>a&1]; off=[a for a in range(N) if a not in on]
    for r in range(R+1):
        for s in range(S+1):
            if r+s>Q: continue
            for x in cwr(on,r):
                for y in cwr(off,s):
                    e=[int(a in on) for a in range(N)]
                    for a in x: e[a]+=1
                    for a in y: e[a]-=1
                    print(1,f,*e,1,0,0,random.randrange(1,2**31),file=o)
reps=sorted({(c,d) for a,b,c,d,X in rec}); open('w/none.allowed','w').write('\n'.join('%d 0'%(f<<12|m) for f,m in reps)+'\n')
