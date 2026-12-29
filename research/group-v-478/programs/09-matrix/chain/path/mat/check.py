"""check.py DIR REF.npy q num den : matrices at the one mass M = num/den for many primes -> rational numbers (last prime of primes.txt only checks) -> modulo q against the reference matrix, entry by entry and zero by zero"""
import sys,os,math,numpy as np,collections
D,RF,q,a,b=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); PR=[]; T={}
for p in map(int,open('primes.txt')):
    f='%s/%d.%d.out'%(D,p,a*pow(b,-1,p)%p)
    if os.path.exists(f):
        PR.append(p)
        for l in open(f): i,j,v=l.split(); T.setdefault((int(i),int(j)),{})[p]=int(v)
ck=PR.pop(); mod=math.prod(PR); CR=[mod//p*pow(mod//p,-1,p)%mod for p in PR]; B=math.isqrt(mod//2); A=np.load(RF); c=collections.Counter(); bits=[]; S=set()
for k,v in T.items():
    S.add(k); x=sum(v.get(p,0)*w for p,w in zip(PR,CR))%mod; r0,r1,s0,s1=mod,x,0,1
    while r1>B: g=r0//r1; r0,r1,s0,s1=r1,r0-g*r1,s1,s0-g*s1
    if (r1-v.get(ck,0)*s1)%ck: c['too few primes']+=1; continue
    bits.append(max(r1.bit_length(),abs(s1).bit_length()))
    if s1%q==0: c['denominator divisible by q']+=1; continue
    c['equal' if r1*pow(s1,-1,q)%q==int(A[k])%q else 'DIFFERENT']+=1
N={(int(i),int(j)) for i,j in zip(*A.nonzero())}; bits.sort(); print('primes',len(PR),'+ 1, entries',len(T),dict(c),'; not zero in the reference only',len(N-S),'; here only',len(S-N),'; bits 50, 90, 99 percent, most',[bits[int(len(bits)*t)] for t in (.5,.9,.99)],bits[-1])
