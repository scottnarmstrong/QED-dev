"""coefQ478.py OUT PRC.. : coefficients of the 283 functions over Q at (d-4)^0 and the next 2 orders, from D/PRC/c.txt (unknowns belong to 8 times the function, so times 8); the last prime is only the test. OUT: number, coefficient at d=4"""
import sys
from math import isqrt
from fractions import Fraction as Q
Ps=[int(x) for x in sys.argv[2:]]; D={}
for c in Ps:
    L=open('D/%d/c.txt'%c).read().split('\n'); SH=int(L[0])
    for l in L[1:]:
        w=l.split()
        if w and int(w[0])<1000: D.setdefault(int(w[0])-1,{})[c]=[int(x)*8%(2**61-c) for x in w[2:]]
assert sorted(D)==list(range(1,284)); M=1
for c in Ps[:-1]: M*=2**61-c
E={c:(M//(2**61-c))*pow(M//(2**61-c),-1,2**61-c) for c in Ps[:-1]}; B=isqrt(M//2); K=3; bad=[0]*K; mb=[0]*K; db=[0]*K; R={}
for n in sorted(D):
    assert all(not any(D[n][c][:SH]) for c in Ps),('pole',n)
    for k in range(K):
        x=sum(E[c]*D[n][c][SH+k] for c in E)%M; a,z,s,u=M,x,0,1
        while z>B: g=a//z; a,z=z,a-g*z; s,u=u,s-g*u
        p=2**61-Ps[-1]; bad[k]+=(z-u*D[n][Ps[-1]][SH+k])%p!=0; q=Q(z,u); mb[k]=max(mb[k],abs(q.numerator).bit_length()); db[k]=max(db[k],q.denominator.bit_length())
        if k==0: R[n]=q
print('functions',len(R),'no poles; primes used',len(Ps)-1,'bits of the bound',B.bit_length(),'| failed at the test prime, orders 0..2:',bad,'| largest numerator bits',mb,'largest denominator bits',db,'| zero at d=4:',[n for n in R if R[n]==0])
with open(sys.argv[1],'w') as o:
    for n in sorted(R): print(n,R[n],file=o)
# comparison: basis/set1x.mod, last number of each block (sum of sets 1 2 4 5 6) times 16
def md(q,p): return q.numerator*pow(q.denominator,-1,p)%p
ok=[0,0]; tot=0; badl=[]
for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/set1x.mod')):
    if l.startswith('#') or not l.strip(): continue
    h,a,b=l.split('|'); n=int(h.split()[0]); tot+=1
    for i,(s,p) in enumerate(((a,65519),(b,65521))):
        g=md(R[n],p)==16*int(s.split()[-1])%p; ok[i]+=g
        if not g and n not in badl: badl.append(n)
print('comparison with the independent program: lines',tot,'equal modulo 65519:',ok[0],'modulo 65521:',ok[1],'different:',badl[:20])
import pickle
pickle.dump(R,open(sys.argv[1].replace('.txt','.pkl'),'wb')); print('written',sys.argv[1],'and .pkl:',len(R),'keys, zeros',sum(v==0 for v in R.values()))
