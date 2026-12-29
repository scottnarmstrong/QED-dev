"""normcheck.py : target/w/d12456.d against my combination of w/A.d (w/comb.all, sets 1 2 4 5 6), label by label at a random d modulo 2^61-1"""
p=2**61-1; d0=918273645546372819; from collections import Counter,defaultdict
def ev(t): return sum(int(t[i+2].split('/')[0])*pow(int(t[i+2].split('/')[1]) if '/' in t[i+2] else 1,-1,p)*pow(d0,int(t[i]),p)*pow(d0+12345,int(t[i+1]),p) for i in range(0,len(t),3))%p
W=[]
for l in open('w/comb.all'): t=[int(x) for x in l.split()]; W.append({t[1+3*i]:t[2+3*i]*pow(t[3+3*i],-1,p)%p for i in range(t[0])})
names=[l.rstrip() for l in open('w/comb.all.names')]; use=[2,3,5,6,7]; print([names[i] for i in use]); w=defaultdict(int)
for i in use:
    for k,v in W[i].items(): w[k]+=v
A={}
for n,l in enumerate(open('../target/w/d12456.d')):
    if n%4000==0: t=l.split(); A[' '.join(t[1:16])]=ev(t[17:])
B=Counter(); src=defaultdict(set)
for l in open('w/A.d'):
    s=l.split(' ',17); k=' '.join(s[1:16])
    if k in A and int(s[0]) in w: B[k]=(B[k]+w[int(s[0])]*ev(s[17].split()))%p; src[k].add('bare' if int(s[0])<10 else 'product')
r=Counter()
for k in A:
    x=A[k]*pow(B[k],-1,p)%p if B[k] else None; r[(x if x is None or x<10**6 else ('1/%d'%pow(x,-1,p) if pow(x,-1,p)<10**6 else 'other')),'+'.join(sorted(src[k]))]+=1
print('labels',len(A),'ratio d12456 / mine:',dict(r))
