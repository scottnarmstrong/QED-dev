"""mast.py OUTFILE: masters found per sector against the independent count at generic p^2"""
import sys; sys.path.insert(0,'src')
from cand import *
from collections import Counter,defaultdict
Hs,rec,(NF,L,N,n0)=readmap('w/hosts.map'); rep={(a,b):(c,d) for a,b,c,d,X in rec}
gen={}
for l in open('../../ideas/check-count/sectors.tsv'):
    t=l.rstrip('\n').split('\t')
    if t[0][0]=='#': continue
    f,m=map(int,t[0].split(':')); gen[rep[f,((m&127)<<4)|(m>>7)]]=(int(t[2]),int(t[4]))
S=[tuple(map(int,l.split())) for l in open('w/secs3.txt')]
print('independent count in the sectors of set 3: shell',sum(gen.get(x,(0,0))[0] for x in S),'generic',sum(gen.get(x,(0,0))[1] for x in S))
def un(h):
    k=int(h,16); return tuple((k>>4*(N-1-a)&15)-6 for a in range(N))
M=defaultdict(set)
for l in open(sys.argv[1]):
    if l[0]=='M': t=l.split(); M[int(t[2])>>12,int(t[2])&4095].add(t[3])
rn=lambda e:(sum(x-1 for x in e if x>0),-sum(x for x in e if x<0))
d=Counter()
for x in S:
    a=M.get(x,set()); sm=[h for h in a if sum(rn(un(h)))<=2]; g=gen.get(x,(0,0))[1]; d[len(a)-g]+=1
    if len(a)!=g and len(sys.argv)>2: print(x,bin(x[1]).count('1'),'found',len(a),'small',len(sm),'known',g,sorted(Counter(rn(un(h)) for h in a).items()))
print('found minus known',sorted(d.items()))
if len(sys.argv)>3:
    reps=sorted({(c,d) for a,b,c,d,X in rec},key=lambda x:x[0]<<12|x[1])
    with open(sys.argv[3],'w') as o:
        for f,m in reps:
            a=sorted(h for h in M.get((f,m),()) if sum(rn(un(h)))<=2); print(f<<12|m,len(a),*a,file=o)
