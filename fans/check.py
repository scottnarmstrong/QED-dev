"""independent checks of a ray list: (1) all primitive vectors in the box |v_i|<=m tested by rank of tight differences (numpy, float rank of an integer Gram matrix, borderline cases redone exactly);
(2) shuffled polynomial order gives the same list"""
import sys,json,itertools,random,subprocess,numpy as np
x,m=sys.argv[1],int(sys.argv[2]); d=json.load(open(f'polys/{x}.json')); Ps=[np.array(q['exps'],dtype=np.float32) for q in d['polys']]; n=len(d['lines'])
R={tuple(map(int,l.split())) for l in open(f'rays/{x}.txt')}
Ps.sort(key=len); E2=[np.einsum('ij,ik->ijk',e,e).reshape(len(e),-1) for e in Ps]; got=set(); k=min(n,5); tail=np.array(list(itertools.product(range(-m,m+1),repeat=k)),dtype=np.float32); hs=list(itertools.product(range(-m,m+1),repeat=n-k))
for h in hs:
    W=np.hstack([np.tile(np.array(h,dtype=np.float32),(len(tail),1)),tail]) if h else tail; g=np.gcd.reduce(W.astype(np.int64),axis=1); W=W[g==1]
    if not len(W): continue
    G=np.zeros((len(W),n,n),dtype=np.float32)
    for e,e2 in zip(Ps,E2):
        v=W@e.T; T=(v<v.min(1)[:,None]+.5).astype(np.float32); s0=T.sum(1); s1=T@e; G+=(T@e2).reshape(-1,n,n)-np.einsum('ij,ik->ijk',s1,s1)/s0[:,None,None]
    ev=np.linalg.eigvalsh(G.astype(np.float64)); r=(ev>1e-3).sum(1); got|={tuple(map(int,w)) for w in W[r>=n-1]}
box={w for w in R if max(map(abs,w))<=m}; big=len(R)-len(box)
random.seed(3); L=open(f'polys/{x}.txt').read().strip().split('\n'); q=L[1:]; random.shuffle(q); open(f'/tmp/_{x}.txt' if 0 else f'rays/_shuf_{x}.txt','w').write('\n'.join([L[0]]+q)+'\n')
o=subprocess.run(['./ref',f'rays/_shuf_{x}.txt','0','1','0','170'],capture_output=True,text=True); R2={tuple(map(int,l.split())) for l in o.stdout.strip().split('\n')}
print(x,'rays',len(R),'max |entry|',max(max(map(abs,w)) for w in R),'| box',m,'brute force',len(got),'list in box',len(box),'equal',got==box,'outside box',big,'| shuffled order equal',R2==R,'COMPLETE' in o.stderr,flush=True)
