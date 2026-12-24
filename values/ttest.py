import sys,itertools,random; sys.argv=['x','1']; exec(open('gen.py').read().split("from fractions")[0]); import numpy as np
s=[np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]; I=np.eye(2); O=0*I
g=[np.block([[I,O],[O,-I]])]+[np.block([[O,a],[-a,O]]) for a in s]; me=[1,-1,-1,-1]
def ex(w):
    ls=[x for x in set(w) if x!='p']; t=0
    for v in itertools.product(range(4),repeat=len(ls)):
        d=dict(zip(ls,v)); M=np.eye(4,dtype=complex); c=1
        for x in v: c*=me[x]
        for x in w: M=M@(g[0] if x=='p' else g[d[x]])
        t+=c*np.trace(M)/4
    return t.real
r=random.Random(1)
for _ in range(25):
    w=[0,0,1,1,2,2]+['p']*r.choice((0,2,4)); r.shuffle(w); a,b=ex(w),tr(canon(w)); print(w,a,b,'' if abs(a-b)<1e-9 else 'BAD')
