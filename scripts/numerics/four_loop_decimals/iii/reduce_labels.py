"""Exact reductions of many labels of one pair, each modulo (d-4)^N, with common relations.

usage: python reduce_labels.py DIR/NAME N OUTDIR LABELFILE
Reads NAME.in, NAME.eq, NAME.sym, and the labels in LABELFILE.
Writes OUTDIR/LABEL.pkl for each label: q, prime factors of q, masters, multipliers of the relations.
A relation is named by (index vector, number of the operator) or (index vector, equal index vector).
MASTERS in the environment: index vectors that should remain, as in cert.py.
"""
import json,pickle,sys
import cert as s
from cert import *
P,N,OUT=sys.argv[1],int(sys.argv[2]),sys.argv[3]
ops,z,_,seeds,_,_=read(P)
want=list(map(tuple,json.load(open(sys.argv[4]))))
rows={};hist={};rules={}
for t,(n,o,k) in enumerate(seeds):
    r,st=pivot(seed(ops,z,(n,o)),rows,None)
    if not r:continue
    j=max(r,key=key);g=gcds(r.values())
    if r[j].leading_coefficient()<0:g=-g
    rows[j]=divide(r,g);hist[j]=(st,g);rules[j]=(n,o)
stats('relations',len(seeds),'pivots',len(rows))
x=R.gens();d4=x[0]-4
def low(p,N=N):
    r={}
    for (i,j,k),c in p.compose(x[0]+4,x[1],x[2]).to_dict().items():
        assert k==0
        if i<N:r[int(j),int(i)]=int(c)
    return r
co=lambda c:tuple(int(c.to_dict().get(m,0)) for m in ((0,0,0),(1,0,0),(0,1,0)))
for t in want:
    v={t:unit,():-unit};r,st=pivot(v,rows,None);q=-r.pop(());w={}
    u,V=undo(st,-unit,q,w);assert u==-V;W={}
    for j in reversed(rows):
        if j not in w:continue
        a,b=w.pop(j);h,g=hist[j];u,v=undo(h,a,b*g,w);bump(W,rules[j],u,v)
    assert not w
    den,_=clear(W)
    for a in r.values():f=q/q.gcd(a);den=den*(f/den.gcd(f))
    y={k:u*(den/v) for k,(u,v) in W.items()};m={k:(a*den)/q for k,a in r.items()}
    # exact check, independent of the elimination
    v={t:den}
    for n,a in m.items():add(v,n,-a)
    ent=0;rel={}
    for k,a in y.items():
        c=seed(ops,z,k);ent+=len(c);rel[k]={n:co(b) for n,b in c.items()}
        for n,b in c.items():add(v,n,-b*a)
    assert not v
    # no common factor
    g=den
    for a in list(m.values())+list(y.values()):
        g=g.gcd(a)
        if g.is_constant():break
    g=g if g.is_constant() else g
    c=0
    for a in [den]+list(m.values())+list(y.values()):c=math.gcd(c,int(a.content()))
    if not g.is_constant():
        g=g/g.content();den=den/g;y={k:a/g for k,a in y.items()};m={k:a/g for k,a in m.items()}
        c=0
        for a in [den]+list(m.values())+list(y.values()):c=math.gcd(c,int(a.content()))
    if c>1:den=den/c;y={k:a/c for k,a in y.items()};m={k:a/c for k,a in m.items()}
    pr=[a for a,_ in den.factor()[1]]
    if d4 not in pr:pr.append(d4)
    def fact(a):
        f=den.gcd(a);b=a/f;c=b.content();b=b/c;e=[]
        for p in pr:
            l=0
            while True:
                g,rr=divmod(f,p)
                if rr:break
                f=g;l+=1
            e.append(l)
        assert f.is_constant();return e,int(c)*int(f(0,0,0)),low(b)
    lq=low(den);r4=min(i for _,i in lq)
    D=dict(label=t,N=N,q=lq,r=r4,primes=[low(a,10**9) for a in pr],names=[str(a) for a in pr],
        M={k:(low(a),fact(a)) for k,a in m.items()},Y={k:(low(a),fact(a)) for k,a in y.items()},rel=rel,
        maxd=max(int(a.degrees()[0]) for a in [den]+list(m.values())+list(y.values())))
    nm=''.join(map(str,t));pickle.dump(D,open(f'{OUT}/{nm}.pkl','wb'))
    stats(nm,'relations',len(y),'entries',ent,'order of q',r4,'masters',len(m),'degree in d',D['maxd'],'factors',[str(a) for a in pr][:12])
stats('done')
