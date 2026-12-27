"""The solution of a reduction modulo a power of d-4, the input of cut.py.

usage: python low.py IN.wire N OUT.sol
IN.wire is the output of cert.py for a family without the variable U. All multipliers are rebuilt
exactly, written in y = d - 4, and kept modulo y^N. For every multiplier the exact factorization
(product of prime factors of the common denominator) * integer * rest is kept as well, with the rest
modulo y^N. Polynomials are dicts (power of T, power of y) -> coefficient.
"""
import json,pickle,sys
from cert import R,unit,zero,decode_poly,stats
from emit import unzig,BIAS
def load(wire,N=9):
    """denominator, multipliers of all rows, rows as dicts index vector -> coefficient"""
    info=json.load(open(wire));P=[decode_poly(p) for p in info['primes']];x=R.gens()
    unlab=lambda l:tuple((l>>(4*i)&15)-BIAS for i in range(N))
    codes=[sum(((c>>(6*i)&63)-32)*(unit if i==0 else x[i-1]) for i in range(4)) for c in info['codes']]
    fac=[]
    for f in info['factors']:
        r=R.constant(unzig(f&((1<<64)-1)))
        for i,p in enumerate(P):r*=p**((f>>64)>>(4*i)&15)
        fac.append(r)
    Y=[decode_poly(b>>112)*unzig(b>>16&((1<<96)-1))*fac[b&65535] for b in info['base']]
    rows=[{} for _ in info['rows']]
    def entries(a):
        k=unlab(a&((1<<36)-1))
        for i in range(a>>36&255):e=a>>(44+24*i)&0xffffff;yield k,e&65535,codes[e>>16]
    for l in info['layers']:
        for a in l:
            es=list(entries(a));_,i,c=es[0];assert i==len(Y);v=zero
            for k,j,b in es:
                rows[j][k]=b
                if j!=i:v-=b*Y[j]
            q=v/c;assert q*c==v;Y.append(q)
    for a in info['rest']:
        v=zero
        for k,j,b in entries(a):rows[j][k]=b;v+=b*Y[j]
        assert not v
    return info,fac[0],Y,rows
def main(wire,N,out):
    info,q,Y,rows=load(wire);x=R.gens();nT=sum(r[0]=='T' for r in info['rows']);nM=sum(r[0]=='M' for r in info['rows'])
    stats('loaded');primes=[a for a,_ in q.factor()[1]]
    assert 'd - 4' in map(str,primes)
    def low(p,N=N):
        r={}
        for (i,j,k),c in p.compose(x[0]+4,x[1],x[2]).to_dict().items():
            assert k==0
            if i<N:r[int(j),int(i)]=int(c)
        return r
    def fact(y):
        f=q.gcd(y);a=y/f;c=a.content();a=a/c;e=[]
        for p in primes:
            l=0
            while True:
                g,r=divmod(f,p)
                if r:break
                f=g;l+=1
            e.append(l)
        assert f.is_constant();return e,int(c)*int(f(0,0,0)),low(a)
    F=[None]*nT+[fact(y) for y in Y[nT:]];stats('factored')
    co=lambda c:tuple(int(c.to_dict().get(m,0)) for m in ((0,0,0),(1,0,0),(0,1,0)))
    pickle.dump(dict(name=info['name'],N=N,q=low(q),primes=[low(a,10**9) for a in primes],names=[str(a) for a in primes],
        F=F,tg=[low(y/q,10**9) for y in Y[:nT]],Y=[None]*nT+[low(y) for y in Y[nT:]],
        rows=[{k:co(c) for k,c in r.items()} for r in rows],nT=nT,nM=nM,meta=info['rows']),open(out,'wb'))
    stats('written',out)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),sys.argv[3])
