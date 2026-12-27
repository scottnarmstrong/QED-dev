"""Which Taylor data the start values need."""
from denoms import *
from flint import fmpz_mpoly_ctx
X=fmpz_mpoly_ctx.get(('d','s'))
w=[c for c in a['certs'] if c['name']=='word'][0]
def bys(Pl):
    o={}
    for i,j,c in Pl: o.setdefault(j,{})[i]=o.get(j,{}).get(i,0)+int(c)
    return {j:P([m.get(i,0) for i in range(max(m)+1)]) for j,m in o.items() if any(m.values())}
low=lambda Pl:min(bys(Pl))
inv={i:L for L,i in ix.items()}
R=[]
for c in old:
    q=bys(c['q']); R.append((q,{ix[key(m[0],m[1])]:bys(m[2]) for m in c['mast'] if bys(m[2])},c['h']))
Wq=bys(w['q']); Wm={ix[key(m[0],m[1])]:bys(m[2]) for m in w['mast'] if bys(m[2])}
def cont(p,q):
    return p.gcd(q)
sec=lambda i:inv[i][0]
blocks={}
for i in range(36): blocks.setdefault(sec(i),[]).append(i)
v=lambda D:min(D)
wq=v(Wq)
need={i:9+wq-v(Wm[i]) if i in Wm else 0 for i in range(36)}
own={}
order=[];left=set(blocks); lowb={b:{sec(j) for i in I for j in R[i][1]}-{b} for b,I in blocks.items()}
while left:
    f=sorted(b for b in left if not lowb[b]&left); assert f; order+=f; left-=set(f)
for b in reversed(order):
    I=blocks[b]; M=max(need[i] for i in I)
    for i in I:
        q,m,h=R[i]; o=min([v(q)]+[v(m[j]) for j in I if j in m]); own[i]=o
        for j in m:
            if sec(j)!=b: need[j]=max(need[j],M+o-v(m[j]))
    for i in I: need[i]=M
if __name__=='__main__':
    print('power of s in q of the word',wq,'word',{i:(v(m)) for i,m in Wm.items()})
    print('order',order); print('need',need); print('own power',{i:x for i,x in own.items() if x})
    print('available',{i:min(12-m['scale'][1] for m in tab[inv[i]].values()) for i in range(36)})
    print('total entries',sum(n+1 for n in need.values())*3)
    for i in range(36):
        q,m,h=R[i]; g=P([0])
        for D in [q]+list(m.values()):
            for x in D.values(): g=g.gcd(x)
        if g.degree()>0: print('row',i,'common factor',g.factor())
