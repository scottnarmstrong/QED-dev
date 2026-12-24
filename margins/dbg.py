exec(open('chk2.py').read().split("rng=random.Random(3)")[0])
print(p,all(((g[a]@g[b]+g[b]@g[a]-2*(a==b)*met[a]*E4)%p==0).all() for a in range(4) for b in range(4)))
F=setE('j');rng=random.Random(1)
# is each of y1,y2,t1 and label rotation invariant? rotate spatial axes cyclically
rng=random.Random(1);res=[0,0,0];l=one(F,9,rng);print(res,l)
class R:
    def __init__(s,a): s.a=iter(a)
    def randrange(s,p): return next(s.a)
rng=random.Random(1);K=[[rng.randrange(p) for _ in range(4)] for _ in range(3)]
res=[0,0,0];l=one(F,9,R([x for k in K for x in (k[0],k[2],k[3],k[1])]));print(res,l)
