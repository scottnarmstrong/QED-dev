"""The three symmetrized coefficient rows of the electron line, exactly, as rational functions of the
three squared photon momenta. Writes algebra.json in the current directory."""
import itertools, json
import electron_forms as forms
import loop_masters as masters
from flint import fmpq_mpoly_ctx
K=fmpq_mpoly_ctx.get(('a','b','c'))
one=K.constant(1)
class Rat:
    def __init__(self,n,d=one):
        if isinstance(n,Rat):
            self.n=n.n; self.d=n.d; return
        n=n*one; d=d*one
        g=n.gcd(d)
        self.n=n/g; self.d=d/g
        u=self.d.leading_coefficient()
        if u!=1: self.n=self.n/u; self.d=self.d/u
    def __add__(x,y):
        y=Rat(y)
        if x.d==y.d:return Rat(x.n+y.n,x.d)
        return Rat(x.n*y.d+y.n*x.d,x.d*y.d)
    __radd__=__add__
    def __mul__(x,y):
        y=Rat(y)
        return Rat(x.n*y.n,x.d*y.d)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=Rat(y)
        return Rat(x.n*y.d,x.d*y.n)
    def __rtruediv__(x,y):return Rat(y)/x
    def __neg__(x): return Rat(-x.n,x.d)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y): return (-x)+y
    def __pow__(x,k):return Rat(x.n**k,x.d**k)
    def __eq__(x,y):
        y=Rat(y); return x.n==y.n and x.d==y.d
    def pm(x,order):
        g=[K.gen(i) for i in order]
        return Rat(x.n.compose(*g),x.d.compose(*g))
def dot(x,y):
    return [sum(t*v for t,v in zip(x,z)) for z in zip(*y)]
def swap(x,order):
    return [x[j].pm(order) for j in [0]+[order.index(i)+1 for i in range(3)]+[4]]
def avg(x,ps):return [sum(z) for z in zip(*(swap(x,p) for p in ps))]
def build():
    a,b,c=map(Rat,K.gens()); L=masters.loops(a,b,c,Rat(1))
    X,A,B,O=[dot(f(a,b,(a+b-c)/2),L) for f in [forms.certX,forms.certA,forms.certB,forms.certO]]
    # scale factors 1, sigma_i-1, X_{jk}
    R=avg(O,itertools.permutations(range(3)))
    S=avg([u+v for u,v in zip(A,swap(B,[1,0,2]))],[[0,1,2],[0,2,1]])
    T=avg([x-2*b*u-2*a*v-a*b*w for x,u,v,w in zip(X,A,B,O)],[[0,1,2],[1,0,2]])
    return [R,S,swap(T,[1,2,0])]
def dump(t):
    return [[list(map(int,m))+[int(c.p),int(c.q)] for m,c in p.terms()] for p in (t.n,t.d)]
def rd(t):
    from flint import fmpq
    return Rat(*(K.from_dict({tuple(e[:3]):fmpq(*e[3:]) for e in P}) for P in t))
def read():
    return [[rd(t) for t in row] for row in json.load(open('algebra.json'))]
if __name__=='__main__':
    result=build()
    with open('algebra.json','w') as out: json.dump([[dump(t) for t in row] for row in result],out)
