# exact system over Q: A_0,A_1,A_2 and the coefficients of the target, from pt/x{T}.{m}
import pickle,sys,collections
from asm import X,INF
from recon import *
from fractions import Fraction as Fr
Z=X(0,INF,INF); MS=[int(x) for x in sys.argv[1].split(',')]; TS=list(range(1001,1025)); KA=min(3,len(MS))
RA,RC=pickle.load(open('sys.pkl','rb'))
P={(T,m):pickle.load(open('pt/x%d.%d'%(T,m),'rb')) for T in TS for m in MS}
def interp(ys,Q):
    n=len(TS);c=ys[:]
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(TS[i]-TS[i-j],-1,Q)%Q
    dg=max([i for i in range(n) if c[i]],default=-1)
    p=[0]
    for i in range(dg,-1,-1): p=[((p[k-1] if k else 0)-TS[i]*(p[k] if k<len(p) else 0))%Q for k in range(len(p)+1)]; p[0]=(p[0]+c[i])%Q
    while p and p[-1]==0:p.pop()
    return p,n-1-dg
def denq(coeffs):
    d=nmod_poly(coeffs,q);den={}
    for z in PT:
        while d.degree()>0 and int(d(nmod(z,q)))==0: d=d//nmod_poly([-z%q,1],q);den[z]=den.get(z,0)+1
    assert d.degree()==0; return den
MARG=11; SM=sorted({2**a*3**b*5**c*7**d for a in range(14) for b in range(5) for c in range(3) for d in range(2)}); SM=[x for x in SM if x<2**16]; CD=collections.defaultdict(list)
bits=collections.defaultdict(collections.Counter); spare=99
def one(what,key,o,vals,den):
    """vals: digit o at the points, (value, e)"""
    global spare
    e=min(x[1] for x in vals);Q=q**e; ys=[x[0]%Q for x in vals]
    if not any(ys): return None
    ys=[y*__import__('math').prod((T-z)**m for z,m in den.items())%Q for y,T in zip(ys,TS)]
    p,s=interp(ys,Q); spare=min(spare,s)
    if what=='A': r=[rat(x,Q) if x else Fr(0) for x in p]
    else: # one common denominator for the whole numerator
        for D in SM:
            n=[x*D%Q for x in p]; n=[x-Q if 2*x>Q else x for x in n]; b=max(map(abs,n))
            if b*b.bit_length()**0<Q>>MARG: break
        else: raise Exception(('no common denominator',what,key,o,e))
        r=[Fr(x,D) for x in n]; CD[o,e].append((b.bit_length(),D.bit_length()))
    for x in r: bits[what,o,e][max(abs(x.numerator),x.denominator).bit_length()//4*4]+=1
    return r,den
def gden(ys): # denominator from the values modulo q
    return ratT(TS,ys,1)[1]
A=[{} for _ in range(3)];C={}
keys=set().union(*[set(p[0]) for p in P.values()])
for k in keys:
    dg=[digits([X(*P[T,m][0][k]) if k in P[T,m][0] else Z for m in MS],0,MS) for T in TS]
    for o in range(KA):
        if k in RA[o]:
            r=one('A',k,o,[x[o] for x in dg],denq(RA[o][k][1])); 
            if r: A[o][k]=r
        else: assert not any(x[o][0]%q for x in dg)
for k in set().union(*[set(p[1]) for p in P.values()]):
    v0=min(X(*p[1][k]).v for p in P.values() if k in p[1]); dg=[digits([X(*P[T,m][1][k]) if k in P[T,m][1] else Z for m in MS],v0,MS) for T in TS]
    for i in range(min(-v0+1,len(MS))):
        o=v0+i
        # denominators: taken from the finite part (common), other powers are contained
        den=denq(RC[-o][k,][1]) if o>-3 and (k,) in RC[-o] else {}
        if v0==-3: den=gden([x[i][0]%q for x in dg])
        r=one('C',k,o,[x[i] for x in dg],den)
        if r: C[k,o]=r
for k in sorted(CD): print('C',k,'largest (numerator bits, denominator bits)',sorted(CD[k])[-3:],'modulus',15*k[1],'largest denominators',sorted(d for _,d in CD[k])[-3:])
print('spare points at least',spare)
for k in sorted(bits,key=str): print(k,'bits of the coefficients',sorted(bits[k].items()),'modulus bits',15*k[2])
pickle.dump((A,C),open('sysQ.pkl','wb')); print({k:[str(x) for x in v[0]][:12] for k,v in C.items() if k[0]==0})
