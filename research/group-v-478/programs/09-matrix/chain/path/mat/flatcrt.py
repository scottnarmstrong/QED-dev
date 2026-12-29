"""flatcrt.py M.pkl OUT.pkl NPROC IN1.pkl IN2.pkl .. : the rows of flatt.py for several primes -> rational numbers (the last prime is only a check) -> test r' + r A = 0 over Q as identities of polynomials in every column. OUT: list of {function: (numerator, denominator)}, whole numbers for M^0, M^1, .., no common factor."""
import sys,pickle,math,multiprocessing as mp; from flint import nmod_mat,fmpz_poly
A=pickle.load(open(sys.argv[1],'rb')); NP=int(sys.argv[3]); I=[pickle.load(open(f,'rb')) for f in sys.argv[4:]]; K=len(I[0]['form']); assert all(x['form']==I[0]['form'] and x['used']==I[0]['used'] for x in I),'the forms differ between primes'
P=[x['p'] for x in I]; ck=P[-1]; PR=P[:-1]; mod=math.prod(PR); CR=[mod//p*pow(mod//p,-1,p)%mod for p in PR]; B=math.isqrt(mod//2); F=[fmpz_poly(f) for f in I[0]['used']]; row={}
for (i,j),(a,b) in A.items(): row.setdefault(i,{})[j]=(fmpz_poly(a),fmpz_poly(b))
def rat(x):
    r0,r1,s0,s1=mod,x%mod,0,1
    while r1>B: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return (r1,s1) if s1>0 else (-r1,-s1)
def one(a):
    g=I[0]['form'][a]; q={}; wrong=0
    for j in g:
        v=[x['solutions'][a][j] for x in I]
        q[j]=[rat(sum(w*c for w,c in zip(t,CR))) for t in zip(*v[:-1])]; wrong+=sum((u-w*y)%ck!=0 for (u,y),w in zip(q[j],v[-1]))
    if wrong: return a,None,'more primes needed: %d numbers wrong'%wrong,0,0,0
    L=math.lcm(*[y for l in q.values() for _,y in l]); z={j:[u*(L//y) for u,y in l] for j,l in q.items()}; h=math.gcd(*[u for l in z.values() for u in l]); big=max(abs(u//h).bit_length() for l in z.values() for u in l); r={}
    for j,(d,ex) in g.items():
        nu=fmpz_poly([u//h for u in z[j]]); de=fmpz_poly([1])
        for f,e in zip(F,ex): de*=f**e
        r[j]=(nu,de)
    T={}
    for j,(n,d) in r.items():
        T.setdefault(j,[]).append((n.derivative()*d-n*d.derivative(),d*d))
        for k,(u,w) in row.get(j,{}).items(): T.setdefault(k,[]).append((n*u,d*w))
    bad=0
    for k,l in T.items():
        D=fmpz_poly([1])
        for _,d in l: D=D*(d//D.gcd(d))
        s=fmpz_poly([0])
        for n,d in l: s+=n*(D//d)
        bad+=s!=0
    return a,{j:([int(c) for c in n.coeffs()],[int(c) for c in d.coeffs()]) for j,(n,d) in r.items()},bad,len(T),big,max(n.degree() for n,_ in r.values())
if __name__=='__main__':
    with mp.get_context('fork').Pool(NP) as Q: O=Q.map(one,range(K),chunksize=1)
    for x in O:
        if x[1] is None: print('row',x[0],x[2])
    ok=[x for x in O if x[1] is not None]; print('primes',len(PR),'+ 1, rows',K,'with rational numbers',len(ok),'; tested over Q, columns not zero:',sum(x[2] for x in ok),'of',sum(x[3] for x in ok),'; largest bits',max(x[4] for x in ok),'degree of a numerator',max(x[5] for x in ok))
    if len(ok)==K: pickle.dump([x[1] for x in O],open(sys.argv[2],'wb'))
    sys.exit(len(ok)!=K or any(x[2] for x in ok))
