"""frommat.py M.pkl [ROWS]: the matrix over Q in M = 1/z from path/mat (rec2.py: {(row, column): ([numerator M^0..], [denominator])}, derivative of the functions in M) -> w/AQ.pkl, the matrix of z d/dz of the functions times the power of M that makes them free of dimension, and w/factors.json, its denominators in z.
The functions and their powers come from w/B1.ix. ROWS: file with the numbers of the functions of M.pkl (rows and columns), if they are not the lines of w/B1.ix; functions that are not in w/B1.ix are left out, and the program stops if a row that stays needs one of them. Everything exact; every denominator must be a product of the factors."""
import sys,json,pickle,collections; from flint import fmpz_poly,fmpq,fmpq_poly
L=[l.split() for l in open('w/B1.ix') if l.strip()]; T=pickle.load(open(sys.argv[1],'rb')); ROW=[int(x) for x in open(sys.argv[2]).read().split()] if len(sys.argv)>2 else None; pos={int(l[0]):i for i,l in enumerate(L)}
# dimension: the integral of 4 loops in d = 4 with powers of sum a is M^(8 - a + number of numerators v.w)
mu=[8-sum(int(x) for x in l[6].split(','))+{'0':0,'C':1,'Q':2}[l[4]] for l in L]; FAC=[]; idx={}; A={}; low=collections.Counter(); X=fmpz_poly([0,1])
def fac(f):
    f=f if int(f[f.degree()])>0 else -f; k=tuple(int(c) for c in f.coeffs())
    if k not in idx: idx[k]=len(FAC); FAC.append(k)
    return idx[k]
fac(X)
for (r,j),(a,b) in T.items():
    i,j=(r,j) if ROW is None else (pos.get(ROW[r]),pos.get(ROW[j]))
    if i is None or not any(a): continue
    if j is None: raise SystemExit('the list is not closed: row %s'%L[i][0])
    if j>=len(L) or i>=len(L): raise SystemExit('row or column outside of the list: %d %d'%(r,j))
    if not any(a): continue
    # F = M^mu G; z d/dz = -M d/dM: entry = -M^(1-mu_i+mu_j) a(M)/b(M), M = 1/z
    s=1-mu[i]+mu[j]; n,d=len(a)-1,len(b)-1; p=fmpz_poly([-int(x) for x in reversed(a)]); q=fmpz_poly([int(x) for x in reversed(b)]); e=d-n-s     # a(1/z)/b(1/z) z^-s = z^(d-n-s) p/q
    if e>0: p*=X**e
    if e<0: q*=X**(-e)
    A[i,j]=(p,q)
for i in (range(len(L)) if ROW is None else [pos[r] for r in ROW if r in pos]):
    if mu[i]:
        p,q=A.get((i,i),(fmpz_poly([0]),fmpz_poly([1]))); p=p+mu[i]*q
        if p==0: A.pop((i,i),None)
        else: A[i,i]=(p,q)
o={}
for k in sorted(A):
    p,q=A[k]; g=p.gcd(q); p//=g; q//=g; c,fs=q.factor(); d=[]; lead=fmpq(int(c))
    for f,m in fs: t=fac(f); d+=[t]*m; lead*=int(f[f.degree()])**m
    o[k]=([fmpq(int(x))/lead for x in p.coeffs()],tuple(sorted(d)))     # denominators with leading coefficient 1
order=sorted(range(len(FAC)),key=lambda t:(len(FAC[t]),[abs(x) for x in FAC[t]],FAC[t])); new={t:n for n,t in enumerate(order)}
pickle.dump({k:([(int(c.p),int(c.q)) for c in cs],tuple(sorted(new[t] for t in d))) for k,(cs,d) in o.items()},open('w/AQ.pkl','wb')); json.dump([list(FAC[t]) for t in order],open('w/factors.json','w'))
use=collections.Counter(new[t] for cs,d in o.values() for t in set(d)); print('functions',len(L),'entries',len(o),'factors of the denominators in z:')
for n,t in enumerate(order): print(' ',n,FAC[t],'in',use[n],'entries, roots',[(round(float(r.real.mid()),4),round(float(r.imag.mid()),4)) for r,_ in fmpz_poly(list(FAC[t])).complex_roots()])
