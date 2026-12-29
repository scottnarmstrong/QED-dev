"""cls.py: explicit polynomials (over Z, in h=(d-4)/2 and M=1/z) of all classes; cls.pkl: name -> (kind, polynomial {(i,j):c}), and the sets of the tests"""
import re
s=open('an.py').read(); s=s[:s.index("lab={k[1]:v")]
import sys; sys.argv=['x','ent']; exec(s)
from flint import fmpz_mat,nmod_poly,fmpz_mpoly_ctx,Ordering
C=fmpz_mpoly_ctx.get(('h','M'),Ordering.lex); M0=1388; H0=1234567890123457%P
def pol(f): return nmod_poly([(-f[0]*pow(f[1],P-2,P))%P,1],P) if f[0]!='deg' else nmod_poly(list(f[2]),P)
def fit(a,b,x0,y0):
    da,db=a.degree(),b.degree(); mon=[(x,y) for x in range(da+1) for y in range(db+1)]; n=len(mon); ra=[nmod_poly([0]*x+[1],P)%a if da else None for x in range(da+1)]; rb=[nmod_poly([0]*y+[1],P)%b if db else None for y in range(db+1)]; eq=[]
    for c in range(da): eq.append([int(ra[x][c])*pow(M0,y,P)%P for x,y in mon])
    for c in range(db): eq.append([int(rb[y][c])*pow(H0,x,P)%P for x,y in mon])
    K=2**80; m=len(eq); B=[[int(i==j) for j in range(n)]+[K*eq[c][i] for c in range(m)] for i in range(n)]+[[0]*n+[K*P*int(c==d) for d in range(m)] for c in range(m)]
    R=fmpz_mat(B).lll(); v=[int(R[0,j]) for j in range(n+m)]; w=[int(R[1,j]) for j in range(n+m)]
    return ({k:c for k,c in zip(mon,v) if c} if not any(v[n:]) else None),max(map(abs,v[:n])),(max(map(abs,w[:n])) if not any(w[n:]) else None),sum(1 for _ in eq)*61/ n
G=collections.defaultdict(list)
for x,i in Id.items(): G[i].append(x)
out={}; badl=0
for i,v in G.items():
    if i=='e': out[i]={(1,0):1}; continue
    if i=='z': out[i]={(0,1):1}; continue
    a=nmod_poly([1],P); b=nmod_poly([1],P)
    for w,f in v:
        if w==0: a*=pol(f)
        else: b*=pol(f)
    q,m,m2,bits=fit(a,b,0,0); its=sum(len(occ[x]) for x in v[:1])
    if q is None: print('NO FIT',i,a.degree(),b.degree(),its); badl+=1; continue
    ff=C.from_dict(q).factor()[1]; ok=(a.degree()+b.degree()>0) and (m2 is None or m2>1000*m or True)
    out[i]=q
    print(str(i)[:28],'deg',a.degree(),b.degree(),'items',its,'largest',m,'next',m2,'expected %.0f bits'%bits,'IRREDUCIBLE' if len(ff)==1 and ff[0][1]==1 else 'FACTORS '+' | '.join(str(f) for f,_ in ff), str(C.from_dict(q))[:150])
print('classes',len(G),'polynomials',len(out),'without',badl); pickle.dump(out,open('cls.pkl','wb')); pickle.dump({str(k):v for k,v in Id.items()},open('id.pkl','wb')); pickle.dump(Id,open('Id.pkl','wb'))
