"""hsys.py SUB(SUB) OUT FACTORS...: change of functions H_i = F_i - a_i(z) F_p, one p for each factor q with residue of rank 1, so that only the equation of p keeps the factor q. exact over Q -> row/hsys_OUT.pkl, row/sys_OUT.json (integers, e_i H_i' = sum m_ij H_j)"""
from cfg import *
import sys,pickle,json,time; sys.path.insert(0,'src'); from blk import *; from math import lcm,gcd; t0=time.time(); sub,out=sys.argv[1:3]; facs=[fmpq_poly([int(c) for c in s.split(',')]) for s in sys.argv[3:]]; clo=pickle.load(open('row/clo.pkl','rb')); ix=clo[0] if sub==NB else clo[1]; n=len(ix); E={k:r for k,r in sub_(ix).items() if r[0]!=0}
def md(a,q): return divmod(a,q)[1]
def inv(a,q): g,s,t=a.xgcd(q); assert g.degree()==0; return md(s*(1/g[0]),q)
def stat(E,nm):
    D=[P1]*n
    for (i,j),(a,b) in E.items(): D[i]=D[i]*b//D[i].gcd(b)
    c=sum((a*(D[i]//b)).degree()+1 for (i,j),(a,b) in E.items()); print(nm,'entries',len(E),'coefficients',c,'degree of the leading polynomials up to',max(d.degree() for d in D)+1,'of the entries',max((a*(D[i]//b)).degree() for (i,j),(a,b) in E.items()),'%.0f s'%(time.time()-t0),flush=True); return D
stat(E,'start'); hist=[]
for q in facs:
    R={}
    for (i,j),(a,b) in E.items():
        c,r=divmod(b,q)
        if r==0: assert divmod(c,q)[1]!=0,'double pole'; R[i,j]=md(a*inv(md(c,q),q),q)
    if not R: print('factor',q,'does not occur'); continue
    rows=sorted({i for i,j in R}); cols=sorted({j for i,j in R}); best=None
    for p in rows:
        j0=next(j for j in cols if (p,j) in R and R[p,j]!=0); iv=inv(R[p,j0],q); a={i:md(R.get((i,j0),P0)*iv,q) for i in rows if i!=p}
        assert all(md(a[i]*R.get((p,j),P0)-R.get((i,j),P0),q)==0 for i in a for j in cols),'rank'
        cost=sum(x.degree()+1 for x in a.values() if x!=0)*1000+sum(int(abs(y)).bit_length() for x in a.values() for y in [x.denom()]+x.numer().coeffs())+3*len([1 for (i,j) in E if i==p])
        if best is None or cost<best[0]: best=(cost,p,a)
    _,p,a=best; a={i:x for i,x in a.items() if x!=0}; rp={j:r for (i,j),r in E.items() if i==p}
    for i,x in a.items():                                             # rows: H_i = F_i - a_i F_p ; z H_i' = A_i F - a_i A_p F - z a_i' F_p
        for j,r in rp.items(): E[i,j]=add(E.get((i,j),(P0,P1)),red(-x*r[0],r[1]))
        E[i,p]=add(E.get((i,p),(P0,P1)),(-X*x.derivative(),P1))
    col={}
    for (i,j),r in list(E.items()):
        if j in a and r[0]!=0: col[i]=add(col.get(i,(P0,P1)),red(r[0]*a[j],r[1]))   # F_j = H_j + a_j F_p
    for i,r in col.items(): E[i,p]=add(E.get((i,p),(P0,P1)),r)
    E={k:r for k,r in E.items() if r[0]!=0}; hist.append((q,p,a)); print('factor',q,'rows',len(rows),'kept in the equation of',p,'(line %d, label %s)'%(ix[p],L[ix[p]][0]),'still in rows',sorted({i for (i,j),(x,b) in E.items() if divmod(b,q)[1]==0}),'largest multiplier',max([str(x) for x in a.values()] or [''],key=len)[:80]); D=stat(E,'  after')
D=[P1]*n
for (i,j),(a,b) in E.items(): D[i]=D[i]*b//D[i].gcd(b)
cols=[dict(e=None,ent=[]) for _ in range(n)]; bits=0
for i in range(n):
    e=D[i]*X; row={j:a*(D[i]//b) for (k,j),(a,b) in E.items() if k==i}
    while e[0]==0 and all(p[0]==0 for p in row.values()): e=divmod(e,X)[0]; row={j:divmod(p,X)[0] for j,p in row.items()}
    m=1
    for p in [e]+list(row.values()): m=lcm(m,int(p.denom()))
    I=lambda p:[int((p[k]*m).p) for k in range(p.degree()+1)]
    g=0
    for p in [e]+list(row.values()):
        for c in I(p): g=gcd(g,c)
    Z=lambda p:[c//g for c in I(p)]; cols[i]['e']=[Z(e)]
    for j,p in row.items(): cols[j]['ent'].append([i,[Z(p)]]); bits=max(bits,max(abs(c).bit_length() for c in Z(p)))
for c in cols: c['ent'].sort()
json.dump(dict(N=n,K=1,o=[0]*n,cols=[dict(e=[[str(x) for x in p] for p in c['e']],ent=[[i,[[str(x) for x in p] for p in ps]] for i,ps in c['ent']]) for c in cols]),open('row/sys_%s.json'%out,'w')); pickle.dump(dict(ix=ix,hist=[([str(c) for c in q.coeffs()],p,{i:[str(c) for c in x.coeffs()] for i,x in a.items()}) for q,p,a in hist]),open('row/hsys_%s.pkl'%out,'wb'))
print('integers: largest',bits,'bits; file %.1f MB'%(__import__('os').path.getsize('row/sys_%s.json'%out)/1e6),'degree e',max(len(c['e'][0]) for c in cols)-1,'%.0f s'%(time.time()-t0))
