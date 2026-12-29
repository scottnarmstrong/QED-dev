"""consttest.py ROWS.pkl [LINES]: test of the start solutions with rows r that are constant along the path (r' + r A = 0, a list of {line j: (numerator, denominator)} in M = 1/z). r F must be the same at the start and at the end of the way, for every start solution.
LINES: numbers of the functions of ROWS.pkl in their order, if they are not the lines of w/B1.ix. First the rows are tested against w/AQ.pkl at two rational points, exactly. Then: values at the start against w/U_X_H.bin (t < 1), and w/N_0_-0.05.pkl against w/UN_XI_H.bin (t > 1, only the rows inside that system). What does not exist yet is left out."""
from cfg import *
import sys,glob; sys.path.insert(0,'src'); from blk import *; from fxio import *; from flint import arb,ctx,fmpz_poly; ctx.prec=330; n=NALL; pos={int(l[0]):i for i,l in enumerate(L)}
T=pickle.load(open(sys.argv[1],'rb')); IX=[int(x) for x in open(sys.argv[2]).read().split()] if len(sys.argv)>2 else [int(l[0]) for l in L]; mu=[8-sum(int(x) for x in l[6].split(','))+{'0':0,'C':1,'Q':2}[l[4]] for l in L]
R=[]; out=0
for r in T:
    if all(IX[j] in pos for j in r): R.append({pos[IX[j]]:(fmpq_poly([int(c) for c in a]),fmpq_poly([int(c) for c in b])) for j,(a,b) in r.items()})
    else: out+=1
A=sub_(range(n)); col={}
for (i,j),e in A.items():
    if e[0]!=0: col.setdefault(j,[]).append((i,e))
def at(r,z):          # row on the functions without dimension: r_j(M) M^mu_j at M = 1/z
    M=1/z; return {j:a(M)/b(M)*M**mu[j] for j,(a,b) in r.items()}
for z in (fmpq(71,83),fmpq(-13,29)):
    M=1/z; bad=0; k=0
    for r in R:
        s=at(r,z); d={j:-M*((a.derivative()*b-a*b.derivative())(M)/(b(M)*b(M))*M**mu[j]+a(M)/b(M)*mu[j]*M**(mu[j]-1)) for j,(a,b) in r.items()}          # z d/dz
        J={j for i in s for j in col if any(i==x for x,_ in col[j])} if False else set(d)|{j for (i,j) in A if i in s}
        for j in J: k+=1; bad+=d.get(j,fmpq(0))+sum((s[i]*e[0](z)/e[1](z) for i,e in col.get(j,()) if i in s),fmpq(0))!=0
    print('exact test at z =',z,': rows',len(R),'left out',out,'columns',k,'not zero',bad,flush=True)
def rd(fn,n):
    b=open(fn,'rb').read(); w=len(b)//n//80; return w,[[(dec(b[80*(i*w+j):80*(i*w+j)+40]),dec(b[80*(i*w+j)+40:80*(i*w+j)+80])) for j in range(w)] for i in range(n)]
def pk(fn,n): x=pickle.load(open(fn,'rb'))[0]; w=x[1]; v=[arb(y) for y in x[2]]; return w,[[(v[i*w+j],arb(0)) for j in range(w)] for i in range(n)]
def compare(name,p,q,z1,z2,ix):
    (w,F),(w2,G)=p,q; assert w==w2; no={i:a for a,i in enumerate(ix)}; mx=0.; big=0.; k=0; ar=lambda c:arb(int(c.p))/int(c.q)
    for r in R:
        if not all(j in no for j in r): continue
        k+=1; s1=at(r,z1); s2=at(r,z2)
        for c in range(w):
            u=[sum((ar(x)*F[no[j]][c][t] for j,x in s1.items()),arb(0)) for t in (0,1)]; v=[sum((ar(x)*G[no[j]][c][t] for j,x in s2.items()),arb(0)) for t in (0,1)]; t_=max([abs(float((ar(x)*G[no[j]][c][0]).mid())) for j,x in s2.items()]+[abs(float((ar(x)*F[no[j]][c][0]).mid())) for j,x in s1.items()]+[1e-99]); d=max(abs(float((a-b).mid())) for a,b in zip(u,v)); big=max(big,abs(float(u[0].mid()))); mx=max(mx,d/t_)
    print(name,'rows',k,'start solutions',w,'largest constant %.2e'%big,'largest difference, relative to the largest term %.1e'%mx,flush=True)
if os.path.exists('w/sol_above.txt'):
    Z0=open('w/sol_above.txt').readline().split('z = ')[1].split()[0]; q=lambda s:fmpq(int(s.replace('.','')),10**len(s.split('.')[1])); C=pickle.load(open('row/clo.pkl','rb')); f0='w/W0_%s.pkl'%Z0; fu=glob.glob('w/U_*.bin'); fn=glob.glob('w/UN_*.bin'); fm='w/N_0_-0.05.pkl'
    if fu: compare('below:',pk(f0,n),rd(fu[0],n),q(Z0),1-q(fu[0].split('_')[1]),C[0])if len(C[0])==n else compare('below:',(lambda p:(p[0],[p[1][i] for i in C[0]]))(pk(f0,n)),(lambda p:(p[0],[p[1][i] for i in C[0]]))(rd(fu[0],n)),q(Z0),1-q(fu[0].split('_')[1]),C[0])
    m=len(C[1])
    if os.path.exists(fm): compare('above, over the point 0:',pk('w/N_0_%s.pkl'%Z0,m),pk(fm,m),q(Z0),fmpq(-1,20),C[1])
    if fn: compare('above:',pk(fm,m),rd(fn[0],m),fmpq(-1,20),-1/q(fn[0].split('_')[1]),C[1])
