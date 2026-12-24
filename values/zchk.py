import mpmath as mp,sys; from ev import load; mp.mp.dps=80
D=load('S_h.txt'); n,NE,ln,sb,G=D
for q in G: q[4][:]=[(c,y,p,z,mp.mpf(v)) for c,y,p,z,v in q[4]]
import fractions
SB=[[mp.mpf(fractions.Fraction(x).limit_denominator(60).numerator)/fractions.Fraction(x).limit_denominator(60).denominator for x in r] for r in sb]
def dens(x):
    tot=mp.mpf(0); ph=x[:3]; el=x[3:]
    for sg,lev,pl,ex,T in G:
        U=mp.mpf(1);Phi=mp.mpf(0);y=[0]*NE;C={};Z={}
        for q in range(3):
            g=[i for i in range(n) if pl[i]==q]; E=[e for e in range(NE) if lev[e]==q]
            if not g: continue
            k=len(g); A=mp.matrix(k,k); v=mp.matrix(k,1)
            for a in range(k): A[a,a]+=ph[g[a]]
            for e in E:
                for a in range(k):
                    v[a]+=el[e]*ln[e][g[a]]
                    for b in range(k): A[a,b]+=el[e]*ln[e][g[a]]*ln[e][g[b]]
            I=A**-1; U*=mp.det(A); dot=lambda e,w: sum(ln[e][g[a]]*w[a] for a in range(k)); m=I*v
            Phi+= sum(ph[i] for i in g) if ex[q] else sum(v[a]*m[a] for a in range(k))
            for e in E:
                y[e]=1-dot(e,m)
                for h in E: C[e,h]=dot(e,I*mp.matrix([ln[h][i] for i in g]))/2
            for s in range(len(SB)):
                w=I*mp.matrix([sum(el[e]*ln[e][i]*SB[s][e] for e in E)/2 for i in g])
                for e in E: Z[s,e]=-dot(e,w)
        t0=mp.mpf(0)
        for c,yp,pr,z,v in T:
            m=sum(c)-n-len(pr)+0; m=n+sum(c)-2*n-len(pr); t=v*mp.factorial(m-1)*Phi**-m
            for e in range(NE): t*=el[e]**(c[e]-1)/mp.factorial(max(c[e]-1,0))*(y[e]**yp[e] if yp[e] else 1)
            for a,b in pr: t*=C[a,b]
            if z[0]>=0: t*=mp.mpf(z[2])/2+(Z[z[0],z[1]] if z[1]>=0 else 0)
            t0+=t
        tot+=sg*t0/U**2
    for v in x: tot*=v
    return tot
r=[]
for l in list(open(sys.argv[1])):
    if l[0]=='Z':
        f=l.split(); r.append((mp.mpf(f[1])*dens([mp.mpf(q) for q in f[3:]]),float(f[1])*float(f[2])))
print(len(r),'zeroed points: exact sum of w*density',mp.nstr(sum(a for a,_ in r),8),' sum |.|',mp.nstr(sum(abs(a) for a,_ in r),8),' largest',mp.nstr(max(abs(a) for a,_ in r),5))
