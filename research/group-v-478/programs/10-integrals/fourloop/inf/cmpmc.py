"""cmpmc.py REG OUTFILES... : the regions (k, l) against the Monte Carlo values at log|z| = 20 .. 100 (sch.cpp; no use of the regions there).
1. power: k_num = - slope of ln|F| between the two largest T, after division by T^l' (l' from the fit); 2. logarithms: smallest degree of a polynomial in T that fits F e^(kT) (weighted, chi^2), and the size of its highest coefficient in standard errors"""
import sys,math,collections; import numpy as np
from scipy.stats import chi2
R={}
for l in open(sys.argv[1]): t=l.split(); R[t[3]]=(int(t[0]),int(t[4]),t[7],t[11] if t[10]=='|' else l.split('|')[2].strip(),l.split('|')[2].strip())
D=collections.defaultdict(dict); bad=0
for f in sys.argv[2:]:
    for l in open(f):
        t=l.split()
        if len(t)<7: print('LINE',l); continue
        T=float(t[1]); m,e=np.longdouble(t[2]),np.longdouble(t[3]); bad+=int(t[6]); a=D[t[0]].get(T); D[t[0]][T]=(m,e) if a is None else ((m/e**2+a[0]/a[1]**2)/(1/e**2+1/a[1]**2),1/np.sqrt(1/e**2+1/a[1]**2))
print('functions',len(D),'of',len(R),'rejected samples',bad); cnt=collections.Counter(); out=open(sys.argv[1].replace('.reg','.mc'),'w'); odd=[]
for i,(k,l,kind,_,sp) in R.items():
    if i not in D: continue
    T=np.array(sorted(D[i])); y=np.array([float(D[i][x][0]*np.exp(np.longdouble(k*x))) for x in T]); s=np.array([float(D[i][x][1]*np.exp(np.longdouble(k*x))) for x in T]); sig=abs(y/s); lf=None; X=T/100
    for g in range(0,len(T)):
        A=np.vander(X,g+1,increasing=True)/s[:,None]; c,*_=np.linalg.lstsq(A,y/s,rcond=None); ch=float(((A@c-y/s)**2).sum()); dof=len(T)-g-1
        if dof==0 or chi2.sf(ch,dof)>1e-3: lf=g; cov=np.linalg.inv(A.T@A); top=c[-1]/math.sqrt(cov[-1,-1]); break
    q=[j for j in range(len(T)) if sig[j]>4]
    kn=None
    if len(q)>1: a,b=q[0],q[-1]; kn=k-(math.log(abs(y[b]))-math.log(abs(y[a]))-lf*math.log(T[b]/T[a]))/(T[b]-T[a])
    st='power ok' if kn is not None and abs(kn-k)<.12 else 'POWER?'; sl='l=bound' if lf==l else ('l<bound' if lf<l else 'l>BOUND'); cnt[kind,st,sl]+=1
    if st=='POWER?' or lf>l: odd.append(i)
    out.write('%s %s k %d k_num %s l %d l_fit %d top %.1f sigma | %s | %s | %s\n'%(i,kind,k,'%.3f'%kn if kn is not None else '-',l,lf,top,' '.join('%.5g'%v for v in y),' '.join('%.2g'%v for v in s),sp))
for x in sorted(cnt.items()): print(*x)
print('to look at',len(odd),' '.join(odd))
