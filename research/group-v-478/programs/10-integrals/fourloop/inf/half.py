"""half.py : the seven difficult functions, T = log|z| = 6 .. 14 (run/fl.*): F e^(kT) against polynomials in T (integer power k) and against e^(T/2) times polynomials (power k - 1/2)"""
import math,glob,numpy as np; from scipy.stats import chi2
for i,k,l in (('106811',1,4),('111719',1,1),('1087732',3,4),('700198',1,1),('112146',1,1),('700108',2,2),('1114040',2,2)):
    D={}
    for f in sorted(glob.glob('run/fl.%s.*'%i)):
        for x in open(f): t=x.split(); D.setdefault(float(t[1]),[]).append((float(t[2]),float(t[3])))
    T=np.array([x for x in sorted(D) if x>=6]); y=np.array([math.exp(k*x)*sum(a/b**2 for a,b in D[x])/sum(1/b**2 for a,b in D[x]) for x in T]); s=np.array([math.exp(k*x)/math.sqrt(sum(1/b**2 for a,b in D[x])) for x in T]); r=[]
    for nm,sh in (('t^-k',0),('t^-(k-1/2)',.5),('t^-(k+1)',-1)):
        for g in range(0,4):
            A=np.vander(T/10,g+1,increasing=True)*np.exp(sh*(T-10))[:,None]/s[:,None]; c,*_=np.linalg.lstsq(A,y/s,rcond=None); r.append('%s deg %d chi2 %.3g/%d'%(nm,g,((A@c-y/s)**2).sum(),len(T)-g-1))
    p=[math.log(abs(y[j+1]/y[j]))/math.log(T[j+1]/T[j]) for j in range(len(T)-1)]; print(i,'k',k,'l',l,'effective exponent of T:',' '.join('%.2f'%v for v in p),'\n   ','; '.join(r))
