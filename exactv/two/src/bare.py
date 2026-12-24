"""(B) term 1 of densities.txt (j2 f2a, y2 f2a) against (i) the Lean certificate target (f2aV0tTarget = 8 F1; f2aS0Target = 2 S; d a variable; labels in scaleless sectors are dropped there)
and (ii) own trace tables (sharp/objs.py: all labels).  Method: the Gaussian mean of a polynomial N(D) is e^E U^{d/2} N(-d/d alpha) [U^{-d/2} e^{-E}], E=F/U; exact.  usage: bare.py j2|y2"""
import sys,os,re,subprocess
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','trace'))
from ident import *
REPO=os.environ['QED_ROOT']
def lean(name):
    s=subprocess.run(['git','-C',REPO,'show','origin/he6:QED/ThreeLoopE/SetECert%s.lean'%name],capture_output=True,text=True).stdout
    s=s[s.index('def f'+name[1:]+'Target_0'):]; s=s[s.index(':=')+2:]; s=s[:s.index('/--')]
    s=re.sub(r'\.ofNat\s+(\d+)',r'\1',s); s=re.sub(r'\.negSucc\s+(\d+)',lambda m:str(-int(m[1])-1),s); return {tuple(a):b for a,b in eval(s.strip())}
def mean(N):
    """N: {(powers of D0,D1,D3,D4,D5): polynomial in d} ; returns Q"""
    a=[X[l] for l in LN]; d=X['d']; T=terms(('j2' if kind=='t' else 'y2')+' f2a')[0]; U=T[3]; F=T[4].p; assert T[4].e=={str(U):1}; Q.T[str(U)]=U
    dU=[U.derivative(i) for i in range(5)]; dF=[F.derivative(i) for i in range(5)]; memo={(0,)*5:(one,0)}
    def g(k):
        if k in memo: return memo[k]
        i=next(i for i in range(5) if k[i]); p,m=g(k[:i]+(k[i]-1,)+k[i+1:])
        q=-U*U*p.derivative(i)+U*(m+d*fmpq(1,2))*dU[i]*p+p*(dF[i]*U-F*dU[i]); m+=2
        while m and q!=0:
            r,s=divmod(q,U)
            if s!=0: break
            q=r; m-=1
        memo[k]=(q,m); return memo[k]
    r=Q(zero)
    for k,c in N.items(): p,m=g(k); r=r+Q(p*sum((d**i*z for i,z in enumerate(c)),zero),{str(U):m})
    return r
kind={'j2':'t','y2':'S'}[sys.argv[1]]; par=(1,1,2,2,2) if kind=='t' else (1,1,1,1,1); sgn=lambda l:(-1)**(sum(l)%2)
lift=lambda tab,k=1:{tuple(p-q for p,q in zip(par,l)):[k*sgn(l)*z for z in c] for l,c in tab.items()}
L=lean('F2aV0t' if kind=='t' else 'F2aS0')
from objs import geo,tokens,numer
V,m2=geo('2a'); O={(l[0],l[1],l[3],l[4],l[5]):list(c) for l,c in numer(kind,tokens('2a'),V,m2)}
zero_=[[3,4],[1,2,4],[0,2,4],[2,3]]; scal=lambda l:any(all(l[i]<=0 for i in S) for S in zero_)
tr=lambda c:tuple(c[:max([i+1 for i,z in enumerate(c) if z],default=0)])
extra={l:c for l,c in O.items() if l not in L}; same=[l for l in L if tr(O.get(l,[]))!=tr(L[l])]
print(kind,'labels: own traces',len(O),'Lean',len(L),'| Lean labels with another coefficient in the own table:',len(same),same[:2],[(O.get(l),L[l]) for l in same[:2]],'| own labels missing in Lean',len(extra),'all of them scaleless:',all(map(scal,extra)))
T=terms(('j2' if kind=='t' else 'y2')+' f2a'); M=value(T[0][6],T[0][5],T[0][1])
for nm,N in (('own traces (all labels)',O),('Lean labels only',L)):
    W=mean(lift(N))
    for k in (1,-1,2,-2,4,-4,fmpq(1,2),-fmpq(1,2)):
        if (Q(W.p*k,W.e)-M).p==0: print('   term 1 of densities.txt =',k,'* mean of',nm); break
    else: print('   term 1 of densities.txt is no such multiple of the mean of',nm)
