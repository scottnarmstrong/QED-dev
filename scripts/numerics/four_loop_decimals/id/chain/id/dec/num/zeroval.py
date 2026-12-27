"""The integers of the start values at y = 0 (zeroval)."""
import re,store,math; from fractions import Fraction as F; from math import lcm
D='@W@/repo/QED/FourLoop/SetOneD/Num/'; P='@W@/id/dec/num/'
z=store.load(open(P+'data_0.json','r')); n=30
t=open(D+'ZeroLeadData.lean').read(); num=lambda s:eval(s)
b=t[t.index('def leadData'):]; N=int(re.search(r'N := (\S+)',b).group(1),0); eqs=eval(re.search(r'eqs := (\[.*?\])\n  \w+ :=',b,re.S).group(1)); K=eval(re.search(r'\n  K := (\[.*?\]\])\n  den',b,re.S).group(1).replace('\n',' ').replace('  ',' ')) if re.search(r'\n  K := \[',b) else None
den=int(re.search(r'\n  den := (\S+)',b).group(1),0); K=[[int(x) for x in r] for r in K]; T=25
s=open(D+'StartTable.lean').read(); s=s[s.index('def startTable'):]; rows=re.findall(r'!\[([^\[\]]*)\]',s)[:9]; tab=[[F(x.replace(' ','')) for x in r.replace('\n',' ').split(',')] for r in rows]
s=open(D+'ZeroTerms.lean').read(); s=s[s.index('def powerList'):]; pl=eval(s[s.index('[['):s.index(']]')+2].replace('\n',' '))
M=z['M']; coef=lambda j,w:sum(tab[k][w]*pl[k][j] for k in range(9))/32**j
def kn(q,w):
    i,e,k=q; a=(e-6)//2
    return coef(a,w) if i==0 and k==0 and 0<=a<21 else F(0)
print('eqs',[(i,(e-6)/2,k) for i,e,k in eqs]); assert all((e-6)%2==0 for _,e,_ in eqs)
Q=1
for q in eqs:
    for w in (0,1): Q=lcm(Q,kn(q,w).denominator)
nm=[[int(N*kn(q,w)*Q) for q in eqs] for w in (0,1)]; assert all(F(nm[w][t],Q)==N*kn(q,w) for w in (0,1) for t,q in enumerate(eqs))
A=[[sum(K[i][t]*nm[w][t] for t in range(n)) for i in range(n)] for w in (0,1)]; DD=den*Q
ZN=120205690315959428539973816151144999076498629234049888179227155534183820578*10**73+6313090186455873609335258146199157795260719418491995998673283213776396837
st=open(D+'StartZeta.lean').read(); assert str(ZN//10**73) in st
ZN=eval(re.search(r'def zetaDecimals : ℚ :=\s*(\(.*?\)) / 10',st,re.S).group(1).replace('^','**').replace('\n',' '))
import sys; sys.path.insert(0,P); from pbase import PANELS
ch=store.load(open(P+'chain.json','r')); PB=ch['PB']; p_=360; rn=lambda v:(v+(1<<(PB-p_-1)))>>(PB-p_); a_,b_=PANELS[0]; dg=int(p_/-math.log2((b_-a_)/2/min((a_+b_)/2,1-(a_+b_)/2)))+2
zz=[sum(rn(c)*(-1)**k for k,c in enumerate(q[:dg+1])) for q in ch['P'][0]]
wn=[a*b_ for a,b_ in zip(z['tau'],z['wt'])]; S=[[sum(z['S'][i][j]) for j in range(n)] for i in range(n)]
C=[sum(S[i][j]*zz[j] for j in range(n)) for i in range(n)]; lg=lambda x:math.log2(x.numerator)-math.log2(x.denominator) if x else -9999
eps=max((abs(F(C[i],2**360)-(A[0][i]+A[1][i]*F(ZN,10**147))/DD)+abs(F(A[1][i],DD*10**147)))/wn[i] for i in range(n))
B=max((abs((A[0][i]+A[1][i]*F(ZN,10**147))/DD)+abs(F(A[1][i],DD*10**147)))/wn[i] for i in range(n))
bd=lambda N_,t:N_<<(t-1) if t else 0
tg=1/(1-F(1,2**z['tG'])); H=4*F(z['d'],2**z['tW'])*tg/(z['d']-bd(z['nD'],z['eD'])); mu=F(33)-7-F(4,32)
wt=eval(re.search(r'def wt : List ℕ :=\s*(\[.*?\])',open(D+'Panel0Data.lean').read(),re.S).group(1))
e=max(z['vn'][i]*tg*(6*B*H/mu+eps)/wt[i] for i in range(n))
print('eps 2^%.2f  B 2^%.2f  H 2^%.2f  mu %s  6BH/mu 2^%.2f  result/wt 2^%.2f'%(lg(eps),lg(B),lg(H),mu,lg(6*B*H/mu),lg(e)))
store.dump(dict(nm=nm,Q=Q,zz=zz,eps=eps,B=B,H=H),open(P+'zeroval.json','w')); print('bits',max(abs(x).bit_length() for r in nm for x in r),Q.bit_length(),max(abs(x).bit_length() for x in zz))
