"""All equations for the coefficients in integers, from errors.pkl (errors.py), the certificates and the approximate solutions at both ends and
the constants. Only rows with a theorem: atInfinity_conditions (Lean chains 0-3) and atZero_conditions (Lean chains 0-2), Lean k = k of the pickle + 3.
Writes points.pkl (points 23/4, 40, 3/8 with EndD and CondD) and equations.pkl: dict(sigma, rows=[(label, M, b, beta, delta)], last=(...)),
the unknowns are 2^sigma * coefficient. The right sides are computed as in NumbersFinal.lean (rhsTest, errInf, errZero, rhsZero)."""
import re,sys,pickle; from errors import *
from place import lean
SIG=350; TW=2**40
T=lean('Constants.lean')
def const(n):
    b=T[T.index(f'def {n} : ℤ :='):]; b=b[b.index(':=')+2:]; b=b[:b.index('/--')] if '/--' in b else b[:b.index('theorem')]; return eval(re.sub(r'\s+',' ',b).replace('^','**'))
TOTAL=const('totalInt'); START=[const(n) for n in ('startOneInt','startThreeInt','startSixInt')]   # startValue_near: 2^330 * (3072 * startValue) up to 1
P=pickle.load(open(STORE+'errors.pkl','rb')); up,down=P['up'],P['down']; eq=[]
def frac(x): return Fr(x)
src={}   # the theorem behind each equation
def add(lab,R,b=Fr(0),err=Fr(0),th=''):
    assert th; src[lab]=th
    k=Fr(2**SIG*2**R['r'],2**R['h']); y=round(k*b); z=abs(k*b-y)+k*err; eq.append((lab,R['M'],y,ceil(z.numerator,z.denominator),R['d']))
none=[[] for _ in range(26)]; pts={}
# T = 23/4: the functions 1, 3, 6 and the row at infinity F7 + 54 F4 - 48 F5
x=R('4'); E=up['4']['E1']; e4=endpoint(x,x['c1'][0],E,none,[1]*51); u=lambda d: [d.get(i,0) for i in range(51)]
pts['4']=dict(P=e4,E=E,rows={n:cond(x,e4,E,u(d),0) for n,d in (('row1',{1:1}),('row3',{3:1}),('row6',{6:1}),('rowFar',{7:1,4:54,5:-48}))})
for r,lab in zip(up['rel'],['16']): add(lab,r,th='EndRows.sixteen_row (Inner.lean)')
for r,lab in zip(down['rel'],['1a','1b']): add(lab,r,th='EndRows.one_row_%s (Inner.lean)'%lab[1])
for n,lab,s in (('row1','K1',START[0]),('row3','K3',START[1]),('row6','K6',START[2])): add(lab,pts['4']['rows'][n],Fr(s,2**330),Fr(1,2**330),th='start_const (NumbersStart.lean), Constants.startValue_near')
add('far',pts['4']['rows']['rowFar'],th='far_const (NumbersStart.lean)')
def ends(e,d,Ee,cmax,sh,gam):
    x=R(d); B=pickle.load(open(STORE+f'cert_{e}.pkl','rb')); S=pickle.load(open(STORE+f'data_{e}.pkl','rb')); N=x['N']; assert B['n']==N and S['p']==300
    V=none[:25]+[[int(v) for v in S['ones']]]; w=[int(v) for v in B['w']]; Q=endpoint(x,x['c1'][0],Ee,V,w); rows=[]; last=None; be=S['beta']
    for c,ch in enumerate(B['chains'][:cmax]):
        for j,q in sorted(ch['q'].items()):
            m=[sum(q.get(i,[0])) for i in range(N)]; Dl=int(ch['D']); RR=cond(x,Q,Ee,m,ceil(Dl*TW,2**sh)); err=3072*Dl*(Fr(1,2**be)/2**sh+Fr(2**gam,2**be))
            if ch['k']==0 and j==0:
                if e=='inf': last=(c,RR,Dl,err,int(S['z'])); continue
                b,err=Dl*(Fr(TOTAL,2**330)-Fr(int(S['z']),2**300)),Fr(Dl,2**330)+err
            else: b=Fr(0)
            rows.append((c,j,RR)); add((e,ch['k'],j),RR,b,err,th=f"EndRows.at{dict(inf='Infinity',zero='Zero')[e]}_conditions, c = {c}, j = {j} (Lean k = {ch['k']+3})"+(', Constants.total_near' if e=='zero' and ch['k']==0 and j==0 else ''))
    return dict(P=Q,E=Ee,rows=rows,last=last,l=TW,beta=be,z=int(S['z']))
pts['40']=ends('inf','63',up['63']['E1'],4,15,82); pts['38']=ends('zero','1',down['1']['E1'],3,20,68)
c,RR,Dl,err,z=pts['40']['last']; k=Fr(2**SIG*2**RR['r'],2**RR['h']); b0=ceil((k*err).numerator,(k*err).denominator)
last=dict(theorem=f'EndRows.atInfinity_conditions, c = {c}, j = 0 (Lean k = 3), the limit of the integral',label=('inf',0,0),chain=c,M=RR['M'],beta=b0,delta=RR['d'],scale=k*3072*Dl,z=z)   # the form = scale * integral - scale/3072 * z/2^300 ... : integral = form/scale + z/(3072*2^300)
if __name__=='__main__':
    pickle.dump(pts,open(STORE+'points.pkl','wb')); pickle.dump(dict(sigma=SIG,rows=eq,last=last,theorem=src),open(STORE+'equations.pkl','wb'))
    for r in eq: print(str(r[0]).ljust(16),'M',max(map(abs,r[1])).bit_length(),'b',r[2].bit_length(),'beta',r[3].bit_length(),'delta',max(r[4]).bit_length(),min(r[4]).bit_length(),'|',src[r[0]])
