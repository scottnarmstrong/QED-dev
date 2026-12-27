"""Start values and leading terms of one end in t, with the tests repeated in Python.  usage: t_start.py AT DEL P Q   Writes start16_AT.pkl."""
import sys,pickle,json
from math import lcm,gcd,factorial
from fractions import Fraction as F
from flint import fmpz_mat,fmpq_mat,fmpz,fmpq
from mpmath import mp,mpf
at,DEL,P,Q=map(int,sys.argv[1:5]);C_='';mp.prec=1200
d=pickle.load(open(C_+'data16_%d.pkl'%at,'rb'));r=d['row'];n=16;so=pickle.load(open('../start_panels/sol.pkl','rb'));WP=so['WP'];Y=(so['Y'] if at else so['y0'])[:16]
z=[(v+(1<<(WP-P-1)))>>(WP-P) if WP>P else v<<(P-WP) for v in Y];de=[1<<(P-DEL)]*n
if at:                                                    # the value of the last panel (p = 432) at its left end, and the bound of Start.Chain.regular with eps = 2^12
    assert P==432;W6=json.load(open('../start_panels/weights8.json'))['w'][6];rn=lambda v:(v+(1<<(WP-433)))>>(WP-432);z=[sum((-1)**i*rn(c) for i,c in enumerate(q)) for q in so['panels'][6]['P'][:16]];de=[199773428464684159937307*x for x in W6[:16]]
    print('panel value against the start vector: largest difference 2^%.1f'%max(float(mp.log(abs(mpf(a)/2**432-mpf(b)/mpf(2)**WP)+mpf(2)**-700,2)) for a,b in zip(z,Y)))
S,U,f,h,tau,M,kap,sq,wt=(d[x] for x in ('S','U','f','h','tau','M','kap','sq','wt'));wn=[a*b for a,b in zip(tau,wt)];T=r['T'];rho=r['rho'];sig=r['sig']
at1=[[sum(c) for c in q] for q in S]
if not at:                                                # far_start with rational numbers: |state 32 - z| <= vn (1-2^-tG)^-1 (6 B H/mu + eps)
    J=json.load(open(C_+'far_eq_32.json'));e16=pickle.load(open(C_+'end16_0.pkl','rb'))['sig'];lgT=F(int(mp.nint(mp.log(2)*mpf(10)**156)),10**156);D150=F(1,10**150)
    ga=[(F(a)*q,F(b)*q) for (a,b),q in zip(J['gamma_log2'],e16)];v_=[F(sum(at1[i][j]*z[j] for j in range(n)),2**P) for i in range(n)]
    up=lambda x,b:F(-((-x.numerator<<b)//x.denominator),1<<b);bd_=lambda N,t:N<<(t-1) if t else 0;mu_=F(d['k']-d['r']-d['p'])-F(max(f)-min(f),2)-F(4,2**d['tL'])
    tg=1/(1-F(1,2**d['tG']));H_=up(4*F(d['d'],2**d['tW'])*tg/(d['d']-bd_(d['nD'],d['eD'])),d['tW']+10);B_=max((abs(a+b*lgT)+abs(b)*D150)/w for (a,b),w in zip(ga,wn));B_=up(B_,B_.denominator.bit_length()-B_.numerator.bit_length()+12)
    ep_=max((abs(x-(a+b*lgT))+abs(b)*D150)/w for x,(a,b),w in zip(v_,ga,wn));ep_=up(ep_,ep_.denominator.bit_length()-ep_.numerator.bit_length()+12);assert 6*H_<=mu_
    eta=up(tg*(6*B_*H_/mu_+ep_),1500);de=[int(-((-x*eta*2**P).__floor__())) if False else -int((-(x*eta*2**P)).__floor__()) for x in d['vn']];l2=lambda x:float(mp.log(mpf(x.numerator)/x.denominator,2)) if x else -9999.
    print('far_start: B 2^%.1f H 2^%.1f eps 2^%.1f eta 2^%.1f ; errors at t = 32: 2^'%(l2(B_),l2(H_),l2(ep_),l2(eta)),['%.0f'%l2(x*eta) for x in d['vn']])
    W0=json.load(open('../start_panels/weights8.json'))['w'][0];rn=lambda v:(v+(1<<(WP-433)))>>(WP-432);p0=[sum(rn(c) for c in q) for q in so['panels'][0]['P']]
    e0=max([(abs(F(z[i],2**P)-F(p0[i],2**432))+d['vn'][i]*eta)*2**432/W0[i] for i in range(16)]+[F(abs(p0[16+k]),W0[16+k]) for k in range(40)]);print('panel_enter: eps*2^432 = %.1f (4096 was assumed at t = 5/3)'%float(e0));assert e0<4096
Tt=Lc=1
for x in tau:Tt=lcm(Tt,x)
dexp=[[max(0,2*t+f[i]+2-(h+2*rho)) for t in range(T)] for i in range(n)]
for q in dexp:
    for x in q:
        if x:Lc=lcm(Lc,x)
nz=[[0 if i==j else (M//kap[i])*(d['res'][i][j][1]-d['res'][i][j][2]) for j in range(n)] for i in range(n)]
v0=[sum(at1[i][j]*z[j] for j in range(n)) for i in range(n)];big=lambda q:min((b//a).bit_length()-1 if a else 10**6 for a,b in q)
tS=big([(sum(abs(at1[i][j])*de[j] for j in range(n)),(1<<P)*wn[i]) for i in range(n)]);tB=big([(abs(v0[i]),(1<<P)*wn[i]) for i in range(n)])
vec=[v0]
for s in range(1,1<<sq):vec.append([sum(nz[i][j]*vec[-1][j] for j in range(n)) for i in range(n)])       # M^s L^s 2^P gamma
ser=r['ser'];sh=r['shape'];K=1;m=1<<sq;prod={}
from flint import fmpz_poly
inn={}
def inner(c,w_,i,l):
    k=(c,w_,i,l)
    if k not in inn:
        q=prod.get((c,w_,i))
        if q is None:q=prod[c,w_,i]=[int(x) for x in (fmpz_poly(U[i][c])*fmpz_poly(ser[w_])).coeffs()[:T]]
        inn[k]=sum((Lc//dexp[i][t])**(l+1)*q[t] for t in range(len(q)) if dexp[i][t])
    return inn[k]
dn=sig*Tt*M**m*2**P*Lc**(K+m);A=[]
for c,w_ in sh:
    s_=0
    for i in range(n):
        for s in range(m):s_+=(Tt//tau[i])*M**(m-s)*(factorial(s)//factorial(s)*2**(s+1)*Lc**(K+m-(s+1)))*(-1)**s*inner(c,w_,i,s)*vec[s][i]
    A.append((2*s_*2**Q+dn)//(2*dn));assert abs(s_*2**Q-A[-1]*dn)<=dn
# testError: |S(1)| del, then the absolute values of the nilpotent matrix
ev_=[[sum(abs(at1[i][j])*de[j] for j in range(n)) for i in range(n)]]
for q_ in range(1,m):ev_.append([sum(abs(nz[i][j])*ev_[-1][j] for j in range(n)) for i in range(n)])
tk=[];ie={}
for c,w_ in sh:
    s_e=0
    for i in range(n):
        for q_ in range(m):
            if (c,w_,i,q_) not in ie:ie[c,w_,i,q_]=sum((Lc//dexp[i][t])**(q_+1)*abs(x) for t,x in enumerate(prod[c,w_,i]) if dexp[i][t])
            s_e+=(Tt//tau[i])*M**(m-q_)*2**(q_+1)*Lc**(K+m-(q_+1))*ie[c,w_,i,q_]*ev_[q_][i]
    t_=(dn//s_e).bit_length()-1 if s_e else 500;assert 2**t_*s_e<=dn;tk.append(t_)
print('testError: t k =',tk)
# bound of `value`
th=2/2**d['tL'];lo,top=min(f),max(f);mu=d['k']-d['r']-d['p']-(top-lo)/2-2*th;bd=lambda N,t:N<<(t-1) if t else 0;two=mpf(2)
H=4*two**-d['tW']/(1-two**-d['tG'])*d['d']/(d['d']-bd(d['nD'],d['eD']));eps=two**-tS;g0=two**-tB;kp=3*H*(g0+eps)/mu;lg=lambda x:float(mp.log(abs(x),2)) if x else -9999.;TM=[]
for q_,e_,t_ in zip(r['tQ'],r['tE'],tk):
    ro=two**q_;ep=two**-e_;Mc=2*ro;Nc=2*(ep+(ro+ep)*two**-d['tG']/(1-two**-d['tG']));T3=ro*sum(two**(-d['tL']*s)/factorial(s)*factorial(s)*2**(s+1) for s in range(m))
    TM.append(((Mc+Nc)*kp/(mu-(r['pole']/2+2*th)+1),Nc*(g0+eps+kp)/(r['g']-(rho-(lo-h)/2+2*th)+1),kp*T3+two**-t_,two**-Q))
E_=[lg(sum(x)) for x in TM]
print('AT',at,'StartData: P',P,'tS',tS,'tB',tB,'Tt',Tt.bit_length(),'bits Lc',Lc.bit_length(),'bits lo',lo,'top',top,'Q',Q,'| numerator',max(1,abs(s_)).bit_length(),'bits | assumed error of the start vector 2^-%d'%DEL)
print('hypotheses of value: mu',mu,'H<=mu',H<=mu,'hg1',2*rho+h<=2*r['g']+lo+r['pole'],'hq',r['pole']/2+2*th<mu+1,'hnu',r['g']-(rho-(lo-h)/2+2*th)>-1,'g<=g',r['g']<=d['g'])
print('BOUND of `value`, 40 integrals: largest 2^%.1f'%max(E_),'by term',['%.1f'%lg(max(x[i] for x in TM)) for i in range(4)],'each',['%.0f'%x for x in E_])
# ---- LeadData
cT=4 if at else 8;pw=[[[int(i==j) for j in range(n)] for i in range(n)]]
for s in range(1,m):pw.append([[sum(pw[-1][i][l]*nz[l][j] for l in range(n)) for j in range(n)] for i in range(n)])
u=lambda i,l,t:U[l][i][t] if t<len(U[l][i]) else 0
def eqz(q):
    i,a2,k=q;return [sum(u(i,l,(a2-f[l])//2)*(Tt//tau[l])*pw[k][l][j] for l in range(n) if f[l]<=a2 and (a2-f[l])//2<cT) for j in range(n)]
fr_={} if at else {k:str(v) for k,v in dict(B=B_,H=H_,eps=ep_,eta=eta,eps0=e0).items()}
lead=dict(T=cT,N=Tt,pow=pw,eqs=[],K=[],den=1)
if at:
    rim=[0,5,6,7,8,9];Q_=[(i,h,0) for i in rim]+[(4,2*2+h,0)];gm=[mpf(x)/two**P for x in v0]
    print('leading coefficients at t = s from the vector, function 0,5,6,7,8,9 (value) and 4 (coefficient of x^2):')
    for q in Q_:
        e=eqz(q);fac=mpf(Tt)*mpf(M)**q[2]*factorial(q[2]);v=sum(mpf(e[j])*gm[j] for j in range(n))/fac;er=sum(mpf(abs(e[j]))*wn[j] for j in range(n))/fac*(eps+kp);print('  ',q,mp.nstr(v,30),'error 2^%.1f'%lg(er))
    lead['eqs']=Q_
else:
    J=json.load(open(C_+'far_eq_32.json'));lead['eqs']=[(i,2*a+h,k) for i,(a,k) in zip(J['row'],J['ex'])];R=fmpz_mat([eqz(q) for q in lead['eqs']]);g_=[]
    X=fmpq_mat(R).inv();dn_=1
    for x in X.entries():dn_=lcm(dn_,int(x.q))
    lead['K']=[[int((X[i,j]*dn_).p) for j in range(n)] for i in range(n)];lead['den']=dn_;assert fmpz_mat(lead['K'])*R==dn_*fmpz_mat([[int(i==j) for j in range(n)] for i in range(n)])
    print('LeadData: N',Tt.bit_length(),'bits, K up to',max(abs(x).bit_length() for q in lead['K'] for x in q),'bits, nonzero',sum(x!=0 for q in lead['K'] for x in q),'den',dn_.bit_length(),'bits')
    # gamma: exact limits, compared with S(1) Z(1)
    e=pickle.load(open(C_+'end16_0.pkl','rb'));ex=[(F(a)+0,F(b)) for a,b in J['gamma']];gx=[mpf(a.numerator)/a.denominator+mpf(b.numerator)/b.denominator*mp.log(32) for a,b in ex]
    print('gamma of far_eq_32 against S(1) Z(1)/sig: largest difference 2^%.1f'%lg(max(abs(gx[i]-mpf(v0[i])/two**P/e['sig'][i]) for i in range(n))));b=max(abs(gx[i])*e['sig'][i]/wn[i] for i in range(n));c0=6*b*H/mu
    print('start_value: H/mu',mp.nstr(H/mu,3),'error of S(1) Z(1) relative to the weights 2^%.1f; of the functions at t = 32: 2^'%lg(c0),['%.0f'%lg(c0*x/(1-two**-d['tG'])) for x in d['vn']])
pickle.dump(dict(P=P,z=z,delta=de,tS=tS,tB=tB,Tt=Tt,Lc=Lc,Q=Q,A=A,lo=lo,top=top,lead=lead,far=fr_,tk=tk,phi=[int(-x//1) if False else __import__('math').floor(-x-1e-6) for x in E_]),open(C_+'start16_%d.pkl'%at,'wb'))
