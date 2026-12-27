"""Adds the rows of the integrand V and writes closed29.json; checks by quadrature."""
import store
B='@W@/id/dec/'
src=open(B+'exactF.py').read(); exec(src[:src.index("w=[toC(x) for x in W]")])
from fractions import Fraction as Q_
tj=json.load(open(B+'rest/taylor.json'))
def pe(c):
    r=z0; p=u1
    for x in c: x=Q_(x); r=r+q(x.numerator,x.denominator)*p; p=p*e
    return r
def h1(L):
    t=tj['loops'][str(L)]; assert all(not c[0][0] for c in t['coeff'].values())
    return {k:pe(c[1][0])*(pe(c[1][1])*pw(e,t['p'])).inv() for k,c in t['coeff'].items() if c[1][0]}
c_=lambda L: pw(T,L)*q((-1)**(L-1),4**(L-1)*3)
def ev(P,x,sh=0): 
    return sum(Q_(int(c))*x**int(a) for (a,b),c in P.to_dict().items() if b==sh)
def chk(L,dv):
    ee=(4-dv)/2; tot={}
    ms={}
    for m in tj['masters']:
        if m['loops']==L: ms.setdefault((L,m['label'][0],tuple(m['label'][1])),{})[m['V']]=m
    for i,x in TR[L].items():
        g=ms[i]; a,b=next(iter(g.values()))['scale']; N=[ev(x.n,dv,k) for k in range(9)]; M_=[ev(x.m,dv,k) for k in range(12)]; o=next(k for k in range(12) if M_[k]); M_=M_[o:]+[0]*o
        iv=[]; 
        for k in range(9): iv.append((Q_(int(k==0))-sum(iv[j]*M_[k-j] for j in range(k)))/M_[0])
        r=[sum(N[j]*iv[k-j] for j in range(k+1)) for k in range(9)]
        for V,m in g.items():
            co=[sum(Q_(c)*ee**j for j,c in enumerate(n_))/sum(Q_(c)*ee**j for j,c in enumerate(m_)) if n_ else Q_(0) for n_,m_ in m['coeff']]
            for k in range(9):
                for j in range(min(len(co),9)):
                    if k+j<9: key=(V,k+j-o-b); tot[key]=tot.get(key,0)+r[k]*co[j]/ee**a
    return tot
for L in (1,2,3):
    dv=Q_(16,5); t=chk(L,dv); H={V:ev(x.n,dv)/ev(x.m,dv) for V,x in h1(L).items()}
    assert all(v==0 for (V,k),v in t.items() if k<=0) and all(t[V,1]==H[V] for V in H),(L,[(k,float(v)) for k,v in t.items() if k[1]<=1 and v],H)
print('H(0) = 0 and H\'(0) equal to the expansion of the masters at d = 16/5, L = 1,2,3')
m1=q(-1); sc=lambda a,v: lin((a,v))
k1=sc(q(-2)*e*c_(1),h1(1))
K=[sc(m1,lin((c_(3),h1(3)),(Z1*q(-4)*e*c_(2),h1(2)),(Z1*Z1*(q(2)*e*e+e)*(q(-2)*e).inv(),k1),(Z2p,k1))), sc(m1,k1)]
v=[toC(up(x)) for x in (f,N1)]; i0=nmC.index('t^3*0'); T3i=T3.inv()
for a in (0,1):
    for V,x in K[a].items():
        j=i0 if V=='V0' else {'V2':36,'V7':37}[V]; x=x*T3i*(pw(F(d-4),3).inv() if V=='V0' else u1); y=v[a].get(j,z0)+x
        if y.n: v[a][j]=y
        else: v[a].pop(j,None)
def full(v,k):
    r=toC(up(v))
    for V,x in k.items():
        j=i0 if V=='V0' else {'V2':36,'V7':37}[V]; x=x*T3i*(pw(F(d-4),3).inv() if V=='V0' else u1); y=r.get(j,z0)+x
        if y.n: r[j]=y
        else: r.pop(j,None)
    return r
kP=[sc(m1*c_(3),h1(3)),sc(q(4)*e*c_(2),h1(2)),sc((q(2)*e*e+e)*(q(-2)*e).inv(),K[1]),K[1]]
PP=[full(x,k) for x,k in zip((DL[3],U(2,DL[2]),N2,N1),kP)]
assert not lin((u1,PP[0]),(Z1,PP[1]),(Z1*Z1,PP[2]),(Z2p,PP[3]),(m1,v[0])) and not lin((u1,PP[3]),(m1,v[1])); print('V = sum of factors times the four sums, exactly; entries of P',[len(x) for x in PP])
DC=store.load(open(B+'exactF.json','r')); mk=lambda x:F(CX.from_dict(x[0]),CX.from_dict(x[1])); CX=one.context(); AA=[{j:mk(x) for j,x in r.items()} for r in DC['A']]+[{},{}]
w=[{j:mk(x) for j,x in r.items()} for r in DC['w']]; dv=lambda x: lin((u1,{i:y.ds() for i,y in x.items()}),*[(y,AA[i]) for i,y in x.items()])
y_=[dv(sc(S,x)) for x in v]; 
for a in (0,1): assert not lin((q(8),dv(y_[a])),(m1,w[a])),a
print("(sV)'' = W/8 exactly, both parts; entries of V, Y:",[len(x) for x in v],[len(x) for x in y_],'%.0fs'%(time.time()-t0))
sz=lambda x:(max(a for P_ in (x.n,x.m) for (a,b) in P_.to_dict()),max(b for P_ in (x.n,x.m) for (a,b) in P_.to_dict()),max(abs(int(c)).bit_length() for P_ in (x.n,x.m) for c in P_.to_dict().values()))
for nn,r in (('V',v),('Y',y_)): print(nn,'max degree d, s, bits',[tuple(max(sz(x)[k] for x in u.values()) for k in range(3)) for u in r])
J=json.load(open(B+'closed.json')); P_=lambda q_:[[int(a),int(b),int(c)] for (a,b),c in sorted(q_.to_dict().items())]; R=lambda x:[P_(x.n),P_(x.m)]
rest=json.load(open(B+'rest/restall.json')); pts=sorted({(m[0],tuple(m[1])) for c in rest['certs'] for m in c['mast']}); print('points at rest',pts)
row=lambda r:[[a,*R(x)] for a,x in sorted(r.items())]; one_=[[0,0,1]]
J['rest']=[dict(name='V%d'%k,sector=k,exponents=list(x)) for k,x in pts if k]; assert [x['name'] for x in J['rest']]==['V2','V7']; J['v0'],J['v1'],J['y0'],J['y1']=row(v[0]),row(v[1]),row(y_[0]),row(y_[1])
J['f']=['V','(sV)1']+J['f']; J['C']=[J['v0'],J['y0']]+J['C']; J['D']=J['D']+[[],[]]
J['A']=[[[0,[[0,0,-1]],[[0,1,1]]],[1,one_,[[0,1,1]]]],[[2,one_,[[0,0,8]]]]]+[[[a+2,n_,m_] for a,n_,m_ in r] for r in J['A']]; J['lam']=[[[],one_],[[],one_]]+J['lam']
J['P']=[row(x) for x in PP]; J['order']=[m['k'] for m in J['masters']]+[None,None]; J['i0']=0; J['iW']=2
json.dump(J,open(B+'closed29.json','w'),separators=(',',':')); print('n =',len(J['f']),'bytes',os.path.getsize(B+'closed29.json'))

import mpmath as mp; mp.mp.dps=25
def num(x,dv,sv): g=lambda P_:mp.fsum(int(c)*dv**int(a)*sv**int(b) for (a,b),c in P_.to_dict().items()); return g(x.n)/g(x.m)
for dv,sv in ((mp.mpf('3.9'),mp.mpf(2)),(mp.mpf('3.7'),mp.mpf('0.5'))):
    ee=(4-dv)/2; X=lambda x:x*(1-x); I=lambda g:mp.quad(g,[0,1]); Tn=1/(ee*(ee-1)); J1={(1,0,(1,0)):mp.mpf(1),(1,1,(1,1)):I(lambda x:(1+X(x)*sv)**(-ee))/ee/Tn}
    for v_,k_,cf in ((N1,K[1],4*(dv-1)/3*I(lambda x:X(x)*((1+X(x)*sv)**(dv/2-3)-1))),(N2,kP[2],-(4*(dv-1)/3)*I(lambda x:X(x)*((3-dv/2)*(1+X(x)*sv)**(dv/2-4)-(1+X(x)*sv)**(dv/2-3)/2-(5-dv)/2)))):
        print('d',dv,'s',sv,'reduction',mp.nstr(mp.fsum(num(x,dv,sv)*J1[i] for i,x in v_.items())+num(k_['V0'],dv,sv),15),'contract',mp.nstr(cf,15))
