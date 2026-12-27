"""Writes NumPanel0.lean, NumPanel0Data.lean, NumPanel0Sol*.lean for the panel (0, 1/2].  Usage: write_origin_panel.py PRECISION OUTDIR."""
import sys,ast,re,math,pickle,textwrap
from fractions import Fraction as Fr
from lean_text import *
from poly_tools import mul
from flint import fmpq,fmpq_mat
p,outd=int(sys.argv[1]),sys.argv[2]
txt=open(outd+'/NumPathData.lean').read()
get=lambda k:ast.literal_eval(re.search(r'def '+k+r' : [^=]*:=\s*(\[.*?\])\n\n',txt,re.S).group(1))
D0,N0,DV0,NV0=get('firstDen'),get('firstNum'),get('startDen')+[0]*7,get('startNum')
N0=[[list(c) for c in r] for r in N0]
def shift(A,H,m,l):
    r=[]; n=0
    for c in reversed(l):
        c=c*m**n; o=[]
        for q in r: o.append(c+A*q); c=H*q
        r=o+[c]; n+=1
    return r
def codes(d,G):
    L=len(d); D=[2*c for c in shift(0,1,2,d)]; T=[[[2**(L-len(l))*c for c in shift(0,1,2,l)] for l in r] for r in G]; assert all(len(l)<=L for r in G for l in r)
    g=0
    for f in [D]+[c for r in T for c in r]:
        for v in f: g=math.gcd(g,v)
    return g,[v//g for v in D],[[[v//g for v in c] for c in r] for r in T]
g,D,T=codes(D0,N0); gV,DV,TV=codes(DV0,NV0); T=[r or [] for r in T]
n=p+16; Lam=135135; G=80; one=1<<(p+G); N=18; ZR=[15,16,17]
row=lambda i:T[i] if i<len(T) and T[i] else [[]]*N
P=[]; J=[]
for s in range(3):
    Y=[]; ex=[]
    for i in range(n):
        r=[]
        for a in range(N):
            v=Fr(0) if i<5 else 0
            for b,c in enumerate(row(a)):
                for m in range(1,min(i,len(c)-1)+1):
                    if c[m]: v+=c[m]*Y[i-m][b]
            for m in range(2,min(i,len(D)-1)+1):
                if D[m]: v-=D[m]*(i+1-m)*Y[i+1-m][a]
            r.append(v)
        M=fmpq_mat(N,N)
        for a in range(N):
            M[a,a]=fmpq(i*D[1])
            for b,c in enumerate(row(a)):
                if c: M[a,b]-=fmpq(c[0])
        rh=[fmpq(Fr(v).numerator,Fr(v).denominator) for v in r]
        if i==0:
            for u,val in [(5,fmpq(int(s==2),2))]+[(15+k,fmpq(int(s==k))) for k in range(3)]:
                assert rh[u]==0 and all(M[u,b]==0 for b in range(N))
                M[u,u]=fmpq(1); rh[u]=val
        S=M.solve(fmpq_mat([[v] for v in rh])); y=[Fr(int(S[a,0].p),int(S[a,0].q)) for a in range(N)]
        if i<5:
            Y.append(y)
            if i==4: ex=Y; Y=[[round(v*one) for v in q] for q in Y]
        else: Y.append([round(v) for v in y])
    q=[]
    for a in range(N):
        l=[]
        for i in range(n):
            if i<5: z=ex[i][a]*Lam*2**p; assert z.denominator==1,(s,a,i,z.denominator); l.append(z.numerator)
            else: l.append((Y[i][a]*Lam+(1<<(G-1)))>>G)
        q.append(trim(l))
    P.append(q); js=[]
    for r in TV:       # DV J' = sum, DV = X^4 (E0 + ..), solved with 60 further bits
        h=[]
        for c,f in zip(r,q): h=[(h[k] if k<len(h) else 0)+(x_ if k<len(x_) else 0) for x_ in [0]] if False else (lambda x_:[(h[k] if k<len(h) else 0)+(x_[k] if k<len(x_) else 0) for k in range(max(len(h),len(x_)))])(mul(c,f))
        assert not any(h[:4]) and not any(DV[:4]); E=DV[4:]; d=[]
        for k in range(n-1):
            v=(h[4+k] if 4+k<len(h) else 0)<<60
            for m in range(1,min(k,len(E)-1)+1): v-=E[m]*d[k-m]
            d.append(v//E[0])
        js.append(trim([0]+[round(Fr(v,(k+1)<<60)) for k,v in enumerate(d)]))
    J.append(js)
def res(D,R,q,c,lo):
    r=mul(D,[k*v for k,v in enumerate(c)][1:]) if len(c)>1 else []
    for e,f in zip(R,q):
        t=mul(e,f); r=[(r[k] if k<len(r) else 0)-(t[k] if k<len(t) else 0) for k in range(max(len(r),len(t)))]
    r=trim(r); assert not any(r[:lo]),(lo,r[:lo]); return r
bits=lambda v:0 if v<=1 else (v-1).bit_length()
mx=lambda r:max(map(abs,r),default=0)
R=[[res(D,row(i),P[s],P[s][i],5) for i in range(N)] for s in range(3)]; es=[bits(max(mx(R[s][i]) for s in range(3))) for i in range(N)]; nl=max(len(r) for q in R for r in q)-5
RV=[[res(DV,TV[k],P[s],J[s][k],4) for k in range(2)] for s in range(3)]; ev=[bits(max(mx(RV[s][k]) for s in range(3))) for k in range(2)]; nv=max(len(r) for q in RV for r in q)-4
a=max(mx(c) for s in range(3) for c in P[s]+J[s]).bit_length()+1
wid=lambda D,T:max(mx(c) for c in [D]+[c for r in T for c in r]).bit_length()+1
b,bV=wid(D,T),wid(DV,TV); tl_=max(len(c) for s in range(3) for c in P[s]+J[s])
wdf=lambda D,T,b,e:(len(D)*2**b*tl_*2**a+max(sum(map(len,r)) for r in T)*2**(a+b)+2**a+2**(e+1)-1).bit_length()
wd,wV=wdf(D,T,b,max(es)),wdf(DV,TV,bV,max(ev))
w=[1021,1000,1000,4378,1031,95958,33727,138289,125005,521996,63825,1570566,139714,2080921,347858,1000,1000,1000]
n1=lambda l:sum(map(abs,l)); hd=lambda l:l[0] if l else 0
E=D0[1:]; e0=E[0]; E2=[e0*c for c in E]; get_=lambda l,k:l[k] if k<len(l) else 0
rest=lambda l:[e0*get_(l,k)-hd(l)*get_(E,k) for k in range(max(len(l),len(E)))][1:]
def rate(d,G,sp):
    H,m=1,4*sp; pcs=[]
    for k in range(sp):
        A=2*k+1; f=shift(A,H,m,d); ld=abs(f[0])-n1(f[1:]); assert ld>0
        pcs.append((ld,[sum(m**(len(d)-len(l))*n1(shift(A,H,m,l))*w[j] for j,l in enumerate(r)) for r in G]))
    return min(l for l,_ in pcs),max(Fr(v,w[i]*l) for l,r in pcs for i,v in enumerate(r)),m
SP=16; dl,L,m1=rate(E2,[[rest(c) for c in r] for r in N0],SP); y=10; x=math.ceil(L*y); c=math.ceil(Fr(x,2*y))
rV=[rate(DV0[4:],[r],SP) for r in NV0]; dV=rV[0][0]; LV=max(r[1] for r in rV); mV=m1; yV=1; xV=math.ceil(LV)
assert all((hd(get_(r,i))-abs(hd(get_(r,i))))*w[i]*100+100*sum(abs(hd(q))*w[j] for j,q in enumerate(r))<=-e0*w[i] for i,r in enumerate(N0) if any(hd(q) for q in r))
TT=max(-(-2**es[i]//w[i]) for i in range(N))
err=3**c*(Fr(11,Lam)*Fr(nl*TT,2**p)*g/(Fr(1,4)*2**11*Fr(m1*dl,m1**10*e0))*16)/10
ierr=[(Fr(xV,yV)*w[0]*err+Fr(11,Lam)*Fr(nv*2**e,2**p)*gV/(Fr(1,2)*2**17*Fr(mV*dV,mV**13))*16)/2 for e in ev]
ETA=p+10; eta=[math.ceil(w[j]*err/16*2**ETA) for j in range(N)]+[math.ceil(v*2**ETA) for v in ierr]
print('n',n,'a',a,'b',b,bV,'wd',wd,wV,'g',g,gV,'terms',nl,nv,'e',es,ev,'T',TT,'delta',dl,dV,'x/y',x,y,'c',c,'xV',xV,'zero rows',ZR)
print('err at 1/2 in units of w: 2^%.2f'%math.log2(err/16),' V,W: 2^%.2f 2^%.2f'%tuple(math.log2(v) for v in ierr))
ns='Panel0'; tt=['1','2 log 2','7 ζ(3)']
big=lambda l,ind:'\n'.join(textwrap.wrap(l,98-ind,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False))
files={}
last=[]
for s in range(3):
    parts=[[]]
    for i in range(20):
        f=P[s][i] if i<18 else J[s][i-18]
        if not f: continue
        d=f'\n/-- '+(f'The function of index {i}.' if i<18 else f'The primitive of the row {i-18} of `Path.startNum`.')+f' -/\ndef sol{s}_{i} : Code :=\n  {code(f,a)}\n'
        if sum(q.count('\n') for q in parts[-1])+d.count('\n')>1350: parts.append([])
        parts[-1].append(d)
    parts[-1].append(f'\n/-- The approximate solution. -/\ndef sol{s} : List Code :=\n  {wrap([f"sol{s}_{i}" if P[s][i] else "nil" for i in range(18)],9)}\n')
    for h,q in enumerate(parts):
        nm=f'NumPanel0Sol{s}'+'ABCDEF'[h]
        files[nm]=head('public import QED.Quadrature.ResidualCheck\n' if h==0 else f'public import QED.FourLoop.SetOneC.{last[-1]}\n',f'Group I(c), decimals: approximate solution on `(0, 1 / 2]`, part of `{tt[s]}`',
f'''The part of the solution of the first system with the factor `{tt[s]}`, times `{Lam}`, as
polynomials in `X = 2 x`, in units of `2 ^ (-{p})`. The order of the functions is that of
`Path.firstVals`; their coefficients of degree at most `4` are exact. The numbers are written by a
script.''',ns)+''.join(q)+end(ns)
        if h==0: last.append(nm)
        else: last[-1]=nm
t=head(''.join(f'public import QED.FourLoop.SetOneC.{q}\n' for q in last)+'public import QED.FourLoop.SetOneC.NumDigits\n','Group I(c), decimals: the data of the first panel `(0, 1 / 2]`',
'''The equations of the first system on this panel and the approximate solutions, as
`Digits.FirstData`. The numbers are written by a script.''',ns).replace('open QED.Quadrature.Residual\n','open QED.Quadrature.Residual\n')
cd=lambda c,b:code(c,b,False)
t+=f'\n/-- The denominator on the panel. -/\ndef den : Code :=\n  {cd(D,b)}\n'
for i in range(18): t+=f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n  ⟨{es[i]}, nil, {terms([cd(e,b) for e in row(i)]) if T[i] else "[]"}⟩\n'
t+=f'\n/-- The equations. -/\ndef eqs : List Row :=\n  {wrap([f"eqn{i}" for i in range(18)],9)}\n'
t+=f'\n/-- The denominator of the two integrals on the panel. -/\ndef denInt : Code :=\n  {cd(DV,bV)}\n'
for k in range(2): t+=f'\n/-- The equation of the integral {k}. -/\ndef eqnInt{k} : Row :=\n  ⟨{ev[k]}, nil, {terms([cd(e,bV) for e in TV[k]])}⟩\n'
t+=f'\n/-- The weights of the functions. -/\ndef wt : List ℕ :=\n{big(str(w),2)}\n'
t+=f'\n/-- The bounds of the errors at `x = 1 / 2`, in units of `2 ^ (-{ETA})`. -/\ndef errs : List ℕ :=\n{big(str(eta),2)}\n'
sel=lambda k:f'fun σ => ([{", ".join(f"sol{s}_{k}" if J[s][k-18] else "nil" for s in range(3))}] : List Code).getD σ nil'
t+=f'''
/-- The numbers of the first panel. -/
def data : Digits.FirstData where
  b := {b}
  a := {a}
  wd := {wd}
  n := {nl}
  p := {p}
  g := {g}
  δ := {dl}
  x := {x}
  y := {y}
  x₁ := 1
  y₁ := 100
  T := {TT}
  s := {SP}
  Λ := {Lam}
  m₁ := {m1}
  H₁ := 1
  D := den
  P := fun σ => ([sol0, sol1, sol2] : List (List Code)).getD σ []
  R := eqs
  w := wt
  b' := {bV}
  wd' := {wV}
  n' := {nv}
  g' := {gV}
  δ' := {dV}
  x' := {xV}
  y' := {yV}
  s' := {SP}
  m' := {mV}
  H' := 1
  D' := denInt
  J := {sel(18)}
  J' := {sel(19)}
  ρ := eqnInt0
  ρ' := eqnInt1
  c := {c}
  η := fun j => errs.getD j 0 / 2 ^ {ETA}

'''
t0=t; TH=[]
def thm(nm,st): TH.append((nm,f'theorem {nm} :\n'+'\n'.join(textwrap.wrap(st+' = true := by decide +kernel',96,initial_indent='    ',subsequent_indent='      ',break_long_words=False))+'\n'))
for s in range(3): thm(f'residual{s}',f'rows {b} {a} {wd} 5 {nl} den sol{s} sol{s} eqs')
thm('match_test',f'matchAll {b} {g} 0 1 2 den eqs Path.firstDen Path.firstNum')
thm('rate_test',f'rateAll 0 1 {m1} {dl} {x} {y} wt ((tl Path.firstDen).map (Int.mul (hd (tl Path.firstDen)))) (rests (tl Path.firstDen) Path.firstNum) {SP}')
thm('size_test',f'errAll 1 {TT} eqs wt'); thm('sign_test',f'signs 1 100 (tl Path.firstDen) Path.firstNum wt')
thm('origin_test',f'Path.originTest {a} {p} {Lam} data.P')
for k in range(2):
    for s in range(3): thm(f'integral{k}_{s}',f'row {bV} {a} {wV} 4 {nv} denInt sol{s} '+(f'sol{s}_{18+k}' if J[s][k] else 'nil')+f' eqnInt{k}')
    thm(f'match_int{k}',f'matchAll {bV} {gV} 0 1 2 denInt [eqnInt{k}] (Path.startDen ++ List.replicate 7 0) [Path.startNum.getD {k} []]')
    thm(f'rate_int{k}',f'rateAll 0 1 {mV} {dV} {xV} {yV} wt (Path.startDen.drop 4 ++ List.replicate 7 0) [Path.startNum.getD {k} []] {SP}')
F3=lambda n:f'by\n    intro σ; fin_cases σ\n    exacts [{", ".join(n%s for s in range(3))}]'
D_='by decide +kernel'
FL=[('length',D_),('side',D_),('pos',D_),('lengths',D_),('residual',F3('residual%d')),('system','match_test'),('rate','rate_test'),('size','size_test'),('sign','sign_test'),('origin','origin_test'),("side'",D_),
('residual₁',F3('integral0_%d')),('system₁','match_int0'),('rate₁','rate_int0'),('noInh₂',D_),('residual₂',F3('integral1_%d')),('system₂','match_int1'),('rate₂','rate_int1'),('posY',D_),('growth',D_),('bound',D_),('bound₁',D_),('bound₂',D_)]
t+='\n'.join(q for _,q in TH)+'\n/-- **The tests on the first panel.** -/\ntheorem tests : data.Tests where\n'+''.join(f'  {k} := {v}\n' for k,v in FL)+'''
/-- **The passage at `x = 1 / 2`** to the approximate solution on `[1 / 2, 3 / 4]`. -/
theorem joins : data.Joins := by
  unfold Digits.FirstData.Joins
  decide +kernel
'''
files['NumPanel0Data']=t0+end(ns)
t=head('public import QED.FourLoop.SetOneC.NumPanel0Data\n','Group I(c), decimals: the tests on the first panel `(0, 1 / 2]`','''The finite tests `Digits.FirstData.Tests` for the data of this panel, and the
comparison with the approximate solution on `[1 / 2, 3 / 4]` at the common end point.''',ns)+'\n'+t[len(t0):]
t+=''''''+end(ns)
files['NumPanel0']=t
for k,v in files.items(): open(f'{outd}/{k}.lean','w').write(v); print(k,'lines',v.count('\n'),'bytes',len(v.encode()),'longest',max(map(len,v.split('\n'))))
