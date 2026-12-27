"""Writes NumPanelEnd.lean, NumPanelEndJoin.lean, NumPanelEndSol0..3.lean.  Usage: write_end_panel.py PRECISION OUTDIR WEIGHT_STEPS PANELDIR."""
import sys
from lean_text import *
from path_lists import d_,G_
from panel_rates import shift,norm1
import pickle,math,textwrap
from fractions import Fraction as Fr
p,outd=int(sys.argv[1]),sys.argv[2]; s=int(sys.argv[3]) if len(sys.argv)>3 else 1; H=1; m=128*s; H2=2*H*s; N=20; LV=4
data=pickle.load(open('solutions.pkl','rb')); SC=data['p']+data['GU']; assert p<=data['p']-20; rn=lambda v:(v+(1<<(SC-p-1)))>>(SC-p); o=data['panels'][6]; L=o['logs']; assert L<=LV,L
ln=max(max(len(c) for r in G_ for c in r),len(d_)); d1=(d_+[0]*(ln-len(d_)))[1:]; d0=d1[0]
# codes
fac=lambda l:[H2*m**(ln-len(l))*c for c in shift(0,H2,m,l)]
D=[m*c for c in shift(0,H2,m,[0]+d1)]; T=[[fac(G_[i][j]) if G_[i][j] else [] for j in range(N)] for i in range(N)]; C=[fac([-(k+1)*c for c in d1]) for k in range(LV-1)]
g=0
for f in [D]+[c for r in T for c in r]+C:
    for c in f: g=math.gcd(g,c)
D=[c//g for c in D]; T=[[[c//g for c in f] for f in r] for r in T]; C=[[c//g for c in f] for f in C]
# the data of panel_solutions: same functions, same variable X = t/b
n=int(p/2.19)+6; raw=[[None]*N for _ in range(LV)]
for k in range(LV):
    for i in range(N):
        raw[k][i]=[rn(v) for v in o['P'][17*k+i][:n]] if (i<17 and k<L) else ([rn(o['P'][17*L+i-17][0])] if i>=17 and k==0 else [])
R0=[[G_[i][j][0] if G_[i][j] else 0 for j in range(N)] for i in range(N)]
c0=[[(raw[k][i][0] if raw[k][i] else 0) for i in range(N)] for k in range(LV)]; print('constant coefficients',[(k,i,round(c0[k][i]/2**p,6)) for k in range(LV) for i in range(N) if abs(c0[k][i])>8])
# exact constants: free entries 8, 9, 15..19 of the level 0; the other levels from N c_k = (k+1) d0 c_(k+1)
z=[c0[0][i] if i in (8,9,15,16,17,18,19) else 0 for i in range(N)]; lev=[z]
for k in range(LV-1):
    q=[Fr(sum(R0[i][j]*lev[k][j] for j in range(N)),(k+1)*d0) for i in range(N)]; assert all(v.denominator==1 for v in q); lev.append([int(v) for v in q])
assert all(sum(R0[i][j]*lev[LV-1][j] for j in range(N))==0 for i in range(N)); print('largest change of a constant',max(abs(lev[k][i]-c0[k][i]) for k in range(LV) for i in range(N)))
P=[]
for k in range(LV):
    for i in range(N): q=list(raw[k][i]) or [0]; q[0]=lev[k][i]; P.append(trim(q))
a=max(max(map(abs,c)) for c in P if c).bit_length()+1; b=max(max(map(abs,c)) for c in [D]+C+[c for r in T for c in r if c]).bit_length()+1
es=[]; nl=0
for k in range(LV):
    for i in range(N):
        r={N*k+j:c for j,c in enumerate(T[i]) if c}
        if k+1<LV: r[N*(k+1)+i]=C[k]
        q=trim(residual(D,r,P,N*k+i)); assert not q or q[0]==0,(k,i,q[0]); es.append(max(1,max(map(abs,q),default=1).bit_length())); nl=max(nl,len(q))
nn=nl-1
size=max(sum(len(c) for c in r) for r in T)+len(d1)+1; wd=(len(D)*2**b*max(map(len,P))*2**a+size*2**b*2**a+2**a+2**(max(es)+1)).bit_length()+1
# weights
w=pickle.load(open('end_weights_%d.pkl'%s,'rb'))[0]
for _ in range(60):
    for i in range(N):
        off=2*sum(abs(R0[i][j])*w[j] for j in range(N) if j!=i); den=d0+2*R0[i][i]; w[i]=max(w[i],-(-off//den))
sc=min(w); w=[int(v) for v in w]
assert all(2*sum(abs(R0[i][j])*w[j] for j in range(N))<=(d0+2*R0[i][i]+2*abs(R0[i][i]))*w[i] for i in range(N))
lin=lambda u,v,l,k:[u*(l[i] if i<len(l) else 0)+v*(k[i] if i<len(k) else 0) for i in range(max(len(l),len(k)))]
RD=[d0*c for c in d1]; RN=[[lin(d0,-R0[i][j],G_[i][j][1:],d1[1:]) for j in range(N)] for i in range(N)]; dl=None; ld=[]; rs=[]
for k in range(s):
    A=H*(2*k+1); sd=shift(A,H,m,RD); v=abs(sd[0])-norm1(sd[1:]); ld.append(v); rs.append([sum(m**(len(RD)-len(RN[i][j]))*norm1(shift(A,H,m,RN[i][j]))*w[j] for j in range(N)) for i in range(N)])
dl=min(ld); y=10; x=max(-(-y*r[i]//(w[i]*v)) for r,v in zip(rs,ld) for i in range(N))
dlt=abs(D[1])-sum(map(abs,D[2:])); assert dlt>0 and D[0]==0
dd=2**(p+10); dn=max(-(-(2**es[N*k+i]*nn*m*dd)//(w[i]*2**p*2*H*s*dlt)) for k in range(LV) for i in range(N))
# errors as rational numbers: 8e12 / 2^p at x = 63/64 in units of the weights of panel 5
q5=pickle.load(open(f'{sys.argv[4]}/panel5.pkl','rb')); w5=q5['w']; FE=8*10**12
jump=[abs(sum(a_)-sum(b_)) for a_,b_ in zip(q5['P'],P[:N])]; print('jumps at 63/64, units 2^-p',jump)
eN=max(-(-(w5[i]*FE+jump[i])//w[i]) for i in range(N)); e_=Fr(eN,2**p); c=-(-x//(64*y)); d_q=59*Fr(dn,dd)
ER=e_+(Fr(x,y)*(3**c*(e_+d_q/64))+d_q)/32; dN=[-(-(w[i]*ER*2**p).numerator//(w[i]*ER*2**p).denominator) for i in (15,16)]
print('e',eN,'c',c,'delta V %.3g'%(dN[0]/2**p),'delta W %.3g'%(dN[1]/2**p),'total for V + pi^2 W %.3g'%((dN[0]+10*dN[1])/2**p))
# text
ns='PanelEnd'; names=[]
ttl='Group I(c), decimals: approximate solution near `x = 1`'
def body(k): return ''.join(f'\n/-- The level {k} of the function of index {i}. -/\ndef sol{k}_{i} : Code :=\n  {code(P[N*k+i],a)}\n' for i in range(N) if P[N*k+i])
for k in range(LV):
    t=head('public import QED.Quadrature.ResidualCheck\n',ttl+f', level {k}',f'''The factors of `log (64 t) ^ {k}`, for the functions of the second system in the order of
`Path.secondVals`, as polynomials in `X = 64 t`, `t = 1 - x`, in units of `2 ^ (-{p})`. The numbers
are written by a script.''',ns)+body(k)+end(ns); open(f'{outd}/NumPanelEndSol{k}.lean','w').write(t); names.append((k,t.count('\n'),len(t),max(map(len,t.split('\n')))))
nm=lambda k,i:f'sol{k}_{i}' if P[N*k+i] else 'nil'
ilist=lambda l:'['+', '.join(map(str,l))+']'
def big(l,ind): return '\n'.join(textwrap.wrap(l,98-ind,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False))
t=head(''.join(f'public import QED.FourLoop.SetOneC.NumPanelEndSol{k}\n' for k in range(LV))+'public import QED.FourLoop.SetOneC.NumDigits\n','Group I(c), decimals: the tests on the last panel `(0, 1 / 64]` in `t = 1 - x`','''The second system in the variable `t`, its equations for the four powers of the logarithm, and the
finite tests of `Digits.LastData.Tests`. The numbers are written by a script.''',ns).replace('open QED.Quadrature.Residual\n','open QED.Quadrature.Residual PathEnd\n').replace('open QED.Quadrature.Residual PathEnd\n\nnamespace QED.FourLoop.DressedLoop.Num.PanelEnd\n','open QED.Quadrature.Residual\n\nnamespace QED.FourLoop.DressedLoop.Num.PanelEnd\n\nopen PathEnd Digits\n')
t+=f'''
/-- The weights of the functions. -/
def wt : List ℕ :=
{big(ilist(w),2)}

/-- The common denominator is `t` times this polynomial in `t`. -/
def den1 : List ℤ :=
{big(ilist(d1),2)}
'''
for i in range(N):
    t+=f'\n/-- The numerators of the row {i}. -/\ndef num{i} : List (List ℤ) :=\n'+big('['+', '.join(ilist(c) for c in G_[i])+']',2)+'\n'
t+=f'\n/-- The numerators of the system in the variable `t`. -/\ndef num : List (List (List ℤ)) :=\n  {wrap(["num%d"%i for i in range(N)])}\n'
t+=f'\n/-- The denominator on the panel. -/\ndef den : Code :=\n  {code(D,b,False)}\n'
for k in range(LV-1): t+=f'\n/-- The coupling of the level {k} to the next one. -/\ndef couple{k} : Code :=\n  {code(C[k],b,False)}\n'
for i in range(N): t+=f'\n/-- The entries of the row {i}. -/\ndef term{i} : List Code :=\n  {terms([code(T[i][j],b,False) if T[i][j] else "nil" for j in range(N)]) if any(T[i]) else "List.replicate 20 nil"}\n'
t+='''
/-- The equation of the function `i` in the level `k`. -/
def level (k i e : ℕ) (T : List Code) (c : Code) : Row :=
  ⟨e, nil, List.replicate (20 * k) nil ++ (T ++ (List.replicate i nil ++
    (c :: List.replicate (59 - 20 * k - i) nil)))⟩

/-- The equation of a function in the last level. -/
def last (e : ℕ) (T : List Code) : Row := ⟨e, nil, List.replicate 60 nil ++ T⟩
'''
rl=[(f'level {k} {i} {es[N*k+i]} term{i} couple{k}' if k<LV-1 else f'last {es[N*k+i]} term{i}') for k in range(LV) for i in range(N)]
t+=f'\n/-- The equations. -/\ndef eqs : List Row :=\n  {wrap(rl,2)}\n'
t+=f'\n/-- The approximate solution: the index is that of the function plus `20 k` for the level `k`. -/\ndef sol : List Code :=\n  {wrap([nm(k,i) for k in range(LV) for i in range(N)],9)}\n'
t+=f'''
/-- The numbers of the last panel. -/
def data : LastData where
  b := {b}
  a := {a}
  wd := {wd}
  n := {nn}
  p := {p}
  g := {g}
  δ := {dl}
  δ' := {dlt}
  x := {x}
  y := {y}
  dn := {dn}
  dd := 2 ^ {p+10}
  s := {s}
  c := {c}
  H := {H}
  m := {m}
  D := den
  P := sol
  R := eqs
  w := wt
  d₁ := den1
  G := num
  e := {eN} / 2 ^ {p}
  δ₁ := {dN[0]} / 2 ^ {p}
  δ₂ := {dN[1]} / 2 ^ {p}

theorem system_test : endSystem den1 num = true := by decide +kernel

theorem residual_test : rows {b} {a} {wd} 1 {nn} den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll {b} {g} 0 (2 * {H} * ({s} : ℕ)) {m} den eqs
    (0 :: den1) (levels 4 wt.length den1 num) = true := by decide +kernel

theorem rate_test : rateAll 0 {H} {m} {dl} {x} {y} wt
    (regDen den1) (regNum wt.length den1 num) {s} = true := by decide +kernel

theorem size_test : errAll ({nn} * {m} * 2 ^ {p+10})
    ({dn} * (2 ^ {p} * (2 * ({H} : ℤ).toNat * {s} *
      {dlt}))) eqs (levelWeights 4 wt) = true := by decide +kernel

/-- **All tests on the last panel.** -/
theorem tests : data.Tests where
  system := system_test
  length := by decide +kernel
  width := by decide +kernel
  side := by decide +kernel
  residual := residual_test
  equations := match_test
  rate := rate_test
  lower := by decide +kernel
  size := size_test
  residue := by decide +kernel
  pole := by decide +kernel
  growth := by decide +kernel
  nonneg := by decide +kernel
  bound := by decide +kernel
  lengths := by decide +kernel
'''+end(ns)
open(f'{outd}/NumPanelEnd.lean','w').write(t)
Lb=x/y/64; dq=59*dn/dd
print('end panel p',p,'a',a,'b',b,'wd',wd,'terms',max(map(len,P)),'m',m,'x/y',x,'/',y,'exponent %.3f'%Lb,'d=59dn/dd 2^%.1f'%math.log2(dq),'files',names,'tests lines',t.count('\n'),'bytes',len(t.encode()),'long',max(map(len,t.split('\n')))); print('weights',w)
pickle.dump(dict(P=P,a=a,w=w,L=x/y,dq=dq,b=1/64),open(f'{outd}/panelend.pkl','wb'))

t=head('public import QED.FourLoop.SetOneC.NumPanelEnd\n','Group I(c), decimals: the last panel against the regular panels','''The approximate solutions on `[31 / 32, 63 / 64]` and on `[63 / 64, 1)` at their common end point,
with the error collected on the regular panels.''',ns).replace('open QED.Quadrature.Residual\n\n','')+'''
/-- **The passage at `x = 63 / 64`.** -/
theorem joins : data.Joins := by
  unfold Digits.LastData.Joins
  decide +kernel
'''+end(ns)
PI2=__import__('mpmath'); PI2.mp.dps=110; pv=int(PI2.floor(PI2.pi**2*10**100)); val=Fr(lev[0][15],2**p)+Fr(pv,10**100)*Fr(lev[0][16],2**p); print('V + pi^2 W from the data',PI2.nstr(PI2.mpf(val.numerator)/val.denominator,60))
for NN in range(56,40,-1):
    v=Fr(round(val*10**(NN+1)),10**(NN+1))
    if abs(val-v)+Fr(dN[0]+10*dN[1],2**p)+Fr(1,10**100)<=Fr(1,10**NN): print('N',NN,'v',v.numerator*(10**(NN+1)//v.denominator),'/10^',NN+1); break
t=t.replace(end(ns),f'''
/-- **The value of the coefficient from the data**, with all errors of the last panel. -/
theorem value_bound : |data.value -
    {v.numerator*(10**(NN+1)//v.denominator)} / 10 ^ {NN+1}| +
      data.valueErr ≤ 1 / 10 ^ {NN} := by decide +kernel
'''+end(ns)); open(f'{outd}/NumPanelEndJoin.lean','w').write(t)
