"""Writes the Lean files TwinStartPanel<k>*.lean of one panel.  usage: panel.py K P OUTDIR"""
import sys, textwrap, json, os, pickle, math
from fractions import Fraction as Fr
from system import DD,NN
from amp import geom,rates,BR
from sol import system_at
from flint import fmpq
k=int(sys.argv[1]);p=int(sys.argv[2]);OUT=sys.argv[3] if len(sys.argv)>3 else 'out';S=8;n=56
so=pickle.load(open('sol.pkl','rb'));WP=so['WP'];assert WP>p+60
w=json.load(open('weights8.json'))['w'][k];a_,b_=[Fr(str(z)) for z in BR[k]]
rn=lambda v:(v+(1<<(WP-p-1)))>>(WP-p)
trim=lambda l:l[:max([i+1 for i,c in enumerate(l) if c],default=0)]
P=[trim([rn(c) for c in q]) for q in so['panels'][k]['P']];deg=max(map(len,P))-1
A,H,m=geom(BR[k][0],BR[k][1],S);g,D,N=system_at(A+H*S,H*S,m);T=[{} for _ in range(n)]
for (i,j),c in N.items():T[i][j]=c
bl=lambda x:x.bit_length();mx=lambda ls:max((abs(c) for l in ls for c in l),default=0)
a=bl(mx(P))+1;b=bl(max(mx([D]),mx(N.values())))+1
def mulp(x,y):
    if not x or not y:return []
    W=bl(mx([x]))+bl(mx([y]))+bl(min(len(x),len(y)))+2;v=sum(c<<(W*i) for i,c in enumerate(x))*sum(c<<(W*i) for i,c in enumerate(y));o=[];h=1<<(W-1);M_=(1<<W)-1
    for i in range(len(x)+len(y)-1):
        t=v&M_;v>>=W
        if t>=h:t-=1<<W;v+=1
        o.append(t)
    return o
def add(x,y,s=1):
    x=list(x)+[0]*(len(y)-len(x))
    for i,c in enumerate(y):x[i]+=s*c
    return x
der=lambda q:[i*c for i,c in enumerate(q)][1:]
es=[];nl=1
for i in range(n):
    r=mulp(D,der(P[i]))
    for j,c in T[i].items():r=add(r,mulp(c,P[j]),-1)
    r=trim(r);es.append(max(1,bl(mx([r]))));nl=max(nl,len(r))
size=max(sum(len(c) for c in r.values()) for r in T);lP=max(map(len,P))
wd=bl(len(D)*2**b*lP*2**a+size*2**b*2**a+2**a+2**(max(es)+1))
ra=rates(A,H,m,S);dl=min(l for l,_ in ra);assert dl>0;y=1000
x=max(-(-y*sum(v*w[j] for (i_,j),v in T_.items() if i_==i)//(w[i]*ld)) for ld,T_ in ra for i in range(n))
dd=2**(p+40);dn=max(-(-(2**es[i]*nl*g*dd)//(w[i]*2**p*H*S*dl)) for i in range(n))
le=float(b_-a_);lg=lambda f:math.log2(f) if f>0 else -math.inf
ws=[max([bl(abs(q[t])) for q in P if len(q)>t]+[1])+1 for t in range(lP)]
def pk(c):
    x_=0;s=0
    for v,u in zip(c,ws):assert -(1<<(u-1))<=v<(1<<(u-1));x_|=(v+(1<<(u-1)))<<s;s+=u
    return x_
def unp(c):
    X=pk(c);o=0
    for t,u in enumerate(ws[:len(c)]):o+=((X%(1<<u))+(1<<(a-1))-(1<<(u-1)))<<(a*t);X>>=u
    return o
assert all(unp(c)==sum((v+(1<<(a-1)))<<(a*t) for t,v in enumerate(c)) for c in P)
print(f'panel {k} [{a_},{b_}] m {m} A {A} H {H} degree {deg} p {p} a {a} b {b} wd {wd} n {nl} e {min(es)}..{max(es)}')
print(f'  rate {x}/{y}, factor exp(..) = 2^{x/y*le/math.log(2):.2f}; residual per weight dn/dd = 2^{lg(Fr(dn,dd)):.1f}, times length 2^{lg(dn/dd*le):.1f}; largest weight 2^{lg(max(w)):.1f}; bits of solution: stored {sum(sum(ws[:len(c)]) for c in P)}, with one width {sum(a*len(c) for c in P)}')
NS=f'QED.ChainPilot.Twin.Space.Start.Panel{k}';FN=f'TwinStartPanel{k}'
def big(X,ind=4,bits=352):
    if X<1<<320:return hex(X)
    r=[]
    while X:r.append(hex(X&((1<<bits)-1)));X>>=bits
    return '(join %d [\n%s])'%(bits,',\n'.join(' '*ind+q for q in r))
def code(l,b):
    if not l:return 'nil'
    h_=1<<(b-1);assert all(-h_<=c<h_ for c in l);return '⟨%d, %s⟩'%(len(l),big(sum((c+h_)<<(b*i) for i,c in enumerate(l))))
wrap=lambda s,i=2:'\n'.join(textwrap.wrap(s,98,initial_indent=' '*i,subsequent_indent=' '*(i+2)))
head=lambda imp,title,text,ns=NS,op='open QED.Quadrature.Residual\n':'/-\nReleased under Apache 2.0.\n-/\nmodule\n\n'+''.join(f'public import {q}\n' for q in imp)+f'\n/-!\n# {title}\n\n'+'\n'.join(textwrap.wrap(text+' The numbers are written by a script.',98))+f'\n-/\n\n@[expose] public section\n\n{op}\nnamespace {ns}\n'
tail=lambda ns=NS:f'\nend {ns}\n\nend\n';files={};iv=f'[{a_}, {b_}]';MOD='QED.FourLoop.SetTwoB.'
lst=lambda nm,ty,xs,doc:f'\n/-- {doc} -/\ndef {nm} : {ty} :=\n'+wrap('['+', '.join(xs)+']')+'\n'
def rowlist(i):
    J=[j for (q,j) in NN if q==i];return [NN.get((i,j),[]) for j in range(max(J)+1)] if J else []
R_=[rowlist(i) for i in range(n)]   # the lists of the system in Lean are panelDen, panelNum (TwinSpaceStartPanelData.lean), compared by cmp.py
s=[f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  '+(f'unpack {a} width {len(P[i])} {big(pk(P[i]))}\n' if P[i] else 'nil\n') for i in range(n)]
cur=[];ln=0;parts=[]
for t in s:
    c=t.count('\n')+1
    if cur and ln+c>1300:parts.append(cur);cur=[];ln=0
    cur.append(t);ln+=c
parts.append(cur);s1=[]
sec='open QED.Quadrature.Residual QED.Quadrature.Residual.Stored\n\nnoncomputable section\n'
for q,c in enumerate(parts):
    f=f'{FN}Sol{q+1}';s1.append(MOD+f)
    files[f]=head(['QED.Quadrature.ResidualUnpack'] if q==0 else [s1[0]],f'The system in `t`: approximate solution on `{iv}`',f'The fifty-six functions as polynomials of degree at most {deg} in `X`, where `t = ({A+H*S} + {H*S} X) / {m}`, in units of `2 ^ (-{p})`. The coefficients are stored with one width for each order.',NS,sec)+(lst('width','List ℕ',map(str,ws),'The widths of the stored coefficients.') if q==0 else '')+''.join(c)+f'\nend {NS}\n\nend\nend\n'
data=f'\n/-- The denominator of the system on the panel. -/\ndef den : Code :=\n  {code(D,b)}\n'
for (i,j) in sorted(N):data+=f'\n/-- The coefficient of the function {j} in the equation {i}. -/\ndef co{i}_{j} : Code :=\n  {code(N[i,j],b)}\n'
for i in range(n):data+=f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n'+wrap(f'⟨{es[i]}, nil, ['+', '.join(f'co{i}_{j}' if j in T[i] else 'nil' for j in range(len(R_[i])))+']⟩')+'\n'
data+=lst('eqs','List Row',[f'eqn{i}' for i in range(n)],'The equations.')+lst('wt','List ℕ',map(str,w),'The weights of the functions.')
data+=lst('sol','List Code',[f'sol{i}' for i in range(n)],'The approximate solution.').replace('\ndef','\nnoncomputable def')
files[FN+'Data']=head(s1+['QED.Quadrature.ResidualCheck'],f'The system in `t`: the equations on `{iv}`','The approximate solution, the packed equations and the weights of the functions.')+data+tail()
pb=str(b_) if b_.denominator==1 else '(%s)'%b_;mc,mr=(a_+b_)/2,(b_-a_)/2;fx=Fr(x,y)*(b_-a_)
mid_=f'({A} + {H} * ({S} : ℕ)) ({H} * ({S} : ℕ)) {m}'
files[FN]=head([MOD+FN+'Data',MOD+'TwinSpaceStartPanel','QED.Quadrature.ResidualFrom'],f'The system in `t`: the tests on `{iv}`','The finite tests of the residual, of the coefficients of the system and of the growth constant, and the bound of the error.',NS,'open Set QED.Quadrature.Residual\n')+f'''
/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ {p+40}

theorem scale_cast : (scale : ℝ) = 2 ^ {p+40} := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 {m} && Nat.ble 1 {y} &&
    Nat.ble 1 {big(dl)} && Nat.ble 1 {S} &&
    Nat.ble 1 {big(g)} && Nat.ble 1 scale && decide ((0 : ℤ) < {H}) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows {b} {a} {wd} 0 {nl} den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll {b} {big(g)}
    {mid_}
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll {A} {H} {m}
    {big(dl)}
    {x} {y} wt panelDen panelNum {S} = true := by decide +kernel

theorem size_test : errAll ({nl} * ({big(g)} * scale))
    ({dn} * (2 ^ {p} * (({H} : ℤ).toNat * {S} *
      {big(dl)}))) eqs wt = true := by decide +kernel

/-- **The panel `{iv}`.** An error at one point bounds the error at every point. -/
theorem error {{e τ : ℝ}} (hτ : τ ∈ Icc ({a_} : ℝ) {pb})
    (he : ∀ i, |wide 32 τ i - fn {a} {p} sol ({mc} : ℝ) ({mr} : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc ({a_} : ℝ) {pb}, ∀ i, |wide 32 t i - fn {a} {p} sol ({mc} : ℝ) ({mr} : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp ({fx}) *
        (e + {dn} / scale * {b_-a_ if (b_-a_).denominator==1 else '(%s)'%(b_-a_)})) := by
  have hm : mid {A} {H} {S} {m} = ({mc} : ℝ) := by norm_num [mid]
  have hr : rad {H} {S} {m} = ({mr} : ℝ) := by norm_num [rad]
  have ha : ({mc} : ℝ) - {mr} = {a_} := by norm_num
  have hb : ({mc} : ℝ) + {mr} = {b_} := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := {p}) (n := {nl})
    (g := {big(g)}) (dd := scale) (dn := {dn})
    (A := {A}) (H := {H}) (m := {m}) (s := {S}) (δ := {big(dl)}) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)
'''+tail()
os.makedirs(OUT,exist_ok=True)
for f,t in files.items():
    open(f'{OUT}/{f}.lean','w').write(t);L=t.split('\n')
    if len(L)>1500 or max(map(len,L))>100:print('  !!',f,len(L),max(map(len,L)))
print('  files',{f:(t.count('\n'),len(t.encode())) for f,t in files.items()},'bytes',sum(len(t.encode()) for t in files.values()))
json.dump(dict(p=p,E=x/y*le,d=lg(dn/dd*le),bytes=sum(len(t.encode()) for t in files.values())),open(f'{OUT}/sum{k}_{p}.json','w'))
