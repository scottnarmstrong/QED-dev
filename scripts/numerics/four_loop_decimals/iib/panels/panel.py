"""Writes the Lean files TwinPanel<k>*.lean of one panel.  usage: panel.py K P - PIECES OUTDIR"""
import sys, textwrap;from base import *
k=int(sys.argv[1]);p=int(sys.argv[2]);a_,b_=PANELS[k];rat=(b_-a_)/2/min((a_+b_)/2,1-(a_+b_)/2)
deg=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='-' else int(p/-math.log2(rat))+2
S=int(sys.argv[4]) if len(sys.argv)>4 else 8;OUT=sys.argv[5] if len(sys.argv)>5 else 'out'
import os;os.makedirs(OUT,exist_ok=True)
ch=pickle.load(open('chain.pkl','rb'));PB=ch['PB'];w=pickle.load(open('weights.pkl','rb'))[k];assert PB>p+60
rn=lambda v:(v+(1<<(PB-p-1)))>>(PB-p)
trim=lambda l:l[:max([i+1 for i,c in enumerate(l) if c],default=0)]
P=[trim([rn(c) for c in q[:deg+1]]) for q in ch['P'][k]]
A,H,m=geo(a_,b_,S);d=pad(Dl,Nl);dE=pad(El,Cl)
g,D,N=codes(A+H*S,H*S,m,Nl,d);gE,DE,CE=codes(A+H*S,H*S,m,Cl,dE)
T=[{} for _ in range(n)]
for (i,j),c in N.items():T[i][j]=c
bl=lambda x:x.bit_length();mx=lambda ls:max((abs(c) for l in ls for c in l),default=0)
a=bl(mx(P))+1;b=bl(max(mx([D]),mx(N.values())))+1;bE=bl(max(mx([DE]),mx(CE.values())))+1
# products by packing in big integers
def mulp(x,y):
    if not x or not y:return []
    W=bl(mx([x]))+bl(mx([y]))+bl(min(len(x),len(y)))+2;v=sum(c<<(W*i) for i,c in enumerate(x))*sum(c<<(W*i) for i,c in enumerate(y));o=[];h=1<<(W-1);M_=(1<<W)-1
    for i in range(len(x)+len(y)-1):
        t=v&M_;v>>=W
        if t>=h:t-=1<<W;v+=1
        o.append(t)
    return o
def add(x,y,s=1):
    if len(x)<len(y):x=x+[0]*(len(y)-len(x))
    else:x=list(x)
    for i,c in enumerate(y):x[i]+=s*c
    return x
der=lambda q:[i*c for i,c in enumerate(q)][1:]
es=[];nl=1
for i in range(n):
    r=mulp(D,der(P[i]))
    for j,c in T[i].items():r=add(r,mulp(c,P[j]),-1)
    r=trim(r);es.append(max(1,bl(mx([r]))));nl=max(nl,len(r))
size=max(sum(len(c) for c in r.values()) for r in T);lP=max(map(len,P))
need=len(D)*2**b*lP*2**a+size*2**b*2**a+2**a+2**(max(es)+1);wd=bl(need)
ra=rates(A,H,m,S,Nl,d);dl=min(l for l,_ in ra);assert dl>0,'rate test impossible';y=1000
x=max(-(-y*sum(v*w[j] for (i_,j),v in T_.items() if i_==i)//(w[i]*ld)) for ld,T_ in ra for i in range(n))
nd=len(d)
uF=max(bl(m**nd*sum(w[j]*norm1(T[i][j]) if 0 else w[j]*norm1(Nl[i,j]) for j in T[i])) for i in range(n) if T[i]);WF=max(uF+1,bl(nd*max(len(r) for r in T)*2**(uF+1)+1))
dd=2**(p+40);dn=max(-(-(2**es[i]*nl*g*dd)//(w[i]*2**p*H*S*dl)) for i in range(n))
# integral: D_E J' = F, J in units 2^-p0, p0=p, o=p
F=[]
for i in range(n):
    q=[]
    for j in (0,1):
        if (i,j) in CE:q=add(q,mulp(CE[i,j],P[j]))
    F=add(F,mulp(P[i],q))
o=p;Jc=[0];q0=DE[0];F=F+[0]*(2*deg+40)
for t in range(deg+15):
    s=F[t]-sum(DE[u]*(t+1-u)*Jc[t+1-u]*2**o for u in range(1,min(t,len(DE)-1)+1));q_=q0*(t+1)*2**o;q_,s=abs(q_),(s if q_>0 else -s);Jc.append((2*s+q_)//(2*q_))
Jc=trim(Jc);rj=trim(add([c<<o for c in mulp(DE,der(Jc))],F,-1));eJ=max(1,bl(mx([rj])));nJ=len(rj);a0=bl(mx([Jc]))+1
wt_=sum(len(P[i])*2**a*sum(len(CE.get((i,j),[])) for j in (0,1))*2**bE*2**a for i in range(n))
wJ=bl(2**o*len(DE)*2**bE*len(Jc)*2**a0+wt_+2**(eJ+1))
h=20;B=[max(1,-(-2**h*norm1(q)//2**p)) for q in P];w2,B2=w[:2],B[:2]
raE=rates(A,H,m,S,Cl,dE);dlE=min(l for l,_ in raE);assert dlE>0;yE=1000
xE=max(-(-yE*sum(v*(B[i]*w2[j]+w[i]*B2[j]+w[i]*w2[j]) for (i,j),v in T_.items())//ld) for ld,T_ in raE)
val=lambda q,s:sum(c if s>0 or i%2==0 else -c for i,c in enumerate(q))
I=Fr(val(Jc,1)-val(Jc,-1),2**p)
lead0=abs(D[0])-norm1(D[1:]);lE=abs(DE[0])-norm1(DE[1:])
le=float(b_-a_);G=math.exp(x/y*le)
lg=lambda f:math.log2(f) if f>0 else -math.inf
print(f'panel {k} [{a_},{b_}] m {m} A {A} H {H} S {S} degree {deg} p {p} a {a} b {b} bE {bE} wd {wd} wJ {wJ} a0 {a0} aJ {len(Jc)}')
cx=-(-x*2*H*S//(y*m));print(f'  c {cx}')
print(f'  rate {x}/{y} exponent {x/y*le:.2f}; residual per weight dn/dd = 2^{lg(Fr(dn,dd)):.1f}; residual of J 2^{eJ-2*p}; form bound x/(y 2^h) = 2^{math.log2(xE/yE)-h:.1f}; lead of readDen on the whole panel positive: {lE>0}')
print(f'  integral over the panel /4 = {float(I/4):.16f}')
def fast(ls,g_,b__,n_):      # bound 2^B of the sums of absolute values, width of the test
    B_=bl(max(norm1(l) for l in ls));return B_,bl(g_*2**b__+(H*S+m)*2**B_*(A+H*S+H*S+m)**n_+1)
BM,wM=fast([d]+list(Nl.values()),g,b,len(d));BR,wR=fast([dE]+list(Cl.values()),gE,bE,len(dE))
_cb=lambda i,j:B[i]*w[j]+w[i]*B[j]+w[i]*w[j]
uE=max(bl(m**len(dE)*sum(_cb(i,j)*norm1(Cl[i,j]) for j in (0,1) if (i,j) in Cl)) for i in range(n));WE=max(uE+1,bl(len(dE)*2*2**(uE+1)+1))
SHORT=os.environ.get('FORM','short')=='short'      # short: digits of different lengths and coefficients of the system computed in the kernel (ResidualPack)
# ---- Lean text
NS=f'QED.ChainPilot.Twin.Space.Path.Panel{k}';FN=f'TwinPanel{k}'
def big(X,ind=4,bits=352):
    if X<1<<300:return hex(X)
    r=[]
    while X:r.append(hex(X&((1<<bits)-1)));X>>=bits
    return '(join %d [\n%s])'%(bits,',\n'.join(' '*ind+q for q in r))
def code(l,b):
    if not l:return 'nil'
    h_=1<<(b-1);assert all(-h_<=c<h_ for c in l);return '⟨%d, %s⟩'%(len(l),big(sum((c+h_)<<(b*i) for i,c in enumerate(l))))
wrap=lambda s,i=2:'\n'.join(textwrap.wrap(s,98,initial_indent=' '*i,subsequent_indent=' '*(i+2)))
def head(imp,title,text):
    return '/-\nReleased under Apache 2.0.\n-/\nmodule\n\n'+''.join(f'public import {q}\n' for q in imp)+f'\n/-!\n# {title}\n\n'+'\n'.join(textwrap.wrap(text+' The numbers are written by a script.',98))+f'\n-/\n\n@[expose] public section\n\nopen QED.Quadrature.Residual\n\nnamespace {NS}\n'
end=f'\nend {NS}\n\nend\n';files={}
lst=lambda nm,ty,xs,doc:f'\n/-- {doc} -/\ndef {nm} : {ty} :=\n'+wrap('['+', '.join(xs)+']')+'\n'
def split(items,tag,imp,title,text):
    """items: list of definitions; files of at most 1300 lines"""
    cur=[];ln=0;r=[]
    for t in items:
        c=t.count('\n')+1
        if cur and ln+c>1300:r.append(cur);cur=[];ln=0
        cur.append(t);ln+=c
    r.append(cur);nm=[]
    for q,c in enumerate(r):f=f'{FN}{tag}{q+1}';files[f]=head(imp,title,text)+''.join(c)+end;nm.append('QED.FourLoop.SetTwoB.'+f)
    return nm
iv=f'[{a_}, {b_}]'
s1=split([f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  {code(P[i],a)}\n' for i in range(n)],'Sol',['QED.Quadrature.ResidualCheck'],f'The system in `u`: approximate solution on `{iv}`',f'The fifty-four functions in the order of `Path.order`, as polynomials of degree at most {deg} in `X`, where `u = ({A+H*S} + {H*S} X) / {m}`, in units of `2 ^ (-{p})`.')
wid=lambda ls:[max(abs(l[t]).bit_length()+1 if t<len(l) else 1 for l in ls) for t in range(max(map(len,ls)))]
def short(l,W):
    x=0;sh=0
    for c,u in zip(l,W):
        assert -(1<<(u-1))<=c<(1<<(u-1));x|=(c+(1<<(u-1)))<<sh;sh+=u
    return f'unpack \x02 width {len(l)} '+big(x)
if SHORT:
    for f in list(files):del files[f]
    W_=wid(P);PK=['QED.Quadrature.ResidualUnpack']
    s1=split([lst('width','List ℕ',map(str,W_),'The widths of the stored coefficients.')]+[f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  {short(P[i],W_)}\n'.replace('\x02',str(a)) for i in range(n)],'Sol',PK,f'The system in `u`: approximate solution on `{iv}`',f'The fifty-four functions in the order of `Path.order`, as polynomials of degree at most {deg} in `X`, where `u = ({A+H*S} + {H*S} X) / {m}`, in units of `2 ^ (-{p})`.')
    for q,f_ in enumerate(s1):
        f_=f_.split('.')[-1];files[f_]=files[f_].replace('open QED.Quadrature.Residual\n','open QED.Quadrature.Residual QED.Quadrature.Residual.Stored\n\nnoncomputable section\n')
        files[f_]=files[f_][:-len('end\n')]+'end\nend\n'
        if q:files[f_]=files[f_].replace('public import QED.Quadrature.ResidualUnpack','public import '+s1[0])
def rowdef(i):
    t=', '.join('nil' if j not in T[i] else '\x00%d'%j for j in range(n));t=wrap(t,4)
    import re
    return f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n  ⟨{es[i]}, nil, [\n'+t+']⟩\n'
ents=[];bod=[]
for i in range(n):
    for j in T[i]:ents.append(f'\n/-- The coefficient of the function {j} in the equation {i}. -/\ndef co{i}_{j} : Code :=\n  {code(T[i][j],b)}\n')
s2=[] if SHORT else split(ents,'Co',['QED.Quadrature.ResidualCheck'],f'The system in `u`: the coefficients on `{iv}`',f'The numerators of the system on the panel as polynomials in `X`, where `u = ({A+H*S} + {H*S} X) / {m}`.')
data=f'\n/-- The denominator of the system on the panel. -/\ndef den : Code :=\n  {code(D,b)}\n'
for i in range(n):data+=f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n'+wrap(f'⟨{es[i]}, nil, ['+', '.join(f'co{i}_{j}' if j in T[i] else 'nil' for j in range(n))+']⟩')+'\n'
data+=lst('eqs','List Row',[f'eqn{i}' for i in range(n)],'The equations.')+lst('sol','List Code',[f'sol{i}' for i in range(n)],'The approximate solution.')+lst('wt','List ℕ',map(str,w),'The weights of the functions.')
data+=f'\n/-- The denominator of the system, with the common length of the lists. -/\ndef denom : List ℤ := pathDen ++ List.replicate {len(d)-len(Dl)} 0\n'
if SHORT:
    data=lst('sol','List Code',[f'sol{i}' for i in range(n)],'The approximate solution.').replace('\ndef','\nnoncomputable def')
    data+=lst('wt','List ℕ',map(str,w),'The weights of the functions.')
    data+=f'''
/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode {b} {big(g)} {A+H*S} {H*S} {m} pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows {b} {big(g)} {len(d)} {A+H*S} {H*S} {m} pathNum
'''+wrap('['+', '.join(map(str,es))+']',4)+'\n'
files[FN+'Data']=head(s1+s2+(['QED.Quadrature.ResidualMatch'] if SHORT else [])+['QED.FourLoop.SetTwoB.TwinSpacePathData'],f'The system in `u`: the equations on `{iv}`','The approximate solution, the packed equations and the weights of the functions.')+data+end
arg=f'{A} {H} {m}';mid_=f'({A} + {H} * ({S} : ℕ)) ({H} * ({S} : ℕ)) {m}'
files[FN]=head(['QED.FourLoop.SetTwoB.'+FN+'Data','QED.Quadrature.ResidualFast'],f'The system in `u`: the tests on `{iv}`','The finite tests of the residual, of the coefficients of the system and of the growth constant.')+f'''
/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ {p+40}

theorem side_test : (Nat.ble 1 {m} && Nat.ble 1 {y} &&
    Nat.ble 1 {big(dl)} &&
    Nat.ble 1 {S} &&
    Nat.ble 1 {big(g)} &&
    Nat.ble 1 scale && decide ((0 : ℤ) < {H}) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows {b} {a} {wd} 0 {nl} den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast {b} {big(g)}
    {A+H*S} {H*S} {m} {wM} (2 ^ {BM})
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll {b} {big(g)}
    {mid_}
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate {WF} {uF} {arg}
    {big(dl)}
    {x} {y} wt (pathDen ++ List.replicate 0 0) pathNum {S} = true := by decide +kernel

theorem rate_test : rateAll {arg}
    {big(dl)}
    {x} {y} wt (pathDen ++ List.replicate 0 0) pathNum {S} = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll ({nl} * ({big(g)} * scale))
    ({dn} *
      (2 ^ {p} * (({H} : ℤ).toNat * {S} *
      {big(dl)})))
    eqs wt = true := by decide +kernel
'''+end
rd=f'\n/-- The denominator of the integrand on the panel. -/\ndef den : Code :=\n  {code(DE,bE)}\n'
for i in range(n):rd+=f'\n/-- The coefficients of the function {i} in the integrand. -/\ndef read{i} : List Code :=\n  ['+',\n    '.join(code(CE[i,j],bE) if (i,j) in CE else 'nil' for j in (0,1))+']\n'
rd+=lst('read','List (List Code)',[f'read{i}' for i in range(n)],'The coefficients of the integrand.')+f'\n/-- The approximate primitive. -/\ndef prim : Code :=\n  {code(Jc,a0)}\n'+lst('size','List ℕ',map(str,B),f'The bounds of the functions in units of `2 ^ (-{h})`.')
rd+=f'\n/-- The denominator of the integrand, with the common length of the lists. -/\ndef denom : List ℤ := readDen ++ List.replicate {len(dE)-len(El)} 0\n'
if SHORT:
    Wj=wid([Jc]);rd=f'''
/-- The denominator of the integrand on the panel. -/
noncomputable def den : Code :=
  fastCode {bE} {big(gE)} {A+H*S} {H*S} {m} readDen

/-- The coefficients of the integrand. -/
noncomputable def read : List (List Code) :=
  (fastRows {bE} {big(gE)} {len(dE)} {A+H*S} {H*S} {m} readNum
    (List.replicate {n} 0)).map Row.terms
'''+lst('width','List ℕ',map(str,Wj),'The widths of the stored coefficients of the primitive.')+f'''
/-- The approximate primitive. -/
noncomputable def prim : Code :=
  {short(Jc,Wj)}
'''.replace('\x02','%d'%a0).replace('unpack','Stored.unpack')+lst('size','List ℕ',map(str,B),f'The bounds of the functions in units of `2 ^ (-{h})`.')
rdnm=split([q for q in rd.replace('\n\n/--','\n\x01\n/--').split('\x01')],'Read',['QED.Quadrature.ResidualMatch','QED.Quadrature.ResidualUnpack','QED.FourLoop.SetTwoB.TwinSpacePathData'],f'The system in `u`: the integrand on `{iv}`','The packed coefficients of the integrand and the approximate primitive.')
for i,f in enumerate(rdnm):
    f=f.split('.')[-1];files[f]=files[f].replace(f'namespace {NS}\n',f'namespace {NS}.Read\n').replace(f'end {NS}\n',f'end {NS}.Read\n')
    if i:files[f]=files[f].replace('public import',f'public import {rdnm[i-1]}\npublic import',1)
files[FN+'Int']=(head(['QED.FourLoop.SetTwoB.'+FN]+rdnm+['QED.FourLoop.SetTwoB.TwinSpaceValue','QED.Quadrature.ResidualFormFast'],f'The system in `u`: the integral over `{iv}`','The finite tests of the primitive of the integrand.')+'\nopen Value\n\nnamespace Read\n'+f'''
theorem side_test : (Nat.ble 1 {m} && Nat.ble 1 {yE} &&
    Nat.ble 1 {big(dlE)} &&
    Nat.ble 1 {S} &&
    Nat.ble 1 {big(gE)} &&
    decide ((0 : ℤ) < {H}) &&
    Nat.beq (Nat.add {2*p-o} {o}) (Nat.add {p} {p})) = true := by decide +kernel

theorem integral_test : bilinear {bE} {a} {a} {a0} {wJ} 0 {nJ} {eJ} {o}
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast {bE} {big(gE)}
    {A+H*S} {H*S} {m} {wR} (2 ^ {BR}) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll {bE} {big(gE)}
    {mid_} den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm {WE} {uE} {n} 2 {arg}
    {big(dlE)}
    {xE}
    {yE} {S} size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll {n} 2 {arg}
    {big(dlE)}
    {xE}
    {yE} {S} size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll {a} {p} {h} {n} sol size = true := by decide +kernel

theorem bound_two_test : sizeAll {a} {p} {h} 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {{Xu Xv e E ε : ℚ}} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ {cx} * (e + ({dn} : ℕ) / scale *
      (2 * ({H} : ℤ) * ({S} : ℕ) / ({m} : ℕ))) ≤ E) (hE' : E * 2 ^ {h} ≤ 1)
    (hε : (E * (({xE} : ℕ) /
      ({yE} : ℕ) / 2 ^ {h}) + ({nJ} : ℕ) * 2 ^ {eJ} / 2 ^ ({p} + {p}) /
        (({H} : ℤ) * ({S} : ℕ) / ({m} : ℕ) * (({m} : ℕ) *
          ({big(dlE)} : ℕ) /
          ({big(gE)} : ℕ)))) *
      (({H} : ℤ) * ({S} : ℕ) / ({m} : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place {A} {H} {S} {m} Xu) (place {A} {H} {S} {m} Xv)
      (fun i => valueAt {a} {p} (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt {a} {p} (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt {a0} {2*p-o} Read.prim Xv - valueAt {a0} {2*p-o} Read.prim Xu) ε :=
  panel_passage (c := {cx}) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε
''')+end
tot=0
for f,t in files.items():
    L=t.split('\n');t='\n'.join(L);open(f'{OUT}/{f}.lean','w').write(t);tot+=len(t.encode())
    if len(L)>1500 or max(map(len,L))>100:print('  !!',f,'lines',len(L),'longest',max(map(len,L)))
print('  files',{f:t.count('\n') for f,t in files.items()},'bytes',tot)
