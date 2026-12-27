"""Writes Num/Panel<k>*.lean; arguments: k, bits, -, pieces, output directory."""
import store
import sys,textwrap;from pbase import *
k=int(sys.argv[1]);p=int(sys.argv[2]);a_,b_=PANELS[k];rat=(b_-a_)/2/min((a_+b_)/2,1-(a_+b_)/2)
deg=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='-' else int(p/-math.log2(rat))+2
S=int(sys.argv[4]) if len(sys.argv)>4 else 8;OUT=sys.argv[5] if len(sys.argv)>5 else 'out'
import os;os.makedirs(OUT,exist_ok=True)
ch=store.load(open('chain.json','r'));PB=ch['PB'];w=store.load(open('weights.json','r'))[k];assert PB>p+60
rn=lambda v:(v+(1<<(PB-p-1)))>>(PB-p)
trim=lambda l:l[:max([i+1 for i,c in enumerate(l) if c],default=0)]
P=[trim([rn(c) for c in q[:deg+1]]) for q in ch['P'][k]]
A,H,m=geo(a_,b_,S);d=pad(Dl,Nl)
g,D,N=codes(A+H*S,H*S,m,Nl,d)
T=[{} for _ in range(n)]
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
val=lambda q,s:sum(c if s>0 or i%2==0 else -c for i,c in enumerate(q))
le=float(b_-a_);G=math.exp(x/y*le)
lg=lambda f:math.log2(f) if f>0 else -math.inf
print(f'panel {k} [{a_},{b_}] m {m} A {A} H {H} S {S} degree {deg} p {p} a {a} b {b} wd {wd} b {b}')
cx=-(-x*2*H*S//(y*m));print(f'  c {cx}')
print(f'  rate {x}/{y} exponent {x/y*le:.2f}; residual per weight dn/dd = 2^{lg(Fr(dn,dd)):.1f}')
def fast(ls,g_,b__,n_):
    B_=bl(max(norm1(l) for l in ls));return B_,bl(g_*2**b__+(H*S+m)*2**B_*(A+H*S+H*S+m)**n_+1)
BM,wM=fast([d]+list(Nl.values()),g,b,len(d))
SHORT=os.environ.get('FORM','short')=='short'
NS=f'QED.FourLoop.QuenchedLoop.Num.Panel{k}';FN=f'Panel{k}'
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
    for q,c in enumerate(r):f=f'{FN}{tag}{q+1}';files[f]=head(imp,title,text)+''.join(c)+end;nm.append('QED.FourLoop.SetOneD.Num.'+f)
    return nm
iv=f'[{a_}, {b_}]'
s1=split([f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  {code(P[i],a)}\n' for i in range(n)],'Sol',['QED.Quadrature.ResidualCheck'],f'The system in `y`: approximate solution on `{iv}`',f'The thirty functions, as polynomials of degree at most {deg} in `X`, where `y = ({A+H*S} + {H*S} X) / {m}`, in units of `2 ^ (-{p})`.')
wid=lambda ls:[max(abs(l[t]).bit_length()+1 if t<len(l) else 1 for l in ls) for t in range(max(map(len,ls)))]
def short(l,W):
    x=0;sh=0
    for c,u in zip(l,W):
        assert -(1<<(u-1))<=c<(1<<(u-1));x|=(c+(1<<(u-1)))<<sh;sh+=u
    return f'unpack \x02 width {len(l)} '+big(x)
if SHORT:
    for f in list(files):del files[f]
    W_=wid(P);PK=['QED.Quadrature.ResidualUnpack']
    s1=split([lst('width','List ℕ',map(str,W_),'The widths of the stored coefficients.')]+[f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  {short(P[i],W_)}\n'.replace('\x02',str(a)) for i in range(n)],'Sol',PK,f'The system in `y`: approximate solution on `{iv}`',f'The thirty functions, as polynomials of degree at most {deg} in `X`, where `y = ({A+H*S} + {H*S} X) / {m}`, in units of `2 ^ (-{p})`.')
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
s2=[] if SHORT else split(ents,'Co',['QED.Quadrature.ResidualCheck'],f'The system in `y`: the coefficients on `{iv}`',f'The numerators of the system on the panel as polynomials in `X`, where `y = ({A+H*S} + {H*S} X) / {m}`.')
data=f'\n/-- The denominator of the system on the panel. -/\ndef den : Code :=\n  {code(D,b)}\n'
for i in range(n):data+=f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n'+wrap(f'⟨{es[i]}, nil, ['+', '.join(f'co{i}_{j}' if j in T[i] else 'nil' for j in range(n))+']⟩')+'\n'
data+=lst('eqs','List Row',[f'eqn{i}' for i in range(n)],'The equations.')+lst('sol','List Code',[f'sol{i}' for i in range(n)],'The approximate solution.')+lst('wt','List ℕ',map(str,w),'The weights of the functions.')
data+=f'\n/-- The denominator of the system, with the common length of the lists. -/\ndef denom : List ℤ := systemDen ++ List.replicate {len(d)-len(Dl)} 0\n'
if SHORT:
    data=lst('sol','List Code',[f'sol{i}' for i in range(n)],'The approximate solution.').replace('\ndef','\nnoncomputable def')
    data+=lst('wt','List ℕ',map(str,w),'The weights of the functions.')
    data+=f'''
/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode {b} {big(g)} {A+H*S} {H*S} {m} systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows {b} {big(g)} {len(d)} {A+H*S} {H*S} {m} systemNum
'''+wrap('['+', '.join(map(str,es))+']',4)+'\n'
files[FN+'Data']=head(s1+s2+(['QED.Quadrature.ResidualMatch'] if SHORT else [])+['QED.FourLoop.SetOneD.Num.SystemData'],f'The system in `y`: the equations on `{iv}`','The approximate solution, the packed equations and the weights of the functions.')+data+end
arg=f'{A} {H} {m}';mid_=f'({A} + {H} * ({S} : ℕ)) ({H} * ({S} : ℕ)) {m}'
files[FN]=head(['QED.FourLoop.SetOneD.Num.'+FN+'Data','QED.Quadrature.ResidualFast'],f'The system in `y`: the tests on `{iv}`','The finite tests of the residual, of the coefficients of the system and of the growth constant.')+f'''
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
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll {b} {big(g)}
    {mid_}
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate {WF} {uF} {arg}
    {big(dl)}
    {x} {y} wt (systemDen ++ List.replicate 0 0) systemNum {S} = true := by decide +kernel

theorem rate_test : rateAll {arg}
    {big(dl)}
    {x} {y} wt (systemDen ++ List.replicate 0 0) systemNum {S} = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll ({nl} * ({big(g)} * scale))
    ({dn} *
      (2 ^ {p} * (({H} : ℤ).toNat * {S} *
      {big(dl)})))
    eqs wt = true := by decide +kernel
'''+end
tot=0
for f,t in files.items():
    L=t.split('\n');t='\n'.join(L);open(f'{OUT}/{f}.lean','w').write(t);tot+=len(t.encode())
    if len(L)>1500 or max(map(len,L))>100:print('  !!',f,'lines',len(L),'longest',max(map(len,L)))
print('  files',{f:t.count('\n') for f,t in files.items()},'bytes',tot)
