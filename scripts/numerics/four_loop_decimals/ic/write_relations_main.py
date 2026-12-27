"""Writes NumRelCoef.lean and NumRelMain.lean.  Usage: write_relations_main.py common|main NAME OUTFILE."""
import os,sys; os.environ.setdefault('TAG','b')
import json,re,textwrap,sympy as sp
Ks,Ls,lam=sp.symbols('K L lam'); srel=json.load(open('s_relations.json')); lrel=json.load(open('l_relations.json')); loc={'K':Ks,'L':Ls}
V=['E','F','N','Q','A']; B=['1','JK','JL']+V; COMP=[(v,k) for v in V for k in (0,1)]+[(c,k) for c in ('1','JK') for k in (0,1,2)]
S=lambda s:sp.sympify(s,locals=loc)
k={(x,y):S(srel[x][str(('f',y))]) for x in V+['T'] for y in B if str(('f',y)) in srel[x]}
sw={'JK':'JL','JL':'JK'}; nm=lambda y:'One' if y=='1' else y
def lean(e):
    s=str(sp.factor(e)).replace('**','^'); s=re.sub(r'\(8\*K \+ 8\*L \+ \(K - L\)\^2 \+ 16\)|\(K\^2 - 2\*K\*L \+ 8\*K \+ L\^2 \+ 8\*L \+ 16\)','lam K L',s)
    return re.sub(r'(?<=[\w)])([*/])(?=[\w(-])',r' \1 ',s)
def wrap(s,ind=4):
    s=re.sub(r'(?<=[\w)]) (?=[KL] [KL]\b)|(?<=[KL]) (?=[KL]\b)','~',s); return '\n'.join(textwrap.wrap(s,98-ind,initial_indent=' '*ind,subsequent_indent=' '*ind,break_long_words=False,break_on_hyphens=False)).replace('~',' ')
def parse(m):
    if m=='E0': return [(1,'E',0,0,0),(sp.Rational(-1,2),'1',1,0,0)]
    if m=='S': return [(1,'A',0,0,-1),(1,'A',1,0,-1)]
    if m=='X': return [(1,'Q',1,2,0),(sp.Rational(-1,2),'JK',1,0,0)]
    g=re.fullmatch(r'(JK|[EFNQA1])(J\d?)?\[(.*)\]',m); q=0 if not g[2] else (1 if g[2]=='J' else int(g[2][1:])); a=b=0
    for v,e in re.findall(r'([LM])(-?\d+)?',g[3]):
        if v=='L': a=int(e or 1)
        else: b=int(e or 1)
    return [(1,g[1],q,a,b)]
def atom(c,q):   # function times power of J
    t=[] if c=='1' else [c]
    if q: t.append('J' if q==1 else f'J ^ {q}')
    return ' * '.join(t) or '1'
def lm(a,b): return Ls**a*(Ls+4)**b
def integrand(m):
    if m=='S': return 'A * (1 + J) / (L + 4)'
    o=[]
    for co,c,q,a,b in parse(m):
        t=atom(c,q); 
        if a>0: t+=' * L' if a==1 else f' * L ^ {a}'
        if a<0: t+=' / L' if a==-1 else f' / L ^ {-a}'
        if b<0: t+=' / (L + 4)' if b==-1 else f' / (L + 4) ^ {-b}'
        o.append(t if co==1 else '- 1 / 2 * '+t)
    return o[0] if len(o)==1 else '('+' '.join(o)+')'
HEAD='''/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneC.%s
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: %s

%s
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num
'''
TAIL='\nend QED.FourLoop.DressedLoop.Num\n\nend\n'
def dsum(x,arg): 
    o=[]
    for y in B:
        y0=y if arg=='K L' else sw.get(y,y)
        if (x,y0) in k: o.append(f'k{x}{nm(y0)} {arg}'+('' if y=='1' else ' * '+(y0 if arg=='K L' else {'JL':'J'}.get(y,y))))
    return ' + '.join(o)
def common(out):
    t=HEAD%('NumRelBase','coefficients of the derivatives','The coefficients of the derivatives of the inner functions as functions of `K` and `L`, one name for\neach coefficient.')+'''
/-- `J' = j0 + j1 * J`. -/
noncomputable def j0 (X : ℝ) : ℝ := 2 / (X * (X + 4))

/-- `J' = j0 + j1 * J`. -/
noncomputable def j1 (X : ℝ) : ℝ := -(X + 2) / (X * (X + 4))
'''
    for (x,y),e in k.items():
        d='the second-order kernel' if x=='T' else f'the derivative of `{x}` in `K`'
        t+=f'\n/-- Coefficient of `{dict(JK="J(K)",JL="J(L)").get(y,y)}` in {d}. -/\nnoncomputable def {"t" if x=="T" else "k"+x}{nm(y)} ({"K" if e.has(Ks) else "_K"} {"L" if e.has(Ls) else "_L"} : ℝ) : ℝ :=\n{wrap(lean(e))}\n'
    ar={'E':'E N F','N':'E N F','F':'E N','Q':'E N F Q','A':'E N Q JK'}
    for x in V: t+=f'\ntheorem der{x}_eq (K L {ar[x]} : ℝ) :\n    der{x} K L {ar[x]} =\n{wrap(dsum(x,"K L")+" := by",6)}\n  unfold der{x} {" ".join("k"+x+nm(y) for y in B if (x,y) in k)}\n  ring\n'
    open(out,'w').write(t+TAIL); print('common',t.count('\n'),'lines')
if sys.argv[1]=='common': common(sys.argv[3]); sys.exit()
rel,name,out=sys.argv[1:4]; ismain=rel=='main'
rhs,cert=lrel[rel]
if 'A[M-1]' in rhs: assert rhs['A[M-1]']==rhs['AJ[M-1]']; rhs={('S' if m=='A[M-1]' else m):c for m,c in rhs.items() if m!='AJ[M-1]'}
ms=list(rhs)
# certificate by component
beta={}
for m,c in cert.items():
    (co,c0,q,a,b),=parse(m); beta[c0,q]=beta.get((c0,q),0)+S(c)*lm(a,b)
beta={c:beta[c] for c in COMP if c in beta}
bn=lambda c:f'b{nm(c[0])}{c[1]}'
# contributions to every component, as Lean terms
L_={c:[] for c in COMP}; R_={c:[] for c in COMP}
def add(D,c,t): D[c].append(t)
def lin(D,x,q,pre,arg):  # pre * d(x) * J^q ; arg 'K L' (K derivative) or 'L K'
    for y in B:
        y0=y if arg=='K L' else sw.get(y,y)
        if (x,y0) in k: add(D,('1',q+1) if y=='JL' else (y,q),f'{pre}k{x}{nm(y0)} {arg}')
def ig(m): t=integrand(m); return t if t.startswith('(') or ' ' not in t else f'({t})'
def pw(a,b):
    s=''
    if a>0: s+=' * L' if a==1 else f' * L ^ {a}'
    if a<0: s+=' / L' if a==-1 else f' / L ^ {-a}'
    if b<0: s+=' / (L + 4)' if b==-1 else f' / (L + 4) ^ {-b}'
    return s
if not ismain:
    for co,c,q,a,b in parse(rel):
        pre='' if co==1 else '-(1 / 2) * '; post=pw(a,b); n0={z:len(L_[z]) for z in L_}
        if c in V: lin(L_,c,q,pre,'K L')
        elif c=='JK': add(L_,('1',q),pre+'j0 K'); add(L_,('JK',q),pre+'j1 K')
        for z in L_: L_[z]=L_[z][:n0[z]]+[t+post for t in L_[z][n0[z]:]]
else:
    for q,a in ((0,'a0 L'),(1,'a1 L')):
        for y in B: add(L_,('1',q+1) if y=='JL' else (y,q),f'{a} * g{nm(y)} K L')
for i,m in enumerate(ms):
    for co,c,q,a,b in parse(m): add(R_,(c,q),('' if co==1 else '-(1 / 2) * ')+f'c{i+1} K'+pw(a,b))
for (c,q) in beta:
    b=bn((c,q)); add(R_,(c,q),f"{b}' K L")
    if c in V: lin(R_,c,q,f'{b} K L * ','L K')
    if q: add(R_,(c,q-1),f'{b} K L * {q} * j0 L' if q>1 else f'{b} K L * j0 L'); add(R_,(c,q),f'{b} K L * {q} * j1 L' if q>1 else f'{b} K L * j1 L')
NN=name[0].upper()+name[1:]; ns='Rel'+NN
t=HEAD%('NumRelCoef',f'the relation for `{"dressedPol" if ismain else "int"+NN}`','''The relation is an identity that is linear in the inner functions and polynomial in `loopJ L`. It is
checked coefficient by coefficient; each coefficient is an identity between rational functions.''')+f'''
namespace {ns}
'''
if ismain:
    t+='''
/-- `piHatTwo L = a0 L + a1 L * loopJ L`. -/
noncomputable def a0 (L : ℝ) : ℝ := -5 / 9 + 4 / (3 * L)

/-- `piHatTwo L = a0 L + a1 L * loopJ L`. -/
noncomputable def a1 (L : ℝ) : ℝ := (L - 2) * (L + 4) / (6 * L)
'''
    ex={'1':'- 80 + 48 * (3 / (L + 4))','JK':'+ 48 - 48 * (3 / (L + 4))','JL':'+ 48'}
    ex2={'1':' + 12 * (L ^ 2 + 4 * L + 12) / (L * (L + 4) ^ 2) - 8 * (3 / (L + 4))','JL':' - 72 * (L + 2) / (L * (L + 4) ^ 2)'}
    for y in B:
        t+=f'\n/-- Coefficient of `{dict(JK="J(K)",JL="J(L)").get(y,y)}` in the bracket `(T - 16) / K - T1`, with `3 / (L + 4)` in place of `C(L)`. -/\nnoncomputable def g{nm(y)} (K L : ℝ) : ℝ :=\n{wrap("(t"+nm(y)+" K L"+(" "+ex[y] if y in ex else "")+") / K"+ex2.get(y,""))}\n'
        t=t.replace(', with `3 / (L + 4)` in',',\nwith `3 / (L + 4)` in')
for i,m in enumerate(ms): t+=f'\n/-- Coefficient of the integral of `{integrand(m)}`. -/\nnoncomputable def c{i+1} (K : ℝ) : ℝ :=\n{wrap(lean(S(rhs[m])))}\n'
def poly(e):  # sum over powers of L and L+4 as given
    return e
mon={}
for m,c in cert.items():
    (co,c0,q,a,b),=parse(m); mon.setdefault((c0,q),[]).append((a,b,S(c)))
for c,l in mon.items(): l.sort(key=lambda z:(z[1]!=0,z[0]))
mono=lambda a,b:'1' if a==b==0 else f'(1 / (L + 4))' if b else 'L' if a==1 else '(1 / L)' if a==-1 else f'L ^ {a}'
dmono=lambda a,b:'0' if a==b==0 else '(-1 / (L + 4) ^ 2)' if b else '1' if a==1 else '(-1 / L ^ 2)' if a==-1 else f'({a} * L ^ {a-1})'
hmono=lambda a,b:'pow0 L' if a==b==0 else 'inv1 hL' if b else 'inv0 hL' if a==-1 else f'pow{a} L'
for c in beta:
    assert all((b==0 and a>=-1) or (a==0 and b==-1) for a,b,e in mon[c]); h=''
    for a,b,e in mon[c]: z=f'(({hmono(a,b)}).const_mul ({lean(e)}))'; h=z if not h else f'({h}.fun_add {z})'
    fun=lambda f:' + '.join(f'{lean(e)} * {f(a,b)}' for a,b,e in mon[c])
    t+=f"\n/-- Coefficient of `{atom(*c)}` in the primitive. -/\nnoncomputable def {bn(c)} (K {'L' if any(a or b for a,b,e in mon[c]) else '_L'} : ℝ) : ℝ :=\n{wrap(fun(mono))}\n\n/-- The derivative of `{bn(c)}` in `L`. -/\nnoncomputable def {bn(c)}' (K {'L' if any(a not in (0,1) or b for a,b,e in mon[c]) else '_L'} : ℝ) : ℝ :=\n{wrap(fun(dmono))}\n\ntheorem hasDerivAt_{bn(c)} (K : ℝ) {{L : ℝ}} (hL : 0 < L) : HasDerivAt ({bn(c)} K) ({bn(c)}' K L) L :=\n{wrap(h)}\n".replace(' (hL : 0 < L)',' (hL : 0 < L)' if any(b or a==-1 for a,b,e in mon[c]) else ' (_hL : 0 < L)')
T_=lambda *a:True
HS=[("h1 : K ≠ 0","hK.ne'",T_),("h2 : L ≠ 0","hL.ne'",T_),("h3 : K + 4 ≠ 0","by positivity",T_),("h4 : L + 4 ≠ 0","by positivity",T_),("h5 : K + L + 4 ≠ 0","by positivity",T_),("h6 : L + K + 4 ≠ 0","by positivity",T_),
    ("h7 : lam K L ≠ 0","(lam_pos hK hL).ne'",lambda t,h:h),("h8 : lam L K = lam K L","lam_comm K L",lambda t,h:any(z.endswith('L K') for z in h)),("h9 : L - K ≠ 0","fun h => hKL (by linarith)",lambda t,h:h)]
used=[c for c in COMP if L_[c] or R_[c]]; allk=set()
for c in used:
    l,r=' + '.join(L_[c]) or '0',' + '.join(R_[c]) or '0'; ds=sorted(set(re.findall(r"\b(?:[ktgabc][A-Za-z0-9]*'?|j[01])(?= [KL])",l+' '+r)))
    if ismain: ds+=sorted({'t'+z[1:] for z in ds if re.match(r'g(One|JK|JL|[EFNQA])$',z)})
    hl={z for z in re.findall(r'\b(k[A-Za-z]+ (?:K L|L K))',l+' '+r) if any(z.startswith(('t' if x=='T' else 'k'+x)+nm(y)+' ') and 'lam' in lean(e) for (x,y),e in k.items())}; h8=', h8' if any(z.endswith('L K') for z in hl) else ''
    hs=''.join(f'  have {a} := {b}\n' for a,b,c in HS if c(l+' '+r,hl)); ul='  unfold lam\n' if hl else ''
    t+=f'''
/-- The coefficient of `{atom(*c)}` in the relation. -/
theorem coeff_{nm(c[0])}{c[1]} {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) ({'hKL' if hl else '_hKL'} : K - L ≠ 0) :
{wrap(l+' =')}
{wrap(r+' := by',6)}
{hs}{wrap('simp only ['+', '.join(ds)+h8+']',2)}
  field_simp
{ul}  ring
'''
# assembly
LV=[x for x in V if any(c[0]==x for c in beta)]
hyp=''.join(f'\n    (h{x} : d{x} =\n{wrap(dsum(x,"L K")+")",6)}' for x in LV); extra=''
if ismain: lhs='(a0 L + a1 L * J) * ('+' + '.join(f'g{nm(y)} K L'+('' if y=='1' else ' * '+{'JL':'J'}.get(y,y)) for y in B)+')'
else:
    o=[]
    for co,c,q,a,b in parse(rel):
        o.append(('' if co==1 else '-(1 / 2) * ')+f'({dsum(c,"K L") if c in V else "j0 K + j1 K * JK"})'+(f' * J' if q==1 else '')+pw(a,b))
    lhs=' + '.join(o)
prim=[]
for (c,q) in beta:
    b=bn((c,q)); prim.append(f"{b}' K L"+('' if (c,q)==('1',0) else ' * '+('('+atom(c,q)+')' if ' ' in atom(c,q) else atom(c,q))))
    if c in V: prim.append(f'{b} K L * d{c}'+(' * J' if q==1 else f' * J ^ {q}' if q else ''))
    if q: prim.append(f'{b} K L * '+(c+' * ' if c!='1' else '')+(f'({q} * J ^ {q-1}) * ' if q>1 else '').replace('J ^ 1','J')+'dJ')
lc=' + '.join((f'({atom(*c)}) * ' if c!=('1',0) else '')+f'coeff_{nm(c[0])}{c[1]} hK hL hKL' for c in used)
t+=f'''
/-- The relation: the {"bracket" if ismain else "derivative in `K` of the integrand"} is a combination of the
integrands plus the derivative in `L` of the primitive. Here
`dE, ..., dJ` are the derivatives in `L`. -/
theorem relation {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0)
    {{E F N Q A J JK {' '.join('d'+x for x in LV)} dJ : ℝ}} (hJ : dJ = j0 L + j1 L * J){hyp} :
{wrap(lhs+' =')}
{wrap(' + '.join(f"c{i+1} K * {ig(m)}" for i,m in enumerate(ms)),6)} +
{wrap('('+' + '.join(prim)+') :=',6)} by
  subst hJ {' '.join('h'+x for x in LV)}
  linear_combination
{wrap(lc)}
'''

IN={'1[M-2]':'intOne','1J[M-1]':'intJ','1J2[]':'intJJ','JK[M-2]':'intK','JKJ[M-1]':'intKJ','E0':'intZero','E[M-1]':'intE','N[M-2]':'intN2','N[M-1]':'intN1','N[L-1]':'intNL','EJ[]':'intU0','EJ[M-1]':'intU1','NJ[]':'intV0','NJ[M-1]':'intV1','FJ[M-1]':'intF','QJ[L]':'intQL','X':'intX','QJ[]':'intQ0','AJ[]':'intB0','S':'intS'}
VAL={**{v:f'fun{v} K L' for v in V},'JK':'loopJ K','J':'loopJ L'}; DV={'E':'derE L K (funE K L) (funN K L) (funF K L)','N':'derN L K (funE K L) (funN K L) (funF K L)','F':'derF L K (funE K L) (funN K L)','Q':'derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)','A':'derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)'}
ct,dt,hh=[],[],''
for (c,q) in beta:
    f={'1':'1','JK':'loopJ K'}.get(c,f'fun{c} K L'); d=DV.get(c,'0'); b=bn((c,q)); h={'1':'pow0 L','JK':'hasDerivAt_const L (loopJ K)'}.get(c,'h.L'+c); hb=f'(hasDerivAt_{b} K hL)'
    if q==0: ct.append(f'{f} * {b} K L'); z=f'(mono0 ({h}) {hb})'
    else: ct.append(f'{f} * loopJ L'+(' ^ 2' if q==2 else '')+f' * {b} K L'); z=f'(mono{q} ({h}) h.LJ {hb})'
    hh=z if not hh else f'({hh}.fun_add {z})'
al=' '.join(x for x in [])
Dargs=' '.join(f'(d{x} := {DV[x]})' for x in LV)
relapp='relation hK hL hKL (E := funE K L) (F := funF K L) (N := funN K L) (Q := funQ K L)\n    (A := funA K L) (J := loopJ L) (JK := loopJ K) (dJ := derJ L (loopJ L))\n    (by simp only [derJ, j0, j1]; ring)\n    '+'\n    '.join(f'(der{x}_eq L K _ _{" _" * (DV[x].count("(")-2)})' for x in LV)
t+=f"""
/-- The combination of the integrands. -/
noncomputable def comb (K L : ℝ) : ℝ :=
{wrap(' + '.join(f'c{i+1} K * {IN[m]} K L' for i,m in enumerate(ms)))}

/-- The primitive in `L`. -/
noncomputable def cert (K L : ℝ) : ℝ :=
{wrap(' + '.join(ct))}
"""
ints=', '.join(IN[m] for m in ms)
if ismain:
    t+=f"""
/-- The value of the `s`-integral of the kernel in terms of the inner functions. -/
noncomputable def kernelT (K L : ℝ) : ℝ :=
{wrap(' + '.join(f't{nm(y)} K L'+('' if y=='1' else ' * '+{'JK':'loopJ K','JL':'loopJ L'}.get(y,f'fun{y} K L')) for y in B))}

/-- The outer integrand of the density, with `3 / (L + 4)` in place of `C(L)`. -/
noncomputable def bracket (K L : ℝ) : ℝ :=
  (-5 / 9 + 4 / (3 * L) + (L - 2) * (L + 4) * loopJ L / (6 * L)) *
    ((kernelT K L - 80 + 48 * loopJ K + 48 * loopJ L - 48 * (3 / (L + 4)) * (loopJ K - 1)) / K -
      ((-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * loopJ L) / (L * (L + 4) ^ 2) +
        8 * (3 / (L + 4))))
"""
    st='bracket K L = comb K L + D'; fin=''+wrap('simp only [bracket, kernelT, comb, '+ints+']',2).lstrip()+'\n    simp only [a0, a1, gOne, gJK, gJL, gE, gF, gN, gQ, gA] at r\n    linear_combination r'
else:
    x=parse(rel)[0][1]; di={'E':'E N F','N':'E N F','F':'E N','Q':'E N F Q','A':'E N Q'}[x]; dq='der'+x+' K L '+' '.join(f'(fun{z} K L)' for z in di.split())+(' (loopJ K)' if x=='A' else '')
    st=f'{dq} * loopJ L = comb K L + D'; fin=wrap('simp only [comb, '+ints+']',2).lstrip()+f'\n    rw [der{x}_eq]\n    linear_combination r'
t+=f"""
/-- **The relation.** The primitive is differentiable in `L`, and
{"the integrand" if ismain else "the derivative in `K` of the integrand"} is the
combination plus this derivative. -/
theorem rel {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) (hKL : K - L ≠ 0) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (cert K) L ∧
      {'bracket K L = comb K L + deriv (cert K) L' if ismain else f'HasDerivAt (fun x => int{NN} x L) (comb K L + deriv (cert K) L) K'} := by
  have hd :=
{wrap(hh,4)}
  have hc : HasDerivAt (cert K) _ L := hd
  have r := {relapp}
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
"""+("  "+fin.replace('\n    ','\n  ')+'\n' if ismain else f"""  refine (h.K{x}.mul_const (loopJ L)).congr_deriv ?_
  {fin.replace(chr(10)+'    ',chr(10)+'  ')}
""")+f"""
end {ns}
"""
t+=TAIL; open(out,'w').write(t)
print(rel,'components',len(used),'lines',t.count('\n'),'long',[i+1 for i,l in enumerate(t.split('\n')) if len(l)>100])
