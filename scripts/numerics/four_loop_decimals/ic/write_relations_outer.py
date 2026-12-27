"""Writes NumRelBase.lean and NumRel{One,Two,Three,Four}.lean.  Usage: write_relations_outer.py OUTDIR."""
import json,re,sys,sympy as sp
out=sys.argv[1]; what=['base','small']
Ks,Ls,la=sp.symbols('K L lam'); loc={'K':Ks,'L':Ls}
srel=json.load(open('s_relations.json')); lrel=json.load(open('l_relations.json'))
V=['E','N','F','Q','A']; LAM=sp.expand((Ks-Ls)**2+8*Ks+8*Ls+16)
def lean(e):
    s=str(sp.factor(e)); s=s.replace(str(LAM),'lam K L')
    assert '(K**2 - 2*K*L' not in s,s
    return s.replace('**',' ^ ').replace('(lam K L)','lam K L').replace('*lam K L','*lam K L')
def wrap(s,ind='    ',w=99):
    """break long lines before the outermost sums, products as a last resort"""
    o=[]
    for ln in s.split('\n'):
        while len(ln)>w:
            pad=len(ln)-len(ln.lstrip()); d=0; best=None
            for i,c in enumerate(ln[:w]):
                d+=c in '([⟨'; d-=c in ')]⟩'
                if c!=' ' or i<=pad+8: continue
                if ln[i-1] in '+-' and ln[i-2]==' ': r=0
                elif ln[i-2:i] in (':=',':=') or ln[i-1] in ',=∧': r=0
                elif ln[i+1] in '+-*^/' or ln[i-1] in '*/^': continue
                else: r=3 if ln[i+1]!='(' else 2
                key=(d+r,-i)
                if best is None or key<best[0]: best=(key,i)
            i=best[1]; o.append(ln[:i].rstrip()); ln=ind+ln[i:].lstrip()
        o.append(ln)
    return '\n'.join(o)
HEAD='''/-
Released under Apache 2.0.
-/
module

public import %s
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# %s

%s
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num
'''
FOOT='\nend QED.FourLoop.DressedLoop.Num\n\nend\n'
# ---- coefficients of the derivatives in K; the argument list of each derivative
DER={x:{y:sp.sympify(srel[x][str(('f',y))],locals=loc) for y in ('1','JK','E','N','F','Q') if str(('f',y)) in srel[x] and srel[x][str(('f',y))]!='0'} for x in V}
for x in V: assert set(re.findall(r"'(\w+)'\)",' '.join(k for k in srel[x] if k.startswith("('f'"))))<=set(DER[x]) or all(srel[x][k]=='0' for k in srel[x] if k.startswith("('f'") and k[7:-2].strip("'") not in DER[x]),(x,srel[x].keys())
LV={'E':'e','N':'n','F':'f','Q':'q','A':'a','JK':'jk','1':'1','JL':'j'}
def cname(x,y): return 'c'+x+('J' if y=='JK' else y)
INT={'1[M-2]':'intOne','1J[M-1]':'intJ','1J2[]':'intJJ','JK[M-2]':'intK','JKJ[M-1]':'intKJ','E0':'intZero','E[M-1]':'intE','N[M-2]':'intN2','N[M-1]':'intN1','N[L-1]':'intNL','EJ[]':'intU0','EJ[M-1]':'intU1','NJ[]':'intV0','NJ[M-1]':'intV1','FJ[M-1]':'intF','QJ[L]':'intQL','X':'intX','QJ[]':'intQ0','AJ[]':'intB0','S':'intS'}
DOC={'intOne':'of `∫ 1 / (L + 4) ^ 2`','intJ':'of `∫ J / (L + 4)`','intJJ':'of `∫ J ^ 2`','intK':'of `J(K) ∫ 1 / (L + 4) ^ 2`','intKJ':'of `J(K) ∫ J / (L + 4)`','intZero':'`E - J / 2`'}
def parse(m):
    if m=='E0': return [(1,'E',0,0,0),(sp.Rational(-1,2),'1',1,0,0)]
    if m=='X': return [(1,'Q',1,2,0),(sp.Rational(-1,2),'JK',1,0,0)]
    if m=='S': return parse('A[M-1]')+parse('AJ[M-1]')
    g=re.fullmatch(r'(JK|[EFNQA1])(J\d?)?\[(.*)\]',m); k=0 if not g[2] else (1 if g[2]=='J' else int(g[2][1:])); a=b=0
    for v,e in re.findall(r'([LM])(-?\d+)?',g[3]):
        if v=='L': a=int(e or 1)
        else: b=int(e or 1)
    assert not(a and b); return [(1,g[1],k,a,b)]
def g(a,b): return '1' if a==b==0 else 'L' if a==1 else 'L ^ %d'%a if a>1 else '(1 / L)' if a==-1 else '(1 / (L + 4))' if b==-1 else '(1 / (L + 4) ^ 2)' if b==-2 else 1/0
def gd(a,b): return '0' if a==b==0 else '1' if a==1 else '(%d * L ^ %d)'%(a,a-1) if a>1 else '(-1 / L ^ 2)' if a==-1 else '(-1 / (L + 4) ^ 2)' if b==-1 else '(-2 / (L + 4) ^ 3)'
def gl(a,b): return 'pow0' if a==b==0 else 'pow%d'%a if a>0 else 'inv0' if a==-1 else 'inv1' if b==-1 else 'inv2'
def jp(k,j='j'): return '' if k==0 else ' * '+j if k==1 else ' * %s ^ %d'%(j,k)
FN={**{v:'fun%s K L'%v for v in V},'JK':'loopJ K','1':'1'}
def term(v,k,a,b,nice,vals):
    """text of a monomial, nice: without the factors 1"""
    f=(LV[v] if vals else FN[v]); J='j' if vals else 'loopJ L'; p=[f]+([] if k==0 else [J] if k==1 else [J+' ^ %d'%k])+[g(a,b)]
    if nice:
        p=[x for x in p if x!='1'] or ['1']
    return ' * '.join(p)
def dterm(v,k,a,b):
    f=LV[v]; d={'JK':'0','1':'0'}.get(v,'d'+LV[v]); G,H=g(a,b),gd(a,b)
    if k==0: return f'({d} * {G} + {f} * {H})'
    if k==1: return f'({d} * j * {G} + {f} * dj * {G} + {f} * j * {H})'
    return f'({d} * j ^ 2 * {G} + {f} * (2 * j * dj) * {G} + {f} * j ^ 2 * {H})'
L4=Ls+4; gs=lambda a,b: Ls**a*L4**b
# ---- symbolic expansion: value -> dict (base,k) -> list of (opaque name or None, factor in L)
if 'base' in what:
    s=HEAD%('QED.FourLoop.SetOneC.NumDefs','Group I(c), decimals: derivatives of the inner functions and the integrands','''The derivatives of `funE`, `funN`, `funF`, `funQ`, `funA` with respect to the first variable are
combinations of the same functions, `loopJ` and `1`, with rational coefficients. The functions are
symmetric, so the derivatives with respect to the second variable are given by the same formulas
with exchanged variables. The integrands are those of the outer functions, integrals over `L`.''')
    s+='\nopen Real\n\n/-- The discriminant `(K - L)² + 8 (K + L) + 16`. -/\nnoncomputable def lam (K L : ℝ) : ℝ := (K - L) ^ 2 + 8 * K + 8 * L + 16\n'
    s+='\n/-- The derivative of `loopJ` at `X`, in terms of the value `j`. -/\nnoncomputable def derJ (X j : ℝ) : ℝ := 2 / (X * (X + 4)) - (X + 2) / (X * (X + 4)) * j\n'
    for x in V:
        ar=[y for y in ('E','N','F','Q','JK') if y in DER[x]]
        s+=f'\n/-- The derivative of `fun{x}` with respect to `K`, in terms of the values of the functions. -/\n'
        body=' + '.join((f'({lean(DER[x][y])})' + ('' if y=='1' else ' * '+LV[y])) for y in DER[x])
        s+=wrap(f'noncomputable def der{x} ({"_K" if x=="F" else "K"} L {" ".join(LV[y] for y in ar)} : ℝ) : ℝ :=\n  {body}')+'\n'
    s+='''
/-- The derivatives of the inner functions and of `loopJ` at one point `(K, L)`. -/
structure InnerDerivs (K L : ℝ) : Prop where
'''
    call=lambda x,p,q: f'der{x} {p} {q} '+' '.join(('(loopJ %s)'%p if y=='JK' else '(fun%s K L)'%y) for y in ('E','N','F','Q','JK') if y in DER[x])
    for x in V: s+=f'  K{x} : HasDerivAt (fun x => fun{x} x L) ({call(x,"K","L")}) K\n'
    for x in V: s+=f'  L{x} : HasDerivAt (fun x => fun{x} K x) ({call(x,"L","K")}) L\n'
    s+='  KJ : HasDerivAt loopJ (derJ K (loopJ K)) K\n  LJ : HasDerivAt loopJ (derJ L (loopJ L)) L\n'
    s=wrap(s)
    s+='\n/-! ### The integrands -/\n'
    for m,nm in INT.items():
        t={'E0':'funE K L - loopJ L / 2','X':'(funQ K L * L ^ 2 - loopJ K / 2) * loopJ L','S':'funA K L * (1 + loopJ L) / (L + 4)'}.get(m)
        if t is None:
            _,v,k,a,b=parse(m)[0]; t=term(v,k,a,b,1,0).replace(' * (1 / (L + 4) ^ 2)',' / (L + 4) ^ 2').replace(' * (1 / (L + 4))',' / (L + 4)').replace(' * (1 / L)',' / L').replace('(1 / (L + 4) ^ 2)','1 / (L + 4) ^ 2')
        a1,a2=('K' if re.search(r'\bK\b',t) else '_K'),'L'
        s+=f'\n/-- The integrand `{t}`. -/\nnoncomputable def {nm} ({a1} L : ℝ) : ℝ := {t}\n'
    s+='''
/-! ### Derivatives of products -/

theorem mono0 {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x * g x) (f' * g x + f x * g') x := hf.mul hg

theorem mono1 {f J g : ℝ → ℝ} {f' J' g' x : ℝ} (hf : HasDerivAt f f' x) (hJ : HasDerivAt J J' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x * J x * g x) (f' * J x * g x + f x * J' * g x + f x * J x * g') x :=
  ((hf.mul hJ).mul hg).congr_deriv (by simp only [Pi.mul_apply]; ring)

theorem mono2 {f J g : ℝ → ℝ} {f' J' g' x : ℝ} (hf : HasDerivAt f f' x) (hJ : HasDerivAt J J' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun x => f x * J x ^ 2 * g x)
      (f' * J x ^ 2 * g x + f x * (2 * J x * J') * g x + f x * J x ^ 2 * g') x :=
  ((hf.mul (hJ.pow 2)).mul hg).congr_deriv (by 
    simp only [Pi.mul_apply, Pi.pow_apply]; push_cast; ring)

theorem pow0 (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
theorem pow1 (x : ℝ) : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
'''
    for i in range(2,6): s+=f'theorem pow{i} (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ {i}) ({i} * x ^ {i-1}) x := by\n  simpa using hasDerivAt_pow {i} x\n'
    s+='''theorem inv0 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / x) (-1 / x ^ 2) x := by
  simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
theorem inv1 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / (x + 4)) (-1 / (x + 4) ^ 2) x := by
  have h4 : x + 4 ≠ 0 := by positivity
  refine (HasDerivAt.fun_div (hasDerivAt_const x (1 : ℝ))
    ((hasDerivAt_id' x).add_const 4) h4).congr_deriv ?_
  field_simp; ring
theorem inv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / (x + 4) ^ 2) (-2 / (x + 4) ^ 3) x := by
  have h4 : x + 4 ≠ 0 := by positivity
  refine (HasDerivAt.fun_div (hasDerivAt_const x (1 : ℝ))
    (((hasDerivAt_id' x).add_const 4).fun_pow 2) (pow_ne_zero 2 h4)).congr_deriv ?_
  field_simp; ring

theorem lam_comm (K L : ℝ) : lam L K = lam K L := by unfold lam; ring
theorem lam_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) : 0 < lam K L := by unfold lam; positivity
'''
    open(out+'/NumRelBase.lean','w').write(s+FOOT)
# ---------------- relations
def cleared(e):
    return sp.sympify(e,locals=loc)
ITEXT={}
for m,nm in INT.items():
    t={'E0':'funE K L - loopJ L / 2','X':'(funQ K L * L ^ 2 - loopJ K / 2) * loopJ L','S':'funA K L * (1 + loopJ L) / (L + 4)'}.get(m)
    if t is None:
        _,v,k,a,b=parse(m)[0]; t=term(v,k,a,b,1,0).replace(' * (1 / (L + 4) ^ 2)',' / (L + 4) ^ 2').replace(' * (1 / (L + 4))',' / (L + 4)').replace(' * (1 / L)',' / L').replace('(1 / (L + 4) ^ 2)','1 / (L + 4) ^ 2')
    ITEXT[m]=t
def tovals(t):
    for v in V: t=t.replace(f'fun{v} K L',LV[v])
    return t.replace('loopJ L','j').replace('loopJ K','jk')
def dK(m):
    """(derivative text with d-names, proof)"""
    if m=='E0': return 'de','h.KE.sub_const (loopJ L / 2)'
    if m=='X': return '(dq * L ^ 2 - djk / 2) * j','((h.KQ.mul_const (L ^ 2)).sub (h.KJ.div_const 2)).mul_const (loopJ L)'
    if m=='S': return 'da * (1 + j) / (L + 4)','(h.KA.mul_const (1 + loopJ L)).div_const (L + 4)'
    _,v,k,a,b=parse(m)[0]; t='d'+tovals(ITEXT[m]); p='h.K'+v; 
    if k: p=f'({p}.mul_const (loopJ L))'
    if a==1: p=f'{p}.mul_const L'
    elif a==-1: p=f'{p}.div_const L'
    elif b: p=f'{p}.div_const ((L + 4){" ^ 2" if b==-2 else ""})'
    return t,p
ARG={x:[y for y in ('E','N','F','Q','JK') if y in DER[x]] for x in V}
def dercall(x,d,vals):
    f=(lambda y:LV[y]) if vals else (lambda y:FN[y])
    if d=='K': return f'(der{x} K L '+' '.join((f(y) if vals or y=='JK' and 0 else '('+f(y)+')') for y in ARG[x])+')'
    jl='j' if vals else '(loopJ L)'
    return f'(der{x} L K '+' '.join(jl if y=='JK' else (f(y) if vals else '('+f(y)+')') for y in ARG[x])+')'
def swap(e): return e.subs({Ks:Ls,Ls:Ks},simultaneous=True)
def lean_sw(e):
    """text of the coefficient of the L-derivative exactly as it appears after unfolding"""
    t=lean(e); return re.sub(r'\b[KL]\b',lambda m:'L' if m[0]=='K' else 'K',t)
def relation(m,main=None):
    nm=INT[m][3:] if main is None else 'Main'
    if m=='S':
        cm,ce={},{}
        for q in ('A[M-1]','AJ[M-1]'):
            for D_,S_ in ((cm,lrel[q][0]),(ce,lrel[q][1])):
                for k,c in S_.items(): D_[k]=D_.get(k,0)+cleared(c)
    else: cm,ce=({k:cleared(c) for k,c in d.items()} for d in lrel[m if main is None else 'main'])
    if main is not None or m=='S':
        for D_ in (cm,ce):
            if 'A[M-1]' in D_ and 'AJ[M-1]' in D_ and D_ is cm:
                assert sp.simplify(D_['A[M-1]']-D_['AJ[M-1]'])==0; D_['S']=D_.pop('A[M-1]'); D_.pop('AJ[M-1]')
    cm={k:sp.factor(c) for k,c in cm.items() if sp.simplify(c)!=0}; ce={k:sp.factor(c) for k,c in ce.items() if sp.simplify(c)!=0}
    # opaque atoms: name -> (lean text, sympy value)
    AT={}
    def derexp(v,d):
        r={}
        for y,c in DER[v].items():
            n=('a' if d=='K' else 'b')+v+y; AT[n]=(lean(c),c) if d=='K' else (lean_sw(c),swap(c))
            r['J' if (d=='L' and y=='JK') else y]=n
        return r
    def dopq(v,d):
        r=derexp(v,d); return '('+' + '.join(n if y=='1' else f'{n} * {"j" if y=="J" else LV[y]}' for y,n in r.items())+')'
    Z={}
    def addz(b,k,sign,atoms,fac): Z.setdefault((b,k),[]).append((sign,atoms,fac))
    def addder(v,d,sign,atoms,fac,k):
        for y,n in derexp(v,d).items():
            if y=='J': addz('1',k+1,sign,atoms+[n],fac)
            else: addz(y,k,sign,atoms+[n],fac)
    # left side
    lin_l=alg_l=None
    if main is None:
        txt,prf=dK(m); lin_l=txt; alg_l=txt; con=txt
        for v in V:
            if re.search(r'\bd%s\b'%LV[v],txt):
                lin_l=re.sub(r'\bd%s\b'%LV[v],dopq(v,'K'),lin_l); alg_l=re.sub(r'\bd%s\b'%LV[v],dercall(v,'K',1),alg_l); con=re.sub(r'\bd%s\b'%LV[v],dercall(v,'K',0),con)
        if 'djk' in txt:
            AT['u0']=('2 / (K * (K + 4))',2/(Ks*(Ks+4))); AT['u1']=('(K + 2) / (K * (K + 4))',(Ks+2)/(Ks*(Ks+4)))
            lin_l=lin_l.replace('djk','(u0 - u1 * jk)'); alg_l=alg_l.replace('djk','derJ K jk'); con=con.replace('djk','derJ K (loopJ K)')
        con=re.sub(r'\bjk\b','loopJ K',re.sub(r'\bj\b','loopJ L',con))
        for co,v,k,a,b in parse(m):
            if v in V: addder(v,'K',co,[],(a,b),k)
            elif v=='JK': addz('1',k,co,['u0'],(a,b)); addz('JK',k,-co,['u1'],(a,b))
    else: # main integrand, linear in the values with explicit coefficients: list (name, text, sympy, base, k)
        for n,(t,e) in main['atoms'].items(): AT[n]=(t,e)
        for (y,l) in main['comp'].items():
            for ats,rt,rs in l:
                b,k=('1',1) if y=='J' else (y,0)
                addz(b,k,1,['P0']+ats,('raw',rt,rs)); addz(b,k+1,1,['P1']+ats,('raw',rt,rs))
        lin_l,alg_l=main['lin'],main['alg']
    # combination
    lc=[];ac=[];cd=[]
    for i,(q,c) in enumerate(cm.items()):
        AT['r%d'%i]=(lean(c),c); lc.append(f'r{i} * ({tovals(ITEXT[q])})'); ac.append(f'({lean(c)}) * ({tovals(ITEXT[q])})'); cd.append(f'({lean(c)}) * {INT[q]} K L')
        for co,v,k,a,b in parse(q): addz(v,k,-co,['r%d'%i],(a,b))
    # certificate
    ld=[];ad=[];cf=[];fu=[];pr=[];dd=[]
    AT['p0']=('2 / (L * (L + 4))',2/(Ls*(Ls+4))); AT['p1']=('(L + 2) / (L * (L + 4))',(Ls+2)/(Ls*(Ls+4)))
    for i,(q,c) in enumerate(ce.items()):
        if q=='E0': parts=[(sp.Integer(1),'E',0,0,0),(sp.Rational(-1,2),'1',1,0,0)]
        else: parts=parse(q)
        assert len(parts)==1; co,v,k,a,b=parts[0]; n='s%d'%i; AT[n]=(lean(c),c); t=dterm(v,k,a,b)
        o=re.sub(r'\bdj\b','(p0 - p1 * j)',t); z=re.sub(r'\bdj\b','derJ L j',t); y=re.sub(r'\bdj\b','derJ L (loopJ L)',t)
        if v in V:
            o=re.sub(r'\bd%s\b'%LV[v],dopq(v,'L'),o); z=re.sub(r'\bd%s\b'%LV[v],dercall(v,'L',1),z); y=re.sub(r'\bd%s\b'%LV[v],dercall(v,'L',0),y)
            y=re.sub(r'(?<![\w])%s(?= \*)'%LV[v],FN[v],y)
        elif v=='JK': y=re.sub(r'\bjk\b','loopJ K',y)
        y=re.sub(r'\bj\b','loopJ L',y)
        ld.append(f'{n} * {o}'); ad.append(f'({lean(c)}) * {z}'); dd.append(f'({lean(c)}) * {y}')
        cf.append(f'({lean(c)}) * ({term(v,k,a,b,1,0)})')
        h=('h.L'+v) if v in V else '(hasDerivAt_const L (loopJ K))' if v=='JK' else '(hasDerivAt_const L 1)'
        gg=gl(a,b)+(' L)' if gl(a,b)[:3]=='pow' else ' hL)'); pr.append(f'((mono{k} {h}{" h.LJ" if k else ""} ({gg}).const_mul ({lean(c)}))')
        G=(a,b)
        if v in V: addder(v,'L',-1,[n],G,k)
        if k: addz(v,k-1,-k,[n,'p0'],G); addz(v,k,k,[n,'p1'],G)
        if a: addz(v,k,-a,[n],(a-1,0))
        if b: addz(v,k,-b,[n],(0,b-1))
    # checks and texts of the coefficient identities
    zs=[]
    def fac(G):
        if G[0]=='raw': return ['(%s)'%G[1]]
        a,b=G; return [] if a==b==0 else ['L'] if a==1 else ['L ^ %d'%a] if a>1 else ['(1 / L)'] if a==-1 else ['(1 / L ^ %d)'%-a] if a<0 else ['(1 / (L + 4))'] if b==-1 else ['(1 / (L + 4) ^ %d)'%-b]
    for (b,k),l in sorted(Z.items()):
        val=0; to=[];te=[]
        for sg,at,G in l:
            x=sp.Rational(sg)*(G[2] if G[0]=='raw' else gs(*G))
            for n in at: x*=AT[n][1]
            val+=x; sgt=[] if sg==1 else ['(%s)'%sg]
            to.append(' * '.join(sgt+at+fac(G)) or '1'); te.append(' * '.join(sgt+['(%s)'%AT[n][0] for n in at]+fac(G)))
        assert sp.cancel(sp.together(val))==0,(nm,b,k)
        zs.append((b,k,' + '.join(to),' + '.join(te)))
    return dict(cn=list(ce),nm=nm,m=None if main else m,AT=AT,zs=zs,lin=(lin_l,lc,ld),alg=(alg_l,ac,ad),comb=cd,cert=cf,certd=dd,prf=pr,con=None if main else con,kprf=None if main else prf)
CLOSED,NOLAM=[],[]
plain=lambda te: not re.search(r'/\s*\(|/ L',te)
def vars_in(t,names): return [n for n in names if re.search(r'\b%s\b'%n,t)]
def emit(r):
    nm=r['nm']; vals=['e','n','f','q','a','j','jk']; BAS={'1':'','E':'e','N':'n','F':'f','Q':'q','A':'a','JK':'jk'}
    jo=lambda l: ' + '.join(l) or '0'
    s=f'\n/-! ### {nm} -/\n'
    for i,(b,k,to,te) in enumerate(r['zs']):
        s+=wrap(f'\ntheorem coef{nm}{i} {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :\n    {te} = (0 : ℝ) := by\n') if not plain(te) else wrap(f'\ntheorem coef{nm}{i} {{K L : ℝ}} (_hK : 0 < K) (_hL : 0 < L) (_hKL : K ≠ L) :\n    {te} = (0 : ℝ) := by\n  ring\n')
        if plain(te): continue
        s+='  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL\n'+('  simp only [lam_comm K L]\n' if 'lam L K' in te else '')+'  field_simp\n'
        if f'{nm}{i}' not in CLOSED: s+=('  simp only [lam]\n' if f'{nm}{i}' not in NOLAM and 'lam' in te else '')+'  ring\n'
    st=f'{r["lin"][0]} =\n      {jo(r["lin"][1])} +\n      ({jo(r["lin"][2])})'; hz=[f'(h{i} : {to} = 0)' for i,(b,k,to,te) in enumerate(r['zs'])]
    whole=st+' '.join(hz); at=vars_in(whole,list(r['AT'])); vv=vars_in(whole,vals); hasL='L' if re.search(r'\bL\b',whole) else ''
    bt=lambda b,k: ' * '.join([x for x in (BAS[b],'' if k==0 else 'j' if k==1 else 'j ^ %d'%k) if x])
    lc=' + '.join((bt(b,k)+' * ' if bt(b,k) else '')+f'h{i}' for i,(b,k,_,_) in enumerate(r['zs']))
    s+=wrap(f'\ntheorem lin{nm} {{{hasL} {" ".join(at)} : ℝ}} ({" ".join(vv)} : ℝ)\n    '+'\n    '.join(hz)+f' :\n    {st} := by\n  linear_combination {lc}\n')
    al=f'{r["alg"][0]} =\n      {jo(r["alg"][1])} +\n      ({jo(r["alg"][2])})'
    s+=wrap(f'\ntheorem alg{nm} {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) ({" ".join(vv)} : ℝ) :\n    {al} :=\n  lin{nm} {" ".join(vv)} '+' '.join(f'(coef{nm}{i} hK hL hKL)' for i in range(len(hz))))+'\n'
    itn=INT[r['m']] if r['m'] else 'intMain'
    s+=wrap(f'\n/-- The certificate for `{itn}`. -/\nnoncomputable def cert{nm} ({"K" if re.search("K",jo(r["cert"])) else "_K"} {"L" if r["cert"] else "_L"} : ℝ) : ℝ :=\n  {jo(r["cert"])}')+'\n'
    s+=wrap(f'\n/-- The combination of integrands for `{itn}`. -/\nnoncomputable def comb{nm} ({"K L" if r["comb"] else "_K _L"} : ℝ) : ℝ :=\n  {jo(r["comb"])}')+'\n'
    c_=[parse(q)[0] for q in r['cn']]; SA=(', one_mul' if any(x[1]=='1' for x in c_) else '')+(', mul_one' if any(x[3]==x[4]==0 for x in c_) else '')
    u=any(' hL)' in x for x in r['prf']); HL=' (hL : 0 < L)' if u else ''; HA=' hL' if u else ''
    s+=f'\ntheorem hasDerivAt_cert{nm} {{K L : ℝ}}{HL} ({'h' if ' h.' in ' '.join(r['prf']) else '_h'} : InnerDerivs K L) : HasDerivAt (cert{nm} K)\n'
    s+=wrap(f'    ({jo(r["certd"])}) L := by')+'\n'
    if r['cert']:
        p=r['prf'][0]
        for x in r['prf'][1:]: p=f'({p}).fun_add\n    {x}'
        s+=wrap(f'  have h1 :=\n    {p}')+f'\n  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)\n  simp only [cert{nm}{SA}]\n'
    else: s+=f'  exact hasDerivAt_const L 0\n'
    if r['con'] is not None:
        s+=f'\n/-- **The relation for `{itn}`.** -/\ntheorem rel{nm} {{K L : ℝ}} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :\n    DifferentiableAt ℝ (cert{nm} K) L ∧\n      HasDerivAt (fun x => {itn} x L) (comb{nm} K L + deriv (cert{nm} K) L) K := by\n'
        s+=f'  have hc := hasDerivAt_cert{nm}{HA} h\n  refine ⟨hc.differentiableAt, ?_⟩\n  rw [hc.deriv]\n'+wrap(f'  have hk : HasDerivAt (fun x => {itn} x L) ({r["con"]}) K :=\n    {r["kprf"]}')+'\n'+wrap('  exact hk.congr_deriv'+f' (alg{nm} hK hL hKL {" ".join("(%s)"%{**FN,"J":"loopJ L"}[{v:k for k,v in {**LV,"J":"j"}.items() if k!="JL"}[x]] for x in vv)})')+'\n'
    return s
NZ='''
theorem nonzero {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) : K ≠ 0 ∧ L ≠ 0 ∧ K + 4 ≠ 0 ∧
    L + 4 ≠ 0 ∧ K + 16 ≠ 0 ∧ K + L + 4 ≠ 0 ∧ L + K + 4 ≠ 0 ∧ K - L ≠ 0 ∧ L - K ≠ 0 ∧ lam K L ≠ 0 :=
  ⟨hK.ne', hL.ne', by positivity, by positivity, by positivity, by positivity, by positivity,
    sub_ne_zero.mpr hKL, sub_ne_zero.mpr hKL.symm, (lam_pos hK hL).ne'⟩
'''
if 'base' in what:
    t=open(out+'/NumRelBase.lean').read(); open(out+'/NumRelBase.lean','w').write(t.replace(FOOT,NZ+FOOT))
TXT='''For `0 < K`, `0 < L`, `K ≠ L` the derivative of the integrand with respect to `K` is a combination
of the integrands with coefficients which depend on `K` only, plus the derivative with respect to
`L` of an explicit certificate. The identity is linear in the inner functions and powers of
`loopJ L`; its coefficients are checked one by one. The file is generated.'''
FILES={'One':['E0','E[M-1]','N[M-2]','N[M-1]','N[L-1]'],'Two':['EJ[]','EJ[M-1]','NJ[]','NJ[M-1]','FJ[M-1]'],'Three':['QJ[L]','X','AJ[]','S'],'Four':['QJ[]']}
if 'small' in what:
    for f,l in FILES.items():
        s=HEAD%('QED.FourLoop.SetOneC.NumRelBase','Group I(c), decimals: relations between the integrands, part '+f.lower(),TXT)
        for m in l: s+=emit(relation(m)); print(f,m,flush=True)
        open(out+f'/NumRel{f}.lean','w').write(s+FOOT)

