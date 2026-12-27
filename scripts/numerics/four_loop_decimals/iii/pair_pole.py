"""Pole.lean of a pair: the remainder of the certificate tends to 0 for d -> 4.

usage: pair_pole.py TAG     after pair_small.py or pair_large.py
q has a zero of order r in d - 4, the poles have order at most 3.
"""
import paths
import re,sys,os,pickle
from sympy import symbols,factor_list,Poly,discriminant,Rational
tag=sys.argv[1];qd=pickle.load(open(paths.SOL/(tag+'.sol'),'rb'))['q'];r=min(m[1] for m in qd);E=r+4;f,p=tag[0],int(tag[1]);F=f.upper();k=3*'abcdghij'.index(f)+p;P=3;assert r+P<E
B=str(paths.OUT)+'/';N='Cut'+tag.upper();LARGE=tag[0] in 'acdi';M='PoleAll' if LARGE else 'PoleH0' if tag=='h0' else 'PoleBGHJ'
f10='abcdefghij'.index(f)
# bit i: the affine form i contains d - 4; behind the end of the table `get` gives the last form
if LARGE:
  codes=pickle.load(open(paths.RAW/(tag+'.cut.pkl'),'rb'))['codes']
  BITS=sum(1<<i for i,x in enumerate(codes+[codes[-1]]*(256-len(codes))) if x>>32&65535!=32768)
COLS=f'''/-- The numbers of the affine forms with `d - 4`, as the bits of one number. -/
def formBits : ℕ :=
  0x{BITS:x}

theorem formBits_ok : maskOk codes formBits = true := by
  decide +kernel

theorem cols_pole : poleCols codes pole {k} (colsOf layers rest) = true :=
  poleCols_of_mask formBits_ok (by decide +kernel)

''' if LARGE else f'''theorem cols_pole : poleCols codes pole {k} (colsOf layers rest) = true := by
  decide +kernel

'''
import textwrap
w=lambda t,i,j=2:'\n'.join(textwrap.wrap(t,98,initial_indent=' '*i,subsequent_indent=' '*(i+j),break_long_words=False,break_on_hyphens=False))
HEAD=open(B+N+'/Link.lean').read().split('public import')[0]
o=HEAD+f'''public import QED.FourLoop.SetThree.Num.{N}.Value
public import QED.FourLoop.SetThree.Num.{M}.Sector{k}
public import QED.FourLoop.SetThree.Num.Bare
public import QED.DimReg.GaussCert.CutPole{'Mask' if LARGE else ''}

/-!
# The bare density of `f3{f}` with the massive photon {p} in master integrals, for `d → 4`

All values in the remainder of the certificate have poles of order at most {P} at `d = 4`
(`pole_sound`, `cols_pole`, `target_pole`). The remainder has the factor `(d - 4) ^ {E}`, and `q` has
a zero of order {r}. So the value of the bare density is the combination of the masters up to a term
which tends to zero, for `d → 4` and `T → T₀`, if the coefficient of `(d - 4) ^ {r}` in `q` does not
vanish at `T₀` (`tendsto_bare`).
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.{M}
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.{N}

/-- The check that a label is in one of the tables of poles, with an order at most {P}. -/
noncomputable def pole (κ : ℕ) : Bool :=
'''
o+=f'''  faces{k}.bound {k} κ {P}

variable {{l : Filter ℝ}} {{T₀ : ℝ}}

/-- Labels which pass the check have a pole of order at most {P}. -/
theorem pole_sound (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀) (κ : ℕ)
    (h : pole κ = true) : prob.PoleAt (l ×ˢ 𝓝 T₀) {P} κ :=
  isBigO{k} h hl hi ht₀
'''
o+=f'''
{COLS}theorem target_pole : poleTgt pole {k} target (target.map fun u => packLab {k} u.1) = true := by
  decide +kernel

theorem q_low : q.low {r} = [] := by
  decide +kernel

/-- **The identity with the remainder**, for the value of the bare density. -/
theorem bare_eq : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    q.eval (T : ℂ) (d - 4) 1 * bareVal d T {f10} {p} -
      (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 * secVal prob d T {k} (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ {E} * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d T {k}) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ?_⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h, show bareVal d T {f10} {p} = ((tgt{F} {p}).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (top{F} {p})).sum from rfl]
  simp

/-- **The bare density in master integrals for `d → 4`.** The remainder tends to zero, for
irrational `d → 4` and `T → T₀`, for every `T₀ > 0` at which the lowest
coefficient of `q` does not vanish. -/
theorem tendsto_bare (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : (q.high {r}).eval (T₀ : ℂ) 0 1 ≠ 0) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 {f10} {p} -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 {k} (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  obtain ⟨v, hv⟩ := bare_eq
  have h1 : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (l ×ˢ 𝓝 T₀) (𝓝 (4 - 4)) :=
    Tendsto.sub_const (((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 T₀) l).mono_right hl)).trans
        (by rw [Complex.ofReal_ofNat])) 4
  have h2 : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (l ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  have h3 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.1 :=
    tendsto_fst.eventually (hl (lt_mem_nhds zero_lt_four))
  have h4 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.2 := tendsto_snd.eventually (lt_mem_nhds ht₀)
  refine tendsto_sub_div (p := {P}) (E := {E}) q_low h0 (by norm_num) hl
    (hi.mono fun d hd h => hd 4 (by rw [h]; norm_num))
    (cutRem_isBigO_sector (Bx := box) (q := q) rfl (pole_sound hl hi ht₀) cols_pole target_pole
      (h1.isBigO_one ℂ) (h2.isBigO_one ℂ) v) ?_
  filter_upwards [h3, h4, tendsto_fst.eventually hi] with x h5 h6 h7
  exact hv x.1 x.2 h5 h7 h6
'''

# the lowest coefficient of q, factored, and the condition on T₀
x=symbols('x')
lead=sorted((i,c) for (i,j),c in qd.items() if j==r);c0,fs=factor_list(sum(c*x**i for i,c in lead));fs.sort(key=lambda u:(Poly(u[0],x).degree(),str(u[0])))
def txt(g,v):
    t=''
    for (i,),c in Poly(g,x).terms():
        m='' if i==0 else v if i==1 else f'{v} ^ {i}';a=abs(int(c));b=str(a) if not m else m if a==1 else f'{a} * {m}'
        t+=(('-' if c<0 else '') if not t else (' - ' if c<0 else ' + '))+b
    return t
pw=lambda g,n,v:(f'({txt(g,v)})' if txt(g,v)!=v else v)+(f' ^ {n}' if n>1 else '')
prod=lambda v:' * '.join([f'({c0})' if c0<0 else str(c0)]+[pw(g,n,v) for g,n in fs])
hyp=[];prf=[];pos=[]
for g,n in fs:
    a=[int(c) for c in Poly(g,x).all_coeffs()]
    if len(a)==2:
        z=Rational(-a[1],a[0])
        if z<=0:e='(by positivity)'
        else:
            h=f'h{len(hyp)}';hyp.append(f'({h} : T₀ ≠ {z.p if z.q==1 else f"{z.p} / {z.q}"})');e=f'(fun h => {h} (by linarith))'
    elif discriminant(g,x)<0 or all(c>0 for c in a):nm=f'p{len(pos)}';pos.append(f'    have {nm} : 0 < {txt(g,"T₀")} := by\n      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]\n');e=f'{nm}.ne\''
    else:h=f'h{len(hyp)}';hyp.append(f'({h} : {txt(g,"T₀")} ≠ 0)');e=h
    prf.append(f'pow_ne_zero {n} {e}' if n>1 else e)
print('q at d = 4:',prod('T'),hyp)
P0=prf[0] if len(prf)==1 else None
o+=f"""
/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℂ) : (q.high {r}).eval T 0 1 =
{w(prod("T")+" := by",4)}
  have h : ((q.high {r}).filter fun u => u.2.1 = 0) =
{w('['+', '.join(f'({i}, 0, 0, {c})' for i,c in lead)+'] := by',6)}
    decide +kernel
  rw [eval_zero, h]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- **The bare density in master integrals for `d → 4`**, with the excluded points of `T₀`. -/
theorem tendsto_bare_of_ne (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
{w(' '.join(hyp)+' :',4)}
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 {f10} {p} -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 {k} (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  refine tendsto_bare hl hi ht₀ ?_
{w('have h : '+prod("T₀")+' ≠ 0 := by',2,4)}
    have hc : ({c0} : ℝ) ≠ 0 := by norm_num
"""+''.join(pos)+w('exact '+'mul_ne_zero ('*(len(prf)-1)+'mul_ne_zero hc '+') '.join(e if e[0]=='(' or ' ' not in e else f'({e})' for e in prf),4)+f"""
  rw [q_lead]
  exact_mod_cast h

end QED.FourLoop.SetThree.Num.{N}
"""
if tag=='h0':     # the older form of the tables PoleH0 (pole_h0.py): one test for every face
    s=' '.join((paths.SRC/'PoleH0/Sector15.lean').read_text().split());fc=re.findall(r'theorem lab15_\d+ : allK \(fun u => labelK \(nat_lit (\d+)\) \(nat_lit 15\) (\[.*?\]) (\[.*?\]) tL(\d+) u',s)
    o=o.replace(f'  faces{k}.bound {k} κ {P}\n',' ||\n'.join(w(f'labelK (nat_lit {n}) (nat_lit 15) {g} {h} tL{c} κ 3',2) for n,g,h,c in fc)+'\n')
    pr=f'by\n  simp only [pole, Bool.or_eq_true] at h\n  rcases h with '+'('*(len(fc)-1)+'h'+' | h)'*(len(fc)-1)
    for j,(n,g,h,c) in enumerate(fc):pr+=f'\n  · exact Prob.isBigO_value_of_codes class{c} labs{c} (fun _ _ hd ht => fine15 hd ht) full15\n      (Tab.member_of_codes full15 codes{c} sec15 mem15_{j}) (by decide +kernel) h hl hi ht₀'
    o=o.replace(f'\n  isBigO{k} h hl hi ht₀\n',' '+pr+'\n')
open(f'{B}{N}/Pole.lean','w').write(o);print(len(o),'long lines',[i+1 for i,l in enumerate(o.split('\n')) if len(l)>100])
