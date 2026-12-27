"""Writes TwinStartRegular.lean, the passages through the seven panels.  usage: join.py P"""
import sys, re, json, math, pickle
from fractions import Fraction as Fr
from amp import BR
p=int(sys.argv[1]);so=pickle.load(open('sol.pkl','rb'));WP=so['WP'];W=json.load(open('weights8.json'))['w'];n=56
rn=lambda v:(v+(1<<(WP-p-1)))>>(WP-p)
P=[[[rn(c) for c in q] for q in o['P']] for o in so['panels']]
ev=lambda q,s:sum(c if s>0 or i%2==0 else -c for i,c in enumerate(q))
g=[]
for k in range(7):
    t=open(f'out/TwinStartPanel{k}.lean').read();r=re.search(r'fn (\d+) (\d+) sol \((\S+) : ℝ\) \((\S+) : ℝ\) τ',t);q=re.search(r'Real\.exp \((\S+)\) \*\n\s*\(e \+ (\d+) / scale \* \(?([\d/]+)\)?\)',t);assert int(r[2])==p
    d=dict(a=int(r[1]),c=r[3],r=r[4],q=Fr(q[1]),dn=int(q[2]),len=Fr(q[3]));u=math.ceil(d['q']*10);d['u']=u
    F=1
    while Fr(27182818286,10**10)**u>F**10:F+=1
    d['F']=F;d['nu']=math.ceil(Fr(d['dn'],2**40)*d['len']);g.append(d)
J=[]
for k in range(6):
    w,v=W[k],W[k+1];eta=max(-(-abs(ev(P[k+1][i],1)-ev(P[k][i],-1))//w[i]) for i in range(n));x=max(-(-1024*w[i]//v[i]) for i in range(n));x1=max(-(-v[i]//w[i]) for i in range(n));J.append((max(eta,1),x,x1))
A,B=Fr(1),Fr(0)
for k in range(7):
    if k:e,x,_=J[k-1];A,B=A*Fr(x,1024),(B+e)*Fr(x,1024)
    A,B=A*g[k]['F'],(B+g[k]['nu'])*g[k]['F']
K1,K2=math.ceil(A),math.ceil(B);print([(d['F'],d['nu']) for d in g],J);print('factor 2^%.2f'%math.log2(K1),'panels 2^%.2f'%(math.log2(K2)-p),'largest weight 2^%.1f'%math.log2(max(W[6])))
M='QED.FourLoop.SetTwoB.';br=[(str(a),str(b)) for a,b in BR]
o='/-\nReleased under Apache 2.0.\n-/\nmodule\n\n'+''.join(f'public import {M}TwinStartPanel{k}\n' for k in range(7))+f'''public import QED.Quadrature.ResidualDown
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The regular panels in `t` from `32` down to `5 / 3`

The seven panels are joined: `regular` takes an enclosure of the sixteen functions and the forty
integrals at `t = 32` to an enclosure at `t = 5 / 3`. Errors are measured in units of `2 ^ (-{p})`
times the weights of the panels. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Chain

/-- The exponential of a rational number. -/
theorem exp_le {{q : ℝ}} {{u F : ℕ}} (hq : q ≤ u / 10)
    (h : (2.7182818286 : ℝ) ^ u ≤ (F : ℝ) ^ 10) : Real.exp q ≤ F := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Nat.cast_nonneg _) (le_trans ?_ h)
  rw [← Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr (show ((10 : ℕ) : ℝ) * q ≤ u * 1 by push_cast; linarith)).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _

/-- The approximate solution at the right end of a panel. -/
theorem fn_right {{N : ℕ}} (a p : ℕ) (P : List Code) {{c r b : ℝ}} (hr : r ≠ 0) (hb : b = c + r)
    (i : Fin N) : fn a p P c r b i = val a p (P.getD i nil) 1 := by
  rw [fn, hb, add_sub_cancel_left, div_self hr]

/-- The approximate solution at the left end of a panel. -/
theorem fn_left {{N : ℕ}} (a p : ℕ) (P : List Code) {{c r b : ℝ}} (hr : r ≠ 0) (hb : b = c - r)
    (i : Fin N) : fn a p P c r b i = val a p (P.getD i nil) (-1) := by
  rw [fn, hb, sub_sub_cancel_left, neg_div, div_self hr]

/-- The constants of one panel: `z` is `2 ^ {p}` and `F` bounds the exponential. -/
theorem collect {{w X ε F ν d z E G : ℝ}} (hw : 0 ≤ w) (hz : 0 < z) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hX : X ≤ w * (E * (ε / z + d))) (hε : 0 ≤ ε) (hE : E ≤ F) (hdν : d * z ≤ ν)
    (hK : F * (ε + ν) ≤ G) : X ≤ w * (G / z) := by
  have h₁ : ε / z + d ≤ (ε + ν) / z := by
    rw [add_div]; gcongr; rwa [le_div_iff₀ hz]
  have h₂ : 0 ≤ ε / z + d := by positivity
  have h₃ : 0 ≤ F * (ε / z + d) → E * (ε / z + d) ≤ F * (ε / z + d) := fun _ => by gcongr
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ hw)
  by_cases hF : 0 ≤ F
  · refine (h₃ (by positivity)).trans ((mul_le_mul_of_nonneg_left h₁ hF).trans ?_)
    rw [← mul_div_assoc]; gcongr
  · have h₄ : E * (ε / z + d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hE.trans (not_le.mp hF).le) h₂
    exact h₄.trans (by positivity)
'''
for k in range(7):
    d=g[k];a,b=br[k];Q=d['q'];L=d['len'];sl=f'Panel{k}'
    o+=f'''
/-- The panel `[{a}, {b}]` downwards. -/
theorem down{k} {{ε : ℝ}} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 ({b}) i - val {d['a']} {p} ({sl}.sol.getD i nil) 1| ≤
      ({sl}.wt.getD i 0 : ℝ) * (ε / 2 ^ {p})) (i : Fin 56) :
    |wide 32 ({a}) i - val {d['a']} {p} ({sl}.sol.getD i nil) (-1)| ≤
      ({sl}.wt.getD i 0 : ℝ) * ({d['F']} * (ε + {d['nu']}) / 2 ^ {p}) := by
  have h := {sl}.error (e := ε / 2 ^ {p}) (τ := {b}) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) ({a}) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : ({sl}.scale : ℝ) = 2 ^ {p} * 2 ^ 40 := by rw [{sl}.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ {p} := by positivity
  generalize (2 : ℝ) ^ {p} = z at h hz ⊢
  have hd : ({d['dn']} / (z * 2 ^ 40) * {L if L.denominator==1 else '(%s)'%L} : ℝ) * z ≤ {d['nu']} := by
    rw [show ({d['dn']} / (z * 2 ^ 40) * {L if L.denominator==1 else '(%s)'%L} : ℝ) * z =
      {d['dn']} * ({L}) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := (({d['F']} : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := {d['u']}) (by norm_num) (by norm_num)) hd (by norm_num)
'''
for k in range(6):
    e,x,x1=J[k];b=br[k][0];aa,ab=g[k]['a'],g[k+1]['a']
    o+=f'''
theorem jump{k} : joinAll {ab} {aa} {e} {x1} 1 Panel{k+1}.sol Panel{k}.sol Panel{k+1}.wt Panel{k}.wt =
    true := by decide +kernel

theorem weight{k} : leAll 56 {x} 1024 Panel{k}.wt Panel{k+1}.wt = true := by decide +kernel

/-- The passage at `{b}`. -/
theorem pass{k} {{ε : ℝ}} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 ({b}) i - val {aa} {p} (Panel{k}.sol.getD i nil) (-1)| ≤
      (Panel{k}.wt.getD i 0 : ℝ) * (ε / 2 ^ {p})) (i : Fin 56) :
    |wide 32 ({b}) i - val {ab} {p} (Panel{k+1}.sol.getD i nil) 1| ≤
      (Panel{k+1}.wt.getD i 0 : ℝ) * ({x} / 1024 * (ε + {e}) / 2 ^ {p}) := by
  have h := panel_join_down (N := 56) (Y := wide 32 ({b})) rfl (by norm_num) (by positivity)
    jump{k} weight{k} he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ {p} = z
  push_cast; ring
'''
o+=f'''
/-- **From `32` to `5 / 3`.** An enclosure at `t = 32` gives an enclosure at `t = 5 / 3`. -/
theorem regular {{ε : ℝ}} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 32 i - val {g[0]['a']} {p} (Panel0.sol.getD i nil) 1| ≤
      (Panel0.wt.getD i 0 : ℝ) * (ε / 2 ^ {p})) (i : Fin 56) :
    |wide 32 (5 / 3) i - val {g[6]['a']} {p} (Panel6.sol.getD i nil) (-1)| ≤
      (Panel6.wt.getD i 0 : ℝ) *
        (({K1} * ε + {K2}) / 2 ^ {p}) := by
  have h₀ := down0 hε he
'''
for k in range(6):
    o+=f'  have p{k} := pass{k} (by positivity) h{"₀₁₂₃₄₅₆"[k]}\n  have h{"₀₁₂₃₄₅₆"[k+1]} := down{k+1} (by positivity) p{k}\n'
o+=f'''  refine (h₆ i).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  gcongr
  linarith

end QED.ChainPilot.Twin.Space.Start.Chain

end
'''
open('out/TwinStartRegular.lean','w').write(o);print('longest line',max(map(len,o.split('\n'))),o.count('\n'))
