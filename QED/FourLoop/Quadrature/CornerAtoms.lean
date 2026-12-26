/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCore
public import QED.Polylog.Deriv
public import QED.Polylog.Reflection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small differential certificate for logarithms and dilogarithms
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Polylog

inductive Atom
  | one | minus | plus | high | dilog | negLi | highLi | piSq
  deriving DecidableEq, Repr

def source : Atom → ℝ → ℝ
  | .one, _ => 1
  | .minus, z => log (1-z/2)
  | .plus, z => log (1+z/2)
  | .high, z => log (2-z/2)
  | .dilog, z => Li₂ (z/2)
  | .negLi, z => Li₂ (-(z/2))
  | .highLi, z => Li₂ (z/2-1) + π^2/12
  | .piSq, _ => π^2

def tol : ℝ := 1/10^44
def ticks : ℤ := 9*10^6
theorem tol_pos : 0 < tol := by norm_num [tol]

def defect (p q r : List ℤ) := plus (times q (dX p)) r

theorem correct {p q r : List ℤ} {m : ℕ} (h : lower (defect p q r) m ticks = true)
    {x : ℝ} (hx : x ∈ J) : |ev q x * val (dX p) x + val r x| ≤ tol * x^m := by
  have hv := lower_sound h hx
  rw [defect,ev_plus,ev_times] at hv
  rw [val,val,mul_div_assoc',← add_div,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
  refine hv.trans_eq ?_
  norm_num [ticks,tol,D]
  ring

theorem compare {p : List ℤ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ∀ s ∈ J, HasDerivAt f (g s) s) {e a : ℝ} (he : 0 ≤ e)
    (h0 : |f 0-val p 0| ≤ a) {m : ℕ}
    (hb : ∀ s ∈ J, |g s-val (dX p) s| ≤ e * s^m) {x : ℝ} (hx : x ∈ J) :
    |f x-val p x| ≤ a + e * x^(m+1) := by
  have hsub : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hx.2.le
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun t => f t-val p t)
    (fun t => g t-val (dX p) t) hx.1 ((hf.mono hsub).sub (val_cont p).continuousOn)
    (fun t ht => (hg _ ⟨ht.1,ht.2.trans hx.2⟩).sub (val_deriv p t))
  rw [sub_zero,eq_div_iff hx.1.ne'] at h
  have hh := hb s ⟨hs.1,hs.2.trans hx.2⟩
  have h' := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le _) he)
  calc
    _ = |(f 0-val p 0)+(g s-val (dX p) s)*x| := by rw [h]; ring_nf
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add h0 ?_)
      rw [abs_mul,abs_of_pos hx.1,pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' hx.1.le

end
end QFT.Corner
end
