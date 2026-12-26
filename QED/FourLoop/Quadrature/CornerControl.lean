/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerPiece
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two logarithmic polynomials with uniform error in an integrable weight
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def W (z : ℝ) : ℝ := 1 + |log z|
theorem Wpos (z : ℝ) : 0 < W z := by unfold W;positivity

def Controls (p : Poly) (f : ℝ → ℝ) :=
  ∀ z ∈ J, |p.eval z| ≤ 16*W z ∧ |f z - p.eval z| ≤ fee * W z

theorem quotient {z d y v : ℝ} {m : ℕ} (hz : 0 < z) (hd : z^m ≤ d)
    (he : |y - d*v| ≤ precision*z^m) : |y/d-v| ≤ precision := by
  have hp := (pow_pos hz m).trans_le hd
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,←abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm v]
  exact he.trans (mul_le_mul_of_nonneg_left hd (by norm_num [precision]))

theorem Poly.size {f : Poly} (h : f.good = true) {z : ℝ} (hz : z ∈ J) :
    |val f.q z| ≤ 16 ∧ |f.eval z| ≤ 16 * W z := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : |val f.p z| ≤ 16 := by
    simpa using fit_bound (m:=16) (by simpa using h.1) hz
  have hq : |val f.q z| ≤ 16 := by
    simpa using fit_bound (m:=16) (by simpa using h.2) hz
  refine ⟨hq,?_⟩
  rw [eval,W,mul_add,mul_one]
  refine (abs_add_le _ _).trans (add_le_add hp ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

theorem complete {a : Piece} {f : ℝ → ℝ}
    (hc : a.check = true) (hp : a.Positive) (hs : a.Shows f) : Controls a.poly f := by
  intro z hz
  simp only [Piece.check,Bool.and_eq_true] at hc
  have hd := hp z hz
  obtain ⟨hq,he⟩ := Poly.size hc.1.1 hz
  refine ⟨he,?_⟩
  have hu := quotient hz.1 hd (localSound hc.1.2 hz)
  have hv := quotient hz.1 hd (localSound hc.2 hz)
  rw [show val [] z = 0 by simp [val,ev],mul_zero,add_zero] at hv
  let v := fun r => meaning source z r / ev a.den z
  have df : f z - a.poly.eval z =
      (v a.r - (val a.poly.p z + c*val a.poly.q z)) +
      log (z/2)*(v a.t - val a.poly.q z) + (c-log 2)*val a.poly.q z := by
    have ht := hs z hz
    have hne := ((pow_pos hz.1 a.pole).trans_le hd).ne'
    rw [← eq_div_iff hne] at ht
    rw [ht,Poly.eval,log_div hz.1.ne' (by norm_num)]
    unfold v
    ring
  have hl : |log (z/2)| ≤ W z := by
    rw [log_div hz.1.ne' (by norm_num),W,add_comm]
    apply (abs_sub _ _).trans
    exact add_le_add le_rfl (by rw [abs_le];constructor <;>
      linarith [MomentBounds.logTwo.1,MomentBounds.logTwo.2])
  rw [df]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  rw [abs_mul,abs_mul,abs_sub_comm c]
  refine (add_le_add (add_le_add hu (mul_le_mul hl hv (abs_nonneg _) (Wpos z).le))
    (mul_le_mul c_close hq (abs_nonneg _) tol_pos.le)).trans ?_
  norm_num [W,fee,tol,precision]
  linarith [abs_nonneg (log z)]

end
end QFT.Corner
end
