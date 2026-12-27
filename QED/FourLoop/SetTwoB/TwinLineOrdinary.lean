/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for ordinary differences in squared masses
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

def diff (x y : ℝ) := photonD (√x) (√y)

theorem diff_regular (hx : 0 < x) (hy : 0 < y) : Regular (diff x y) :=
  ordinary (sqrt_pos.mpr hx) (sqrt_pos.mpr hy)

theorem diff_eq (hx : 0 < x) (hy : 0 < y) :
    diff x y = one x - one y := by
  funext s
  rw [diff,photonD,sq_sqrt hx.le,sq_sqrt hy.le,one_div,one_div]
  rfl

theorem of_price (hk : 0 < K) (h : ∀ s, 0 < s → factor s ≤ N * (s+K))
    (hn : 0 ≤ N) (hx : K ≤ x) (hy : K ≤ y) : Small (2*N) (diff x y) := by
  have hu (a s : ℝ) (ha : K ≤ a) (hs : 0 < s) :
      factor s * |one a s| ≤ N ∧ factor s * |s * deriv (one a) s| ≤ N := by
    have hp := hk.trans_le ha
    have ht := Share.one_pos hp hs.le
    have hv : factor s * |one a s| ≤ N := by
      rw [abs_of_pos ht,one,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact (h s hs).trans (mul_le_mul_of_nonneg_left (by linarith) hn)
    refine ⟨hv,(mul_le_mul_of_nonneg_left ?_ (factor_pos _).le).trans hv⟩
    rw [(one_deriv hp hs.le).deriv,neg_mul,mul_neg,abs_neg,abs_of_pos (by positivity),
      abs_of_pos ht,← mul_assoc]
    exact mul_le_of_le_one_left ht.le (Share.one_times hp hs.le)
  rw [diff_eq (hk.trans_le hx) (hk.trans_le hy)]
  refine ⟨by positivity,fun s hs => ?_,fun s hs => ?_⟩
  · rw [Pi.sub_apply,two_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub ..) (factor_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hu _ _ hx hs).1 (hu _ _ hy hs).1
  rw [deriv_sub (one_deriv (hk.trans_le hx) hs.le).differentiableAt
    (one_deriv (hk.trans_le hy) hs.le).differentiableAt,mul_sub,two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (factor_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (hu _ _ hx hs).2 (hu _ _ hy hs).2

theorem low (ha : 0 < a) (ha1 : a ≤ 1) (hx : a ≤ x) (hy : a ≤ y) :
    Small (2/a) (diff x y) := by
  rw [show (2:ℝ)/a = 2*(1/a) by ring]
  refine of_price ha (fun s hs => ?_) (by positivity) hx hy
  rw [one_div,inv_mul_eq_div,le_div_iff₀ ha]
  have hm : factor s ≤ 1+s :=
    max_le (by linarith) (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  nlinarith [mul_le_mul_of_nonneg_right hm ha.le]

theorem high (ha : 4 ≤ a) (hx : a ≤ x) (hy : a ≤ y) :
    Small (1/√a) (diff x y) := by
  have h : 0 < a := by linarith
  rw [show (1:ℝ)/√a = 2*(1/(2*√a)) by ring]
  refine of_price h (fun s hs => ?_) (by positivity) hx hy
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have hm : 2 ≤ √a := by rw [← root_four]; exact sqrt_le_sqrt ha
  unfold factor
  rcases le_total (√s) 1 with he|he
  · rw [max_eq_left he]
    nlinarith [sq_sqrt h.le]
  rw [max_eq_right he]
  nlinarith [sq_nonneg (√a-√s),sq_sqrt hs.le,sq_sqrt h.le]
end
end QED.ChainPilot.Twin.Line
end
