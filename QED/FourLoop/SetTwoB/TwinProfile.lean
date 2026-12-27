/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinCancellation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform L¹ decoupling of signed one-bubble profiles, including near coincidences
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

def size (f : ℝ → ℝ) := ∫ u, |f u| ∂μ

def error (R : PV) (u : ℝ) := mixed R u - profile 1 u

theorem ordered' (hb : 1 ≤ b) (ha : b ≤ a) (he : 1+c+d = 0) (hm : 1+c*a+d*b = 0)
    (hl : 0 < L) (hL : L^4 ≤ b) :
    size (fun u => c * profile a u + d * profile b u) ≤ 2/L := by
  have hr : c*(a-b) = b-1 := by linarith only [hm,congrArg (· * b) he]
  have h (u : ℝ) : c*profile a u + d*profile b u =
      c*(profile a u - profile b u) - profile b u := by
    linarith only [congrArg (· * profile b u) he]
  simp only [size,h]
  rcases ha.eq_or_lt with ha|ha
  · subst a
    have hr' : (0:ℝ)*(b-b) = b-1 := by simpa using hr
    simpa using ordered hb le_rfl le_rfl hr' hl hL
  exact ordered hb ha.le (nonneg_of_mul_nonneg_left
    (hr.symm ▸ sub_nonneg.mpr hb) (sub_pos.mpr ha)) hr hl hL

theorem escape (R : PV) (hl : 0 < L) (ha : L^4 ≤ R.a) (hb : L^4 ≤ R.b) :
    size (error R) ≤ 2/L := by
  have e : error R = fun u => R.c*profile R.a u + R.d*profile R.b u := by
    funext u
    simp [error,mixed]
  rw [e]
  rcases le_total R.b R.a with h|h
  · exact ordered' R.hb h R.charge R.mass hl hb
  simp_rw [add_comm (R.c*_)]
  exact ordered' R.ha h (by linarith only [R.charge]) (by linarith only [R.mass]) hl ha

theorem mixed_int (R : PV) : Integrable (mixed R) μ :=
  (finite le_rfl).add (((finite R.ha).const_mul R.c).add ((finite R.hb).const_mul R.d))

theorem error_int (R : PV) : Integrable (error R) μ := (mixed_int R).sub (finite le_rfl)

theorem unit_size : size (profile 1) ≤ 1 := by
  simp only [size,abs_of_nonneg (positive_profile le_rfl _)]
  exact area_bounds.2

theorem mixed_size (R : PV) : size (mixed R) ≤ 3 := by
  have he := escape R zero_lt_one (by simpa using R.ha) (by simpa using R.hb)
  have hb : size (mixed R) ≤ size (error R) + size (profile 1) := by
    unfold size
    rw [←integral_add (error_int R).abs (finite le_rfl).abs]
    refine integral_mono (mixed_int R).abs ((error_int R).abs.add (finite le_rfl).abs) (fun u => ?_)
    simpa only [Real.norm_eq_abs,error,Pi.add_apply] using
      norm_le_norm_sub_add (mixed R u) (profile 1 u)
  linarith only [hb,he,unit_size]
end
end QED.ChainPilot.Twin
end
