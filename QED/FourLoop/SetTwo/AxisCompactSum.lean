/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.AxisCompactPairs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dyadic summation at both ends of the photon interval
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F]
  {Φ : Lepton.Flavors F} {rep : F → F} {m S c s a b x y : ℝ}

theorem joinQ (w : Config P Φ rep m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    qPair Φ rep P.e a d x - qPair Φ rep P.e a d y =
      (qPair Φ rep P.e a b x - qPair Φ rep P.e a b y) +
      (qPair Φ rep P.e b d x - qPair Φ rep P.e b d y) := by
  have hm := w.hm
  have h := fun {t} ht => qPair_add Φ rep w.hm w.mass w.repr w.pv₁ w.pv₂ P w.he ha hb hd (s := t) ht
  rw [h (show -(4*m^2) < x by nlinarith), h (show -(4*m^2) < y by nlinarith)]
  ring

theorem ends (w : Config P Φ rep m) (hS : 0 < S) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧
      (∀ a b, 0 < a → a ≤ b → b ≤ 1 →
       ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
        ‖qPair Φ rep P.e a b x - qPair Φ rep P.e a b y‖ ≤ L*b^(1/4 : ℝ)*|x-y|) ∧
      (∀ a b, 1 ≤ a → a ≤ b →
       ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
        ‖qPair Φ rep P.e a b x - qPair Φ rep P.e a b y‖ ≤ H*(a⁻¹)^(1/2 : ℝ)*|x-y|) := by
  obtain ⟨L,H,hL,hH,hlo,hhi⟩ := shells w hS
  have hg : ∀ p : ℝ, 0 < p → 0 < 1 - (2:ℝ)^(-p) := fun p hp =>
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp))
  refine ⟨L/(1-(2:ℝ)^(-(1/4:ℝ))), H/(1-(2:ℝ)^(-(1/2:ℝ))),
    div_nonneg hL (hg _ (by norm_num)).le, div_nonneg hH (hg _ (by norm_num)).le, ?_, ?_⟩
  · intro a b ha hab hb x hx y hy
    let Q := fun l r => qPair Φ rep P.e l r x - qPair Φ rep P.e l r y
    have ht := norm_le_of_comparable_rpow (Q := Q) (r₀ := 1) (p := 1/4)
      (mul_nonneg hL (abs_nonneg (x-y))) (by norm_num)
      (fun i j k hi hij hjk _ => joinQ w hx.1 hy.1 hi (hi.trans_le hij)
        (hi.trans_le (hij.trans hjk)))
      (fun i j hi hij h2 hj =>
        (hlo i j hi hij h2 hj x hx y hy).trans_eq (by ring)) a b ha hab hb
    exact ht.trans_eq (by ring)
  · intro a b ha hab x hx y hy
    let Q := fun l r : ℝ => qPair Φ rep P.e r⁻¹ l⁻¹ x - qPair Φ rep P.e r⁻¹ l⁻¹ y
    have ha0 := one_pos.trans_le ha
    have hb0 := ha0.trans_le hab
    have ht := norm_le_of_comparable_rpow (Q := Q) (r₀ := 1) (p := 1/2)
      (mul_nonneg hH (abs_nonneg (x-y))) (by norm_num)
      (fun i j k hi hij hjk _ =>
        (joinQ w hx.1 hy.1 (inv_pos.mpr (hi.trans_le (hij.trans hjk)))
          (inv_pos.mpr (hi.trans_le hij)) (inv_pos.mpr hi)).trans (add_comm _ _))
      (fun i j hi hij h2 hj => by
        have hj0 := hi.trans_le hij
        have h2' : i⁻¹ ≤ 2*j⁻¹ := by
          rw [show (2:ℝ)*j⁻¹ = (j/2)⁻¹ by field_simp]
          exact inv_anti₀ (by positivity) (by linarith)
        refine (hhi j⁻¹ i⁻¹ ((one_le_inv₀ hj0).2 hj) (inv_anti₀ hi hij) h2' x hx y hy).trans_eq ?_
        rw [inv_inv]
        ring)
      b⁻¹ a⁻¹ (inv_pos.mpr hb0) (inv_anti₀ ha0 hab) (inv_le_one_of_one_le₀ ha)
    simp only [Q, inv_inv] at ht
    exact ht.trans_eq (by ring)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end
