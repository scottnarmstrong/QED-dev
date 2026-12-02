/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8I3Sector
public import QED.ThreeLoopD.SetDMastersI3Val8Wire

/-!
# The polynomial on the six-line I₃ face

The two labels in `QED/ThreeLoopD/SetDCertI3Target0.lean` have the same
positive coordinates. In order, the retained polynomials describe the two
photon lines, the two outside electron lines and the two bubble lines.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

/-- Embedding of the six active coordinates of the I₃ integrals. -/
def i3ActiveEmb : Fin 6 ↪ Fin 9 where
  toFun i := ⟨i3ActiveCoordinates.getD i 0, by
    have H : ∀ j : Fin 6, i3ActiveCoordinates.getD j.val 0 < 9 := by decide +kernel
    exact H i⟩
  inj' := by
    have H : ∀ i j : Fin 6,
        i3ActiveCoordinates.getD i.val 0 = i3ActiveCoordinates.getD j.val 0 → i = j := by
      decide +kernel
    exact fun i j h => H i j (congrArg Fin.val h)

theorem i3ActiveEmb_ne_last (i : Fin 6) : i3ActiveEmb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem i3ActiveEmb_range (j : Fin 9) :
    j ∉ Set.range i3ActiveEmb ↔ j = 1 ∨ j = 5 ∨ j = 8 := by
  fin_cases j <;> decide +kernel

theorem i3ActiveEmb_label (j : Fin 9) :
    j ∈ Set.range i3ActiveEmb ↔ 0 < toVec 9 SetDCertI3.sdM3.1 j := by
  fin_cases j <;> decide +kernel

theorem i3ActiveEmb_label_dotted (j : Fin 9) :
    j ∈ Set.range i3ActiveEmb ↔ 0 < toVec 9 SetDCertI3.sdTarget_0.head!.1 j := by
  fin_cases j <;> decide +kernel

theorem i3UndottedLabel_active (i : Fin 6) :
    toVec 9 SetDCertI3.sdM3.1 (i3ActiveEmb i) = 1 := by
  fin_cases i <;> decide +kernel

private theorem i3Mono_zeroExtend (a : List ℕ) (x : Fin 6 → ℝ) :
    mono a (mellinZeroExtend i3ActiveEmb x) =
      if a.getD 1 0 = 0 ∧ a.getD 5 0 = 0 ∧ a.getD 8 0 = 0 then
        mono (i3ActiveCoordinates.map fun i => a.getD i 0) x else 0 := by
  unfold mono
  rw [prod_pow_mellinZeroExtend]
  have h : (∀ j : Fin 9, j ∉ Set.range i3ActiveEmb → a.getD j 0 = 0) ↔
      a.getD 1 0 = 0 ∧ a.getD 5 0 = 0 ∧ a.getD 8 0 = 0 := by
    simp only [i3ActiveEmb_range]
    refine ⟨fun h => ⟨h 1 (Or.inl rfl), h 5 (Or.inr (Or.inl rfl)),
      h 8 (Or.inr (Or.inr rfl))⟩, ?_⟩
    rintro ⟨h1, h5, h8⟩ j (rfl | rfl | rfl)
    exacts [h1, h5, h8]
  rw [if_congr h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (i3ActiveCoordinates.map fun j => a.getD j 0).getD i 0 =
        a.getD (i3ActiveEmb i) 0 := by
      fin_cases i <;> rfl
    rw [e]
  · rfl

private theorem i3Restrict_eval (P : NPoly) (x : Fin 6 → ℝ) :
    NPoly.eval ((P.filter fun t => t.1.getD 1 0 == 0 && t.1.getD 5 0 == 0 && t.1.getD 8 0 == 0).map
      fun t => (i3ActiveCoordinates.map fun i => t.1.getD i 0, t.2)) x =
        P.eval (mellinZeroExtend i3ActiveEmb x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    have h : (t.1.getD 1 0 == 0 && t.1.getD 5 0 == 0 && t.1.getD 8 0 == 0) = true ↔
        t.1.getD 1 0 = 0 ∧ t.1.getD 5 0 = 0 ∧ t.1.getD 8 0 = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]
    by_cases hz : t.1.getD 1 0 = 0 ∧ t.1.getD 5 0 = 0 ∧ t.1.getD 8 0 = 0
    · simp only [List.filter_cons, h.mpr hz, ite_true, NPoly.eval, List.map_cons,
        List.sum_cons, i3Mono_zeroExtend] at ih ⊢
      rw [ih, ite_eq_left hz]
    · have h' := mt h.mp hz
      simp only [List.filter_cons, h', NPoly.eval, List.map_cons,
        List.sum_cons, i3Mono_zeroExtend] at ih ⊢
      rw [ite_eq_right hz, mul_zero, zero_add]
      exact ih

/-- The active polynomial evaluates to the full polynomial on the six-line face. -/
theorem i3ActivePoly_eval (x : Fin 6 → ℝ) :
    i3ActivePoly.eval x = lpPoly.eval (mellinZeroExtend i3ActiveEmb x) := by
  rw [lpPoly_eq_lit]
  exact i3Restrict_eval _ _

theorem i3ActivePoly_pos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) :
    0 < i3ActivePoly.eval x := by
  exact NPoly.eval_pos_of_mem (t := ([0, 0, 0, 1, 1, 1], 1))
    (by decide +kernel) (by decide) hx

end QED.ThreeLoopD
