/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8I2Sector
public import QED.ThreeLoopD.SetDMastersI3Val8Wire

public import QED.ThreeLoopD.SetDMastersD8I2Family

/-!
# The polynomial of the active I₂ label

The restriction of `QED/DimReg/ThreeLoopPoly.lean` is the sum of the
two homogeneous polynomials of `QED/ThreeLoopD/SetDMastersD8I2Family.lean`.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

/-- Embedding of the six active coordinates of the I₂ integral. -/
def d8I2ActiveEmb : Fin 6 ↪ Fin 9 where
  toFun i := ⟨d8I2Coordinates.getD i 0, by
    have H : ∀ j : Fin 6, d8I2Coordinates.getD j.val 0 < 9 := by decide +kernel
    exact H i⟩
  inj' := by
    have H : ∀ i j : Fin 6,
        d8I2Coordinates.getD i.val 0 = d8I2Coordinates.getD j.val 0 → i = j := by
      decide +kernel
    exact fun i j h => H i j (congrArg Fin.val h)

theorem d8I2ActiveEmb_ne_last (i : Fin 6) : d8I2ActiveEmb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem d8I2ActiveEmb_range (j : Fin 9) :
    j ∉ Set.range d8I2ActiveEmb ↔ j = 0 ∨ j = 4 ∨ j = 8 := by
  fin_cases j <;> decide +kernel

theorem d8I2ActiveEmb_label (j : Fin 9) :
    j ∈ Set.range d8I2ActiveEmb ↔ 0 < toVec 9 SetDCertFull.sdM2.1 j := by
  fin_cases j <;> decide +kernel

theorem d8I2Label_active (i : Fin 6) :
    toVec 9 SetDCertFull.sdM2.1 (d8I2ActiveEmb i) = 1 := by
  fin_cases i <;> decide +kernel

private theorem d8I2Mono_zeroExtend (a : List ℕ) (x : Fin 6 → ℝ) :
    mono a (mellinZeroExtend d8I2ActiveEmb x) =
      if a.getD 0 0 = 0 ∧ a.getD 4 0 = 0 ∧ a.getD 8 0 = 0 then
        mono (d8I2Coordinates.map fun i => a.getD i 0) x else 0 := by
  unfold mono
  rw [prod_pow_mellinZeroExtend]
  have h : (∀ j : Fin 9, j ∉ Set.range d8I2ActiveEmb → a.getD j 0 = 0) ↔
      a.getD 0 0 = 0 ∧ a.getD 4 0 = 0 ∧ a.getD 8 0 = 0 := by
    simp only [d8I2ActiveEmb_range]
    refine ⟨fun h => ⟨h 0 (Or.inl rfl), h 4 (Or.inr (Or.inl rfl)),
      h 8 (Or.inr (Or.inr rfl))⟩, ?_⟩
    rintro ⟨h1, h5, h8⟩ j (rfl | rfl | rfl)
    exacts [h1, h5, h8]
  rw [if_congr h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (d8I2Coordinates.map fun j => a.getD j 0).getD i 0 =
        a.getD (d8I2ActiveEmb i) 0 := by
      fin_cases i <;> rfl
    rw [e]
  · rfl

private theorem d8I2Restrict_eval (P : NPoly) (x : Fin 6 → ℝ) :
    NPoly.eval ((P.filter fun t => t.1.getD 0 0 == 0 && t.1.getD 4 0 == 0 && t.1.getD 8 0 == 0).map
      fun t => (d8I2Coordinates.map fun i => t.1.getD i 0, t.2)) x =
        P.eval (mellinZeroExtend d8I2ActiveEmb x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    have h : (t.1.getD 0 0 == 0 && t.1.getD 4 0 == 0 && t.1.getD 8 0 == 0) = true ↔
        t.1.getD 0 0 = 0 ∧ t.1.getD 4 0 = 0 ∧ t.1.getD 8 0 = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]
    by_cases hz : t.1.getD 0 0 = 0 ∧ t.1.getD 4 0 = 0 ∧ t.1.getD 8 0 = 0
    · simp only [List.filter_cons, h.mpr hz, ite_true, NPoly.eval, List.map_cons,
        List.sum_cons, d8I2Mono_zeroExtend] at ih ⊢
      rw [ih, ite_eq_left hz]
    · have h' := mt h.mp hz
      simp only [List.filter_cons, h', NPoly.eval, List.map_cons,
        List.sum_cons, d8I2Mono_zeroExtend] at ih ⊢
      rw [ite_eq_right hz, mul_zero, zero_add]
      exact ih

/-- The active polynomial evaluates to the full polynomial on the six-line face. -/
theorem d8I2Poly_eval (x : Fin 6 → ℝ) :
    d8I2Poly.eval x = lpPoly.eval (mellinZeroExtend d8I2ActiveEmb x) := by
  rw [lpPoly_eq_lit]
  exact d8I2Restrict_eval _ _

theorem d8I2Poly_pos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) :
    0 < d8I2Poly.eval x := by
  exact NPoly.eval_pos_of_mem (t := ([1, 1, 0, 0, 0, 1], 1))
    (by decide +kernel) (by decide) hx

/-- The projective family evaluates to the restricted Lee–Pomeransky polynomial. -/
theorem d8I2Family_lpPoly_eq :
    d8I2Family.lpPoly = fun x => d8I2Poly.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, d8I2Family_evalU, d8I2Family_evalF, d8I2Family_evalU]
  have h : d8I2Poly =
      [([1,1,0,0,0,1],1), ([1,2,0,0,0,1],1), ([2,1,0,0,0,1],1), ([1,1,0,0,0,2],1),
        ([1,1,1,0,0,0],1), ([1,2,1,0,0,0],1), ([2,1,1,0,0,0],1), ([0,1,1,0,0,1],1),
        ([0,2,1,0,0,1],1), ([1,1,1,0,0,1],2), ([0,1,1,0,0,2],1), ([1,1,2,0,0,0],1),
        ([0,1,2,0,0,1],1), ([1,1,0,0,1,0],1), ([1,2,0,0,1,0],1), ([2,1,0,0,1,0],1),
        ([1,0,0,0,1,1],1), ([1,1,0,0,1,1],2), ([2,0,0,0,1,1],1), ([1,0,0,0,1,2],1),
        ([0,1,1,0,1,0],1), ([0,2,1,0,1,0],1), ([1,0,1,0,1,0],1), ([1,1,1,0,1,0],2),
        ([2,0,1,0,1,0],1), ([0,0,1,0,1,1],1), ([0,1,1,0,1,1],2), ([1,0,1,0,1,1],2),
        ([0,0,1,0,1,2],1), ([0,1,2,0,1,0],1), ([1,0,2,0,1,0],1), ([0,0,2,0,1,1],1),
        ([0,1,0,1,0,1],1), ([0,2,0,1,0,1],1), ([1,0,0,1,0,1],1), ([1,1,0,1,0,1],2),
        ([2,0,0,1,0,1],1), ([0,1,0,1,0,2],1), ([1,0,0,1,0,2],1), ([0,1,1,1,0,0],1),
        ([0,2,1,1,0,0],1), ([1,0,1,1,0,0],1), ([1,1,1,1,0,0],2), ([2,0,1,1,0,0],1),
        ([0,0,1,1,0,1],1), ([0,1,1,1,0,1],2), ([1,0,1,1,0,1],2), ([0,0,1,1,0,2],1),
        ([0,1,2,1,0,0],1), ([1,0,2,1,0,0],1), ([0,0,2,1,0,1],1), ([0,1,0,1,1,0],1),
        ([0,2,0,1,1,0],1), ([1,0,0,1,1,0],1), ([1,1,0,1,1,0],2), ([2,0,0,1,1,0],1),
        ([0,0,0,1,1,1],1), ([0,1,0,1,1,1],2), ([1,0,0,1,1,1],2), ([0,0,0,1,1,2],1)] := by
    decide +kernel
  rw [h]
  simp only [NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_succ]
  norm_num
  ring

end QED.ThreeLoopD
