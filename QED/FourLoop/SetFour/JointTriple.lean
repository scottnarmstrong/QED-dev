/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.JointContour

/-!
# Lines at rest whose momenta depend on each other

The bound `restBound` contains one factor `restSize` for every open line, and a square root more for
every line on which the transfer acts. The momenta of the open lines need not be independent. Then
the product is bounded by a sum over triples of independent lines with the power `9/4`:

* `triangular`, `independent`: a decidable condition on three rows, in the given loop momenta or
  after the change of variables `turn`;
* `integrable_triple`: the majorant of the integrand with the factors of three such lines;
* `three_of_four`, `double_line`, `double_of_two`: the inequalities between the products;
* `integrable_open`: the integrability of the bound.
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.ChainProof.SetECtProj
open QED.FourLoop.OpenPhoton (restSize one_le_restSize restSize_pos measurable_restSize
  integrable_rows)

namespace QED.FourLoop.Ring

/-! ### Three independent rows -/

/-- Each row has a momentum with the coefficient `1` or `-1` which is absent in the rows before. -/
def triangular {n : ℕ} (r : Fin 3 → Fin n → ℤ) : Prop :=
  ∃ x y z, (r 0 x = 1 ∨ r 0 x = -1) ∧ (r 1 y = 1 ∨ r 1 y = -1) ∧ (r 2 z = 1 ∨ r 2 z = -1) ∧
    r 0 y = 0 ∧ r 0 z = 0 ∧ r 1 z = 0

instance {n : ℕ} (r : Fin 3 → Fin n → ℤ) : Decidable (triangular r) := by
  unfold triangular
  infer_instance

/-- The row in the loop momenta `x` with `ℓ 0 = -x 0 - x 1`. -/
def turnRow {n : ℕ} (r : Fin (n + 2) → ℤ) : Fin (n + 2) → ℤ := fun s =>
  if s = 0 then -r 0 else if s = 1 then r 1 - r 0 else r s

/-- Three rows which are triangular in some order, in the given loop momenta or after the change
`turn`. -/
def independent {n : ℕ} (r : Fin 3 → Fin (n + 2) → ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), triangular (fun j => r (σ j)) ∨ triangular fun j => turnRow (r (σ j))

instance {n : ℕ} (r : Fin 3 → Fin (n + 2) → ℤ) : Decidable (independent r) := by
  unfold independent
  infer_instance

/-- The change of the loop momentum `ℓ 0 = -x 0 - x 1`. -/
noncomputable def turn (n : ℕ) :
    (Fin (n + 2) → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → Fin 4 → ℝ) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x => Function.update x 0 (-x 0 - x 1)
      map_add' := fun x y => by
        funext s
        by_cases h : s = 0
        · subst h
          simp only [Function.update_self, Pi.add_apply]
          abel
        · simp [Function.update_of_ne h]
      map_smul' := fun c x => by
        funext s
        by_cases h : s = 0
        · subst h
          simp only [Function.update_self, Pi.smul_apply, RingHom.id_apply, smul_sub, smul_neg]
        · simp [Function.update_of_ne h] }
    (fun x => by
      funext s
      by_cases h : s = 0
      · subst h
        simp
      · simp [Function.update_of_ne h])

theorem rowv_turn {n : ℕ} (r : Fin (n + 2) → ℤ) (x : Fin (n + 2) → Fin 4 → ℝ) :
    rowv r (turn n x) = rowv (turnRow r) x := by
  have h0 : turn n x 0 = -x 0 - x 1 := by simp [turn, LinearEquiv.ofInvolutive]
  have h1 (s : Fin (n + 1)) : turn n x s.succ = x s.succ := by
    simp [turn, LinearEquiv.ofInvolutive]
  have h2 (s : Fin n) : (s.succ.succ : Fin (n + 2)) ≠ 1 := by
    simp [Fin.ext_iff]
  have h3 : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
  simp only [rowv, Fin.sum_univ_succ, h0, h1, turnRow, ite_true, Fin.succ_ne_zero, ite_false, h2,
    h3, Int.cast_neg, Int.cast_sub]
  module

/-- A linear change of variables does not change integrability. -/
theorem integrable_of_comp {n : ℕ} (A : (Fin n → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin n → Fin 4 → ℝ))
    {g : (Fin n → Fin 4 → ℝ) → ℝ} (h : Integrable fun x => g (A x)) : Integrable g := by
  set A' := A.toContinuousLinearEquiv
  have hA : (volume.map A').IsAddHaarMeasure := A'.isAddHaarMeasure_map volume
  have h1 := (integrable_map_equiv A'.toHomeomorph.toMeasurableEquiv g).2 h
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure (Fin n → Fin 4 → ℝ)) (volume.map A')]
  exact h1.smul_measure_nnreal

section

variable {ι : Type*} [Fintype ι]

theorem measurable_restSize_row {L : ℕ} (r : Fin L → ℤ) :
    Measurable fun ℓ : Fin L → Fin 4 → ℝ => restSize (rowv r ℓ) :=
  measurable_restSize.comp (continuous_rowv r).measurable

/-- **Three independent lines at rest** next to the majorant of the integrand. -/
theorem integrable_triple {n : ℕ} (S : ProjLines (n + 2) ι) (d : ι → ℕ)
    (hI : Integrable (S.maj d (E := Fin 4 → ℝ))) {r : Fin 3 → Fin (n + 2) → ℤ}
    (hr : independent r) :
    Integrable fun ℓ => S.maj d ℓ * ∏ j, restSize (rowv (r j) ℓ) ^ (9 / 4 : ℝ) := by
  have key (S : ProjLines (n + 2) ι) (hI : Integrable (S.maj d (E := Fin 4 → ℝ)))
      {r : Fin 3 → Fin (n + 2) → ℤ} (hr : triangular r) :
      Integrable fun ℓ => S.maj d ℓ * ∏ j, restSize (rowv (r j) ℓ) ^ (9 / 4 : ℝ) := by
    obtain ⟨x, y, z, hx, hy, hz, h1, h2, h3⟩ := hr
    refine integrable_rows (measurable_maj S d) (ProjLines.maj_nonneg d) hI (fun s => ?_)
      r ![x, y, z] (fun j => ?_) h1 h2 h3
    · obtain ⟨C, -, h⟩ := majorant_step S d s
      exact ⟨C, h⟩
    · fin_cases j
      exacts [hx, hy, hz]
  obtain ⟨σ, hr⟩ := hr
  have hσ (ℓ : Fin (n + 2) → Fin 4 → ℝ) := Equiv.prod_comp σ
    fun j => restSize (rowv (r j) ℓ) ^ (9 / 4 : ℝ)
  simp only [← hσ]
  rcases hr with hr | hr
  · exact key S hI hr
  · let S' : ProjLines (n + 2) ι := { S with row := fun i => turnRow (S.row i) }
    have e (x : Fin (n + 2) → Fin 4 → ℝ) : S.maj d (turn n x) = S'.maj d x := by
      simp only [ProjLines.maj, rowv_turn, S']
    have hI' : Integrable (S'.maj d (E := Fin 4 → ℝ)) := by
      refine integrable_of_comp (turn n) (hI.congr (.of_forall fun x => ?_))
      change _ = S'.maj d (turn n x)
      rw [← e]
      congr 1
      exact ((turn n).left_inv x).symm
    refine integrable_of_comp (turn n) ((key S' hI' hr).congr (.of_forall fun x => ?_))
    simp only [e, rowv_turn]

/-! ### The inequalities -/

/-- The fourth root. -/
theorem exists_fourth {x : ℝ} (hx : 1 ≤ x) :
    ∃ a, 1 ≤ a ∧ x = a ^ 4 ∧ √x = a ^ 2 ∧ x ^ (9 / 4 : ℝ) = a ^ 9 := by
  have h0 : 0 ≤ x := by linarith
  refine ⟨x ^ (1 / 4 : ℝ), Real.one_le_rpow hx (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num

theorem three_of_four {f x y z : ℝ} (hf : 1 ≤ f) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    f * x * y * z * (1 + √x) ≤ 2 * (f ^ (9 / 4 : ℝ) * x ^ (9 / 4 : ℝ) * y ^ (9 / 4 : ℝ) +
      f ^ (9 / 4 : ℝ) * x ^ (9 / 4 : ℝ) * z ^ (9 / 4 : ℝ) +
        f ^ (9 / 4 : ℝ) * y ^ (9 / 4 : ℝ) * z ^ (9 / 4 : ℝ)) := by
  obtain ⟨f, f1, rfl, -, ef⟩ := exists_fourth hf
  obtain ⟨x, x1, rfl, sx, ex⟩ := exists_fourth hx
  obtain ⟨y, y1, rfl, -, ey⟩ := exists_fourth hy
  obtain ⟨z, z1, rfl, -, ez⟩ := exists_fourth hz
  rw [ef, ex, ey, ez, sx]
  have f0 : 0 < f := by linarith
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have z0 : 0 < z := by linarith
  have key : x ^ 6 * y ^ 4 * z ^ 4 ≤ x ^ 9 * y ^ 9 + x ^ 9 * z ^ 9 + y ^ 9 * z ^ 9 := by
    have pa : 0 ≤ x ^ 9 * y ^ 9 := by positivity
    have pb : 0 ≤ x ^ 9 * z ^ 9 := by positivity
    have pc : 0 ≤ y ^ 9 * z ^ 9 := by positivity
    have c1 (u v w : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 0 < w) (h1 : w ≤ u) (h2 : w ≤ v) :
        u ^ 6 * v ^ 4 * w ^ 4 ≤ u ^ 9 * v ^ 9 := by
      have u0 : 0 < u := by linarith
      have v0 : 0 < v := by linarith
      calc u ^ 6 * v ^ 4 * w ^ 4 = u ^ 6 * v ^ 4 * (w ^ 2 * w ^ 2) := by ring
        _ ≤ u ^ 6 * v ^ 4 * (u ^ 2 * v ^ 2) := by gcongr
        _ = u ^ 8 * v ^ 6 := by ring
        _ ≤ u ^ 9 * v ^ 9 := by gcongr <;> first | assumption | norm_num
    rcases le_total x y with h | h
    · rcases le_total x z with h' | h'
      · have : x ^ 6 * y ^ 4 * z ^ 4 ≤ y ^ 9 * z ^ 9 := by
          calc x ^ 6 * y ^ 4 * z ^ 4 = x ^ 3 * x ^ 3 * y ^ 4 * z ^ 4 := by ring
            _ ≤ y ^ 3 * z ^ 3 * y ^ 4 * z ^ 4 := by gcongr
            _ = y ^ 7 * z ^ 7 := by ring
            _ ≤ y ^ 9 * z ^ 9 := by gcongr <;> first | assumption | norm_num
        linarith
      · linarith [c1 x y z x1 y1 z0 h' (h'.trans h)]
    · rcases le_total y z with h' | h'
      · have := c1 x z y x1 z1 y0 h h'
        linarith [show x ^ 6 * y ^ 4 * z ^ 4 = x ^ 6 * z ^ 4 * y ^ 4 by ring]
      · linarith [c1 x y z x1 y1 z0 (h'.trans h) h']
  have h1 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
  calc f ^ 4 * x ^ 4 * y ^ 4 * z ^ 4 * (1 + x ^ 2) ≤
        f ^ 4 * x ^ 4 * y ^ 4 * z ^ 4 * (2 * x ^ 2) := by gcongr
    _ = 2 * f ^ 4 * (x ^ 6 * y ^ 4 * z ^ 4) := by ring
    _ ≤ 2 * f ^ 9 * (x ^ 9 * y ^ 9 + x ^ 9 * z ^ 9 + y ^ 9 * z ^ 9) := by
        gcongr <;> first | assumption | norm_num
    _ = _ := by ring

theorem double_line {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x * y * z ≤ x ^ (9 / 4 : ℝ) * y ^ (9 / 4 : ℝ) * z ^ (9 / 4 : ℝ) := by
  obtain ⟨x, x1, rfl, -, ex⟩ := exists_fourth hx
  obtain ⟨y, y1, rfl, -, ey⟩ := exists_fourth hy
  obtain ⟨z, z1, rfl, -, ez⟩ := exists_fourth hz
  rw [ex, ey, ez]
  calc x ^ 4 * x ^ 4 * y ^ 4 * z ^ 4 = x ^ 8 * y ^ 4 * z ^ 4 := by ring
    _ ≤ x ^ 9 * y ^ 9 * z ^ 9 := by gcongr <;> first | assumption | norm_num

/-! ### The integrability of the bound -/

/-- **The integrability of the bound**, from a pointwise bound of the factors of the open lines by
triples of independent lines. -/
theorem integrable_open {n p q : ℕ} (S : ProjLines (n + 2) ι) (d : ι → ℕ)
    (hI : Integrable (S.maj d (E := Fin 4 → ℝ))) (R : Fin p → Fin (n + 2) → ℤ) (ρ : Fin p → Bool)
    (T : Fin q → Fin 3 → Fin (n + 2) → ℤ) (hT : ∀ t, independent (T t)) {C : ℝ}
    (hb : ∀ ℓ : Fin (n + 2) → Fin 4 → ℝ, (∏ j, restSize (rowv (R j) ℓ)) *
      (1 + ∑ j with ρ j = true, √(restSize (rowv (R j) ℓ))) ≤
        C * ∑ t, ∏ k, restSize (rowv (T t k) ℓ) ^ (9 / 4 : ℝ)) :
    Integrable fun ℓ => S.maj d ℓ * (∏ j, restSize (rowv (R j) ℓ)) *
      (1 + ∑ j with ρ j = true, √(restSize (rowv (R j) ℓ))) := by
  have h1 := (integrable_finsetSum Finset.univ fun t _ => integrable_triple S d hI (hT t)).const_mul
    C
  refine h1.mono' ?_ (.of_forall fun ℓ => ?_)
  · refine Measurable.aestronglyMeasurable (((measurable_maj S d).mul
      (Finset.measurable_fun_prod _ fun j _ => measurable_restSize_row _)).mul
        (measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
          (measurable_restSize_row _).sqrt)))
  · have h0 : 0 ≤ S.maj d ℓ := ProjLines.maj_nonneg d ℓ
    have h2 : 0 ≤ ∏ j, restSize (rowv (R j) ℓ) :=
      Finset.prod_nonneg fun j _ => (restSize_pos _).le
    have h3 : 0 ≤ ∑ j with ρ j = true, √(restSize (rowv (R j) ℓ)) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hb ℓ) h0).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring

end

end QED.FourLoop.Ring

end
