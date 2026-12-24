/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary properties of the parametric data of f3j

Positivity of the two Symanzik polynomials and of the blocks, the block forms `U = V W T` and
`F / U = α₃ (1 - Z) + α₄ (1 - Y Z) + α₅ (1 - X Y Z)`, homogeneity, measurability in the
parameters and continuity in the dimension.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

variable {α : Fin 6 → ℝ}

/-! ### Positivity -/

theorem jV_pos (h : ∀ i, 0 < α i) : 0 < jV α := add_pos (h 2) (h 5)

theorem jW_pos (h : ∀ i, 0 < α i) : 0 < jW α := by
  have := jV_pos h; have := h 1; have := h 2; have := h 4; have := h 5
  unfold jW; positivity

theorem jT_pos (h : ∀ i, 0 < α i) : 0 < jT α := by
  have := jV_pos h; have := jW_pos h
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  unfold jT; positivity

theorem jU_pos (h : ∀ i, 0 < α i) : 0 < jU α := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  unfold jU; positivity

theorem jF_pos (h : ∀ i, 0 < α i) : 0 < jF α := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  unfold jF; positivity

theorem jX_mem (h : ∀ i, 0 < α i) : jX α ∈ Set.Ioo 0 1 := by
  have h2 := h 2; have h5 := h 5; have hV := jV_pos h
  refine ⟨div_pos h2 hV, (div_lt_one hV).2 ?_⟩
  unfold jV; linarith

theorem jY_mem (h : ∀ i, 0 < α i) : jY α ∈ Set.Ioo 0 1 := by
  have h1 := h 1; have h4 := h 4; have hW := jW_pos h
  have hp : 0 < α 2 * α 5 / jV α := div_pos (mul_pos (h 2) (h 5)) (jV_pos h)
  refine ⟨div_pos h1 hW, (div_lt_one hW).2 ?_⟩
  unfold jW; linarith

theorem jZ_mem (h : ∀ i, 0 < α i) : jZ α ∈ Set.Ioo 0 1 := by
  have h0 := h 0; have h1 := h 1; have h3 := h 3; have h4 := h 4; have hT := jT_pos h
  have hp : 0 < α 2 * α 5 / jV α := div_pos (mul_pos (h 2) (h 5)) (jV_pos h)
  have hq : 0 < α 1 * (α 4 + α 2 * α 5 / jV α) / jW α :=
    div_pos (mul_pos h1 (add_pos h4 hp)) (jW_pos h)
  refine ⟨div_pos h0 hT, (div_lt_one hT).2 ?_⟩
  unfold jT; linarith

/-! ### Block forms -/

/-- `V W` as a polynomial. -/
theorem jV_mul_jW (hV : jV α ≠ 0) :
    jV α * jW α = (α 1 + α 4) * (α 2 + α 5) + α 2 * α 5 := by
  have hV' : α 2 + α 5 ≠ 0 := hV
  unfold jW jV; field_simp

/-- **The first Symanzik polynomial is the product of the three blocks.** -/
theorem jU_eq_blocks (hV : jV α ≠ 0) (hW : jW α ≠ 0) : jU α = jV α * jW α * jT α := by
  have h1 := jV_mul_jW hV
  have h2 : jV α * jW α * jT α = jV α * jW α * (α 0 + α 3) +
      α 1 * (α 4 * jV α + α 2 * α 5) := by
    unfold jT; field_simp
  rw [h2, h1]; unfold jU jV; ring

theorem jZ_eq (hV : jV α ≠ 0) (hW : jW α ≠ 0) : jZ α = α 0 * (jV α * jW α) / jU α := by
  rcases eq_or_ne (jT α) 0 with h | h
  · rw [jU_eq_blocks hV hW, jZ, h]; simp
  · rw [jU_eq_blocks hV hW, jZ]; field_simp

theorem jYZ_eq (hV : jV α ≠ 0) (hW : jW α ≠ 0) :
    jY α * jZ α = α 0 * α 1 * jV α / jU α := by
  rw [jZ_eq hV hW, jY]; field_simp

theorem jXYZ_eq (hV : jV α ≠ 0) (hW : jW α ≠ 0) :
    jX α * jY α * jZ α = α 0 * α 1 * α 2 / jU α := by
  rw [mul_assoc, jYZ_eq hV hW, jX]; field_simp

/-- **The exponent in block coordinates.** -/
theorem jF_div_jU (h : ∀ i, 0 < α i) : jF α / jU α =
    α 3 * (1 - jZ α) + α 4 * (1 - jY α * jZ α) + α 5 * (1 - jX α * jY α * jZ α) := by
  have hV := (jV_pos h).ne'; have hW := (jW_pos h).ne'; have hU := (jU_pos h).ne'
  rw [jXYZ_eq hV hW, jYZ_eq hV hW, jZ_eq hV hW, jV_mul_jW hV]
  field_simp
  unfold jF jU jV; ring

/-! ### Homogeneity -/

theorem jU_smul (t : ℝ) (α : Fin 6 → ℝ) : jU (t • α) = t ^ 3 * jU α := by
  simp only [jU, Pi.smul_apply, smul_eq_mul]; ring

theorem jF_smul (t : ℝ) (α : Fin 6 → ℝ) : jF (t • α) = t ^ 4 * jF α := by
  simp only [jF, Pi.smul_apply, smul_eq_mul]; ring

theorem jV_smul (t : ℝ) (α : Fin 6 → ℝ) : jV (t • α) = t * jV α := by
  simp only [jV, Pi.smul_apply, smul_eq_mul]; ring

theorem jW_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 6 → ℝ) : jW (t • α) = t * jW α := by
  have e : t * α 2 * (t * α 5) / (t * jV α) = t * (α 2 * α 5 / jV α) := by
    rw [show t * α 2 * (t * α 5) = t * (t * (α 2 * α 5)) by ring, mul_div_mul_left _ _ ht,
      mul_div_assoc]
  simp only [jW, jV_smul, Pi.smul_apply, smul_eq_mul, e]; ring

theorem jT_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 6 → ℝ) : jT (t • α) = t * jT α := by
  have e : t * α 2 * (t * α 5) / (t * jV α) = t * (α 2 * α 5 / jV α) := by
    rw [show t * α 2 * (t * α 5) = t * (t * (α 2 * α 5)) by ring, mul_div_mul_left _ _ ht,
      mul_div_assoc]
  have e' : t * α 1 * (t * α 4 + t * (α 2 * α 5 / jV α)) / (t * jW α) =
      t * (α 1 * (α 4 + α 2 * α 5 / jV α) / jW α) := by
    rw [show t * α 1 * (t * α 4 + t * (α 2 * α 5 / jV α)) =
      t * (t * (α 1 * (α 4 + α 2 * α 5 / jV α))) by ring, mul_div_mul_left _ _ ht, mul_div_assoc]
  simp only [jT, jV_smul, jW_smul ht, Pi.smul_apply, smul_eq_mul, e, e']; ring

theorem jX_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 6 → ℝ) : jX (t • α) = jX α := by
  simp only [jX, jV_smul, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

theorem jY_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 6 → ℝ) : jY (t • α) = jY α := by
  simp only [jY, jW_smul ht, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

theorem jZ_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 6 → ℝ) : jZ (t • α) = jZ α := by
  simp only [jZ, jT_smul ht, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

/-- One block of the closed form, with its denominator. -/
@[expose] noncomputable def jPiece (d : ℂ) (α : Fin 6 → ℝ) (b : (ℕ × ℕ × ℕ) × List JRow) : ℂ :=
  jRows d (jX α) (jY α) (jZ α) b.2 /
    ((jV α : ℂ) ^ b.1.1 * (jW α : ℂ) ^ b.1.2.1 * (jT α : ℂ) ^ b.1.2.2)

theorem jMean_eq (d : ℂ) (α : Fin 6 → ℝ) :
    jMean d α = -(d - 1) * (d - 2) * (jTable.map (jPiece d α)).sum := rfl

/-- Each block of the mean is homogeneous of degree `-(i + j + k)`. -/
theorem jPiece_smul {t : ℝ} (ht : t ≠ 0) (d : ℂ) (α : Fin 6 → ℝ) (b : (ℕ × ℕ × ℕ) × List JRow) :
    jPiece d (t • α) b = ((t : ℂ) ^ (b.1.1 + b.1.2.1 + b.1.2.2))⁻¹ * jPiece d α b := by
  simp only [jPiece, jX_smul ht, jY_smul ht, jZ_smul ht, jV_smul, jW_smul ht, jT_smul ht,
    Complex.ofReal_mul, mul_pow, pow_add, div_eq_mul_inv, mul_inv]
  ring

/-! ### Measurability in the parameters -/

theorem measurable_jU : Measurable jU := by unfold jU; fun_prop

theorem measurable_jF : Measurable jF := by unfold jF; fun_prop

theorem measurable_jV : Measurable jV := by unfold jV; fun_prop

theorem measurable_jW : Measurable jW := by
  have := measurable_jV
  unfold jW; fun_prop

theorem measurable_jT : Measurable jT := by
  have := measurable_jV; have := measurable_jW
  unfold jT; fun_prop

theorem measurable_jX : Measurable jX := by
  have := measurable_jV
  unfold jX; fun_prop

theorem measurable_jY : Measurable jY := by
  have := measurable_jW
  unfold jY; fun_prop

theorem measurable_jZ : Measurable jZ := by
  have := measurable_jT
  unfold jZ; fun_prop

private theorem measurable_list_sum' {A ι : Type*} [MeasurableSpace A] (L : List ι)
    (f : ι → A → ℂ) (h : ∀ i, Measurable (f i)) :
    Measurable fun x => (L.map fun i => f i x).sum := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a).add ih

private theorem continuous_list_sum' {ι : Type*} (L : List ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, Continuous (f i)) : Continuous fun x => (L.map fun i => f i x).sum := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a).add ih

/-- Block polynomials at measurable block coordinates are measurable. -/
theorem measurable_jRows {A : Type*} [MeasurableSpace A] (d : ℂ) (L : List JRow) {X Y Z : A → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable fun a => jRows d (X a) (Y a) (Z a) L :=
  measurable_list_sum' L _ fun _ => by fun_prop

theorem measurable_jPiece (d : ℂ) (b : (ℕ × ℕ × ℕ) × List JRow) :
    Measurable fun α => jPiece d α b := by
  have := measurable_jRows d b.2 measurable_jX measurable_jY measurable_jZ
  have := measurable_jV; have := measurable_jW; have := measurable_jT
  unfold jPiece; fun_prop

theorem measurable_jMean (d : ℂ) : Measurable (jMean d) :=
  (measurable_list_sum' jTable _ fun b => measurable_jPiece d b).const_mul _

theorem measurable_jBare (d : ℂ) : Measurable (jBare d) := by
  have := measurable_jU; have := measurable_jF; have := measurable_jMean d
  unfold jBare; fun_prop

/-! ### Continuity in the dimension -/

theorem continuous_polyEval : ∀ p : Poly, Continuous fun d : ℂ => Poly.eval d p
  | [] => by simpa only [Poly.eval_nil] using continuous_const
  | a :: p => by
    have := continuous_polyEval p
    simp only [Poly.eval_cons]; fun_prop

theorem continuous_jRows (X Y Z : ℝ) (L : List JRow) : Continuous fun d => jRows d X Y Z L :=
  continuous_list_sum' L _ fun r => (continuous_polyEval r.2.2.2).mul continuous_const

theorem continuous_jPiece (α : Fin 6 → ℝ) (b : (ℕ × ℕ × ℕ) × List JRow) :
    Continuous fun d => jPiece d α b := (continuous_jRows _ _ _ _).div_const _

/-- The mean is continuous (a polynomial) in the dimension, at every parameter point. -/
theorem continuous_jMean (α : Fin 6 → ℝ) : Continuous fun d => jMean d α := by
  have := continuous_list_sum' jTable (fun b d => jPiece d α b) fun b => continuous_jPiece α b
  change Continuous fun d : ℂ => -(d - 1) * (d - 2) * (jTable.map (jPiece d α)).sum
  fun_prop

/-- The unsubtracted density is continuous in the dimension where `U ≠ 0`. -/
theorem continuous_jBare (hU : jU α ≠ 0) : Continuous fun d => jBare d α := by
  have := continuous_jMean α
  have hc : Continuous fun d : ℂ => (jU α : ℂ) ^ (-d / 2) :=
    (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow (Or.inl (by exact_mod_cast hU))
  unfold jBare; fun_prop

end QED.ThreeLoopE.SetEF3j
