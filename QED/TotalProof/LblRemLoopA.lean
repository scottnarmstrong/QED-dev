/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemTab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The first two loop functions

`partLoop_zero : PartLoopBound 0` and `partLoop_one : PartLoopBound 1`. The integrand is
`-16 x z / A² - 16 x y (1 - 2 x) (1 - 2 y) / (A B)`; the majorants keep one inverse denominator,
bounded by `1` at small momenta and by `1 / (2 Q √u)` with `u` one of `x y, x z, y z` otherwise.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-- Square roots of the three Feynman variables. -/
theorem exists_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ √x = a ∧ √y = b ∧ √(1 - x - y) = c ∧ x = a ^ 2 ∧
      y = b ^ 2 ∧ 1 - x - y = c ^ 2 :=
  ⟨√x, √y, √(1 - x - y), Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy, Real.sqrt_pos.2 hz, rfl, rfl, rfl,
    (Real.sq_sqrt hx.le).symm, (Real.sq_sqrt hy.le).symm, (Real.sq_sqrt hz.le).symm⟩

/-- The decay `1 / (2 Q √u √v)` of an inverse denominator. -/
theorem inv_le_half_sqrt {p Q u v : ℝ} (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (h : 1 + Q ^ 2 * (u * v) ≤ p) : p⁻¹ ≤ Q⁻¹ * ((√u * √v)⁻¹ / 2) := by
  refine inv_le_half hQ (mul_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv)) ?_
  rwa [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]

/-- The integrand of the first kind from bounds of the inverse denominators: `α` for one factor of
the first term, `γ` and `β` for the two denominators of the second term. -/
theorem lip_loopP {S S' s₁ s₂ s₃ t₁ t₂ t₃ x y α β γ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y)
    (h1 : Lip 1 S S' (denA s₁ s₃ s₂ x y)⁻¹ (denA t₁ t₃ t₂ x y)⁻¹ 1)
    (hα : Lip 1 S S' (denA s₁ s₃ s₂ x y)⁻¹ (denA t₁ t₃ t₂ x y)⁻¹ α)
    (hγ : Lip 1 S S' (denA s₁ s₃ s₂ x y)⁻¹ (denA t₁ t₃ t₂ x y)⁻¹ γ)
    (hβ : Lip 1 S S' (denB s₃ s₂ x y)⁻¹ (denB t₃ t₂ x y)⁻¹ β) :
    Lip 2 S S' (loopP s₁ s₂ s₃ x y) (loopP t₁ t₂ t₃ x y)
      (16 * (x * (1 - x - y)) * α + 16 * (x * y) * nodeMaj x y * (γ * β)) := by
  have e : ∀ r₁ r₂ r₃ : ℝ, loopP r₁ r₂ r₃ x y =
      -(16 * (x * (1 - x - y))) * ((denA r₁ r₃ r₂ x y)⁻¹ * (denA r₁ r₃ r₂ x y)⁻¹) +
      -(16 * (x * y) * ((1 - 2 * x) * (1 - 2 * y))) *
        ((denA r₁ r₃ r₂ x y)⁻¹ * (denB r₃ r₂ x y)⁻¹) := by
    intro r₁ r₂ r₃
    rw [loopP, div_eq_mul_inv, div_eq_mul_inv, mul_inv, sq, mul_inv]
    ring
  have k1 := (hα.mul h1).const_mul (-(16 * (x * (1 - x - y))))
  have k2 := (hγ.mul hβ).const_mul (-(16 * (x * y) * ((1 - 2 * x) * (1 - 2 * y))))
  have a1 := hα.bound_nonneg
  have a2 := mul_nonneg hγ.bound_nonneg hβ.bound_nonneg
  have k := (k1.add k2).mono (k' := 2) (by norm_num) (by norm_num)
    (j' := 16 * (x * (1 - x - y)) * α +
      16 * (x * y) * nodeMaj x y * (γ * β)) (by
    have n1 : |(-(16 * (x * (1 - x - y))) : ℝ)| = 16 * (x * (1 - x - y)) := by
      rw [abs_neg, abs_of_pos (by positivity)]
    have n2 : |(-(16 * (x * y) * ((1 - 2 * x) * (1 - 2 * y))) : ℝ)| ≤
        16 * (x * y) * nodeMaj x y := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 16 * (x * y))]
      exact mul_le_mul_of_nonneg_left (abs_node_le_nodeMaj x y) (by positivity)
    rw [n1, mul_one]
    gcongr)
  rw [e, e]
  exact k

section bounds

variable {Q₁ Q₂ S S' x y j : ℝ}

/-- The first denominator of `Π₁`, as a function of `S`. -/
theorem lip_A0 (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hj : (1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (y * (1 - x - y)))⁻¹ ≤ j) :
    Lip 1 S S' (denA (Q₁ ^ 2) S (Q₂ ^ 2) x y)⁻¹ (denA (Q₁ ^ 2) S' (Q₂ ^ 2) x y)⁻¹ j :=
  Lip.inv (c := x * (1 - x - y)) hS' hS (by positivity) (by positivity) (by unfold denA; ring)
    (by unfold denA; ring) hj

/-- The second denominator of `Π₁`. -/
theorem lip_B0 (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hj : (1 + Q₂ ^ 2 * (y * (1 - y)))⁻¹ ≤ j) :
    Lip 1 S S' (denB S (Q₂ ^ 2) x y)⁻¹ (denB S' (Q₂ ^ 2) x y)⁻¹ j := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  exact Lip.inv (c := x * (1 - x)) hS' hS (by positivity) (by positivity) (by unfold denB; ring)
    (by unfold denB; ring) hj

/-- The first denominator of `Π₂`. -/
theorem lip_A1 (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hj : (1 + Q₁ ^ 2 * (x * y) + Q₂ ^ 2 * (x * (1 - x - y)))⁻¹ ≤ j) :
    Lip 1 S S' (denA (Q₁ ^ 2) (Q₂ ^ 2) S x y)⁻¹ (denA (Q₁ ^ 2) (Q₂ ^ 2) S' x y)⁻¹ j :=
  Lip.inv (c := y * (1 - x - y)) hS' hS (by positivity) (by positivity) (by unfold denA; ring)
    (by unfold denA; ring) hj

/-- The second denominator of `Π₂`. -/
theorem lip_B1 (hS' : 0 ≤ S') (hS : S' ≤ S) (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y)
    (hj : (1 + Q₂ ^ 2 * (x * (1 - x)))⁻¹ ≤ j) :
    Lip 1 S S' (denB (Q₂ ^ 2) S x y)⁻¹ (denB (Q₂ ^ 2) S' x y)⁻¹ j := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  exact Lip.inv (c := y * (1 - y)) hS' hS (by positivity) (by positivity) (by unfold denB; ring)
    (by unfold denB; ring) hj

end bounds

variable {Q₁ Q₂ : ℝ}

theorem loopBd0_small (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 0 (loopCap 0) := by
  refine loopBd_of_lip h1 h2
    (((((tri_2_0_2.const_mul 16).add (tri_2_2_0.const_mul 16)).sub (tri_4_4_0.const_mul
      64)).sub (tri_4_2_2.const_mul 32)).sub (tri_2_4_2.const_mul 32)) ?_ ?_
  · norm_num [loopCap]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
    have a1 := lip_A0 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have b1 := lip_B0 h0 hS hx hy hz (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 a1 a1 b1) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    norm_cast
    ring

theorem loopBd0_one (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 0 (loopDecOne 0 / Q₁ ^ loopPow 0) := by
  refine loopBd_of_lip h1 h2
    ((((((tri_1_n1_2.const_mul 8).add (tri_1_1_0.const_mul 8)).sub (tri_3_3_0.const_mul
      32)).sub (tri_3_1_2.const_mul 16)).sub (tri_1_3_2.const_mul 16)).const_mul Q₁⁻¹) ?_ ?_
  · simp only [loopDecOne, loopPow, Matrix.cons_val, pow_one]
    refine (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1).le).trans_eq
      (div_eq_inv_mul _ _).symm
    linarith [Real.pi_lt_d4, Real.pi_pos]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
    have a1 := lip_A0 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have b1 := lip_B0 h0 hS hx hy hz (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have aQ := lip_A0 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂)
      (inv_le_half_sqrt h1 hx hy (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 aQ aQ b1) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    field_simp
    ring

theorem loopBd0_two (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 0 (loopDecTwo 0 / Q₂ ^ loopPow 0) := by
  refine loopBd_of_lip h1 h2
    ((((((tri_2_n1_1.const_mul 8).add (tri_1_1_0.const_mul 8)).sub (tri_3_3_0.const_mul
      32)).sub (tri_3_1_2.const_mul 16)).sub (tri_1_3_2.const_mul 16)).const_mul Q₂⁻¹) ?_ ?_
  · simp only [loopDecTwo, loopPow, Matrix.cons_val, pow_one]
    refine (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h2).le).trans_eq
      (div_eq_inv_mul _ _).symm
    linarith [Real.pi_lt_d4, Real.pi_pos]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
    have a1 := lip_A0 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have aQ := lip_A0 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂)
      (inv_le_half_sqrt h2 hy hz (by linarith))
    have bQ := lip_B0 h0 hS hx hy hz (Q₂ := Q₂)
      (inv_le_half_sqrt h2 hx hy (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 aQ a1 bQ) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    field_simp
    ring

theorem loopBd1_small (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 1 (loopCap 1) := by
  refine loopBd_of_lip h1 h2
    (((((tri_2_0_2.const_mul 16).add (tri_2_2_0.const_mul 16)).sub (tri_4_4_0.const_mul
      64)).sub (tri_4_2_2.const_mul 32)).sub (tri_2_4_2.const_mul 32)) ?_ ?_
  · norm_num [loopCap]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (x * (1 - x)) := by positivity
    have a1 := lip_A1 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have b1 := lip_B1 h0 hS hx hy hz (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 a1 a1 b1) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    norm_cast
    ring

theorem loopBd1_one (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 1 (loopDecOne 1 / Q₁ ^ loopPow 1) := by
  refine loopBd_of_lip h1 h2
    ((((((tri_1_n1_2.const_mul 8).add (tri_1_1_0.const_mul 8)).sub (tri_3_3_0.const_mul
      32)).sub (tri_3_1_2.const_mul 16)).sub (tri_1_3_2.const_mul 16)).const_mul Q₁⁻¹) ?_ ?_
  · simp only [loopDecOne, loopPow, Matrix.cons_val, pow_one]
    refine (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1).le).trans_eq
      (div_eq_inv_mul _ _).symm
    linarith [Real.pi_lt_d4, Real.pi_pos]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (x * (1 - x)) := by positivity
    have a1 := lip_A1 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have b1 := lip_B1 h0 hS hx hy hz (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have aQ := lip_A1 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂)
      (inv_le_half_sqrt h1 hx hy (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 aQ aQ b1) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    field_simp
    ring

theorem loopBd1_two (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    LoopBd Q₁ Q₂ 1 (loopDecTwo 1 / Q₂ ^ loopPow 1) := by
  refine loopBd_of_lip h1 h2
    ((((((tri_1_0_1.const_mul 8).add (tri_1_1_0.const_mul 8)).sub (tri_3_3_0.const_mul
      32)).sub (tri_3_1_2.const_mul 16)).sub (tri_1_3_2.const_mul 16)).const_mul Q₂⁻¹) ?_ ?_
  · simp only [loopDecTwo, loopPow, Matrix.cons_val, pow_one]
    refine (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h2).le).trans_eq
      (div_eq_inv_mul _ _).symm
    linarith [Real.pi_lt_d4, Real.pi_pos]
  · intro S S' x y hS' hS hx hy hz
    have h0 := (sq_nonneg _).trans hS'
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have q1 : 0 ≤ Q₁ ^ 2 * (x * y) := by positivity
    have q2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
    have q3 : 0 ≤ Q₂ ^ 2 * (x * (1 - x)) := by positivity
    have a1 := lip_A1 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂) (inv_le_one_of_one_le₀ (by linarith))
    have aQ := lip_A1 h0 hS hx hy hz (Q₁ := Q₁) (Q₂ := Q₂)
      (inv_le_half_sqrt h2 hx hz (by linarith))
    have bQ := lip_B1 h0 hS hx hy hz (Q₂ := Q₂)
      (inv_le_half_sqrt h2 hx hy (by linarith))
    refine Lip.mono (lip_loopP hx hy hz a1 aQ a1 bQ) (by simp [loopLip]) (by norm_num) (le_of_eq ?_)
    obtain ⟨a, b, c, ha, hb, hc, ea, eb, ec, xa, yb, zc⟩ := exists_sqrt hx hy hz
    simp only [triMono, nodeMaj, ea, eb, ec]
    rw [zc, xa, yb]
    field_simp
    ring

/-- Part C for the term 1. -/
theorem partLoop_zero : PartLoopBound 0 :=
  partLoop_of (fun _ _ => loopBd0_small) (fun _ _ h1 h2 _ => loopBd0_one h1 h2)
    fun _ _ h1 h2 _ => loopBd0_two h1 h2

/-- Part C for the term 2. -/
theorem partLoop_one : PartLoopBound 1 :=
  partLoop_of (fun _ _ => loopBd1_small) (fun _ _ h1 h2 _ => loopBd1_one h1 h2)
    fun _ _ h1 h2 _ => loopBd1_two h1 h2

end QED.TotalProof.Lbl

end
