/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCheck
public import QED.ThreeLoopE.SetEF3cDomCorner
public import QED.ThreeLoopE.SetEF3cDomPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sizes of the means and covariances of f3c

`cCov μ ν α` are the means and the covariances at a corner. `cSize co p` are their bounds in the
nine letters of a point; `cSize_sizes` shows that they satisfy the conditions `OvSizes` of the
checked classes. `cCov₀` are the covariances without the last block.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial SetEOv Algebra.IBPCert

/-! ### Bounds in the letters -/

/-- The bounds of the means and covariances. -/
@[expose] noncomputable def cSize (co : ℕ) (p : OvPt) : ℕ → ℝ
  | 0 => p.z
  | 1 => p.x₄ + (p.x₅ + p.x₆) + (p.x₄ + p.x₅) * p.z + (p.x₅ + p.x₆) * p.y +
      (p.x₅ + p.x₆) * p.cpl * p.z
  | 2 => p.y + p.cpl * p.z
  | 3 => p.T⁻¹
  | 4 => p.T⁻¹ * (p.let₃ co).2.1 + p.T⁻¹ * (p.let₃ co).2.2 * p.cpl
  | 5 => p.T⁻¹ * p.cpl
  | 6 => p.V⁻¹ + p.T⁻¹ * (p.let₃ co).2.1 ^ 2 + p.W⁻¹ * (p.let₃ co).2.2 ^ 2 +
      p.T⁻¹ * (p.let₃ co).2.2 ^ 2 * p.cpl ^ 2
  | 7 => p.T⁻¹ * (p.let₃ co).2.1 * p.cpl + p.W⁻¹ * (p.let₃ co).2.2 +
      p.T⁻¹ * (p.let₃ co).2.2 * p.cpl ^ 2
  | 8 => p.W⁻¹ + p.T⁻¹ * p.cpl ^ 2
  | _ => 0

/-- The bounds of the parts which come from the last block. -/
@[expose] noncomputable def cSizeT (co : ℕ) (p : OvPt) : ℕ → ℝ
  | 3 => p.T⁻¹
  | 4 => p.T⁻¹ * (p.let₃ co).2.1 + p.T⁻¹ * (p.let₃ co).2.2 * p.cpl
  | 5 => p.T⁻¹ * p.cpl
  | 6 => p.T⁻¹ * (p.let₃ co).2.1 ^ 2 + p.T⁻¹ * (p.let₃ co).2.2 ^ 2 * p.cpl ^ 2
  | 7 => p.T⁻¹ * (p.let₃ co).2.1 * p.cpl + p.T⁻¹ * (p.let₃ co).2.2 * p.cpl ^ 2
  | 8 => p.T⁻¹ * p.cpl ^ 2
  | _ => 0

/-- The bounds of the covariances of the inner blocks alone. -/
@[expose] noncomputable def cSize₀ (co : ℕ) (p : OvPt) : ℕ → ℝ
  | 6 => p.V⁻¹ + p.W⁻¹ * (p.let₃ co).2.2 ^ 2
  | 7 => p.W⁻¹ * (p.let₃ co).2.2
  | 8 => p.W⁻¹
  | _ => 0

section

variable {p : OvPt} (h : p.Ok) (co : ℕ)
include h

theorem let₃_pos : 0 < (p.let₃ co).1 ∧ 0 < (p.let₃ co).2.1 ∧ 0 < (p.let₃ co).2.2 := by
  have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  rcases co with _ | _ | _ | co <;> simp only [OvPt.let₃] <;>
    exact ⟨by positivity, by positivity, by positivity⟩

private theorem mon9 (n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ) :
    ovMon [(n0 : ℤ), n1, n2, n3, n4, n5, n6, n7, n8] (p.log₉ co) =
      p.V⁻¹ ^ n0 * p.W⁻¹ ^ n1 * p.T⁻¹ ^ n2 * (p.let₃ co).1 ^ n3 * (p.let₃ co).2.1 ^ n4 *
        (p.let₃ co).2.2 ^ n5 * p.y ^ n6 * p.cpl ^ n7 * p.z ^ n8 := by
  obtain ⟨a, b, c⟩ := let₃_pos h co
  have e : ∀ {x : ℝ} (n : ℕ), 0 < x → Real.exp ((n : ℝ) * Real.log x) = x ^ n := fun n hx => by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have e' : ∀ {x : ℝ} (n : ℕ), 0 < x → Real.exp ((n : ℝ) * -Real.log x) = x⁻¹ ^ n := fun n hx => by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hx]
  simp only [ovMon, ovDot, OvPt.log₉, Int.cast_natCast, Real.exp_add, e _ a, e _ b, e _ c,
    e _ h.y₀, e _ h.z₀, e _ h.cpl_pos, e' _ h.V, e' _ h.W, e' _ h.T, Real.exp_zero]
  ring

private theorem pad (e : List ℤ) (n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ)
    (he : ovDot e (p.log₉ co) = ovDot [(n0 : ℤ), n1, n2, n3, n4, n5, n6, n7, n8] (p.log₉ co)) :
    ovMon e (p.log₉ co) =
      p.V⁻¹ ^ n0 * p.W⁻¹ ^ n1 * p.T⁻¹ ^ n2 * (p.let₃ co).1 ^ n3 * (p.let₃ co).2.1 ^ n4 *
        (p.let₃ co).2.2 ^ n5 * p.y ^ n6 * p.cpl ^ n7 * p.z ^ n8 := by
  rw [← mon9 h co, ovMon, he, ovMon]

/-- The bounds are the sums of the monomials of the checked lists. -/
theorem cSize_eq {k : ℕ} (h3 : 3 ≤ k) (h8 : k ≤ 8) :
    cSize co p k = ovSum (ovSz k) (p.log₉ co) := by
  interval_cases k <;> simp only [ovSz, ovSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, cSize]
  · rw [pad h co [0, 0, 1] 0 0 1 0 0 0 0 0 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 0, 1, 0, 1] 0 0 1 0 1 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 1, 0, 1] 0 0 1 0 0 1 0 1 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 0, 1, 0, 0, 0, 0, 1] 0 0 1 0 0 0 0 1 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [1] 1 0 0 0 0 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 2] 0 0 1 0 2 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 1, 0, 0, 0, 2] 0 1 0 0 0 2 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 2, 0, 2] 0 0 1 0 0 2 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 0, 1, 0, 1, 0, 0, 1] 0 0 1 0 1 0 0 1 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 1, 0, 0, 0, 1] 0 1 0 0 0 1 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 1, 0, 2] 0 0 1 0 0 1 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 1] 0 1 0 0 0 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 0, 0, 2] 0 0 1 0 0 0 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring

theorem cSizeT_eq {k : ℕ} (h6 : 6 ≤ k) (h8 : k ≤ 8) :
    cSizeT co p k = ovSum (ovSzT k) (p.log₉ co) := by
  interval_cases k <;> simp only [ovSzT, ovSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, cSizeT]
  · rw [pad h co [0, 0, 1, 0, 2] 0 0 1 0 2 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 2, 0, 2] 0 0 1 0 0 2 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 0, 1, 0, 1, 0, 0, 1] 0 0 1 0 1 0 0 1 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 0, 1, 0, 0, 1, 0, 2] 0 0 1 0 0 1 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 0, 1, 0, 0, 0, 0, 2] 0 0 1 0 0 0 0 2 0 (by simp [ovDot, OvPt.log₉])]; ring

theorem cSize₀_eq {k : ℕ} (h6 : 6 ≤ k) (h8 : k ≤ 8) :
    cSize₀ co p k = ovSum (ovSz₀ k) (p.log₉ co) := by
  interval_cases k <;> simp only [ovSz₀, ovSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, cSize₀]
  · rw [pad h co [1] 1 0 0 0 0 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h co [0, 1, 0, 0, 0, 2] 0 1 0 0 0 2 0 0 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 1, 0, 0, 0, 1] 0 1 0 0 0 1 0 0 0 (by simp [ovDot, OvPt.log₉])]; ring
  · rw [pad h co [0, 1] 0 1 0 0 0 0 0 0 0 (by simp [ovDot, OvPt.log₉])]; ring

theorem cSize_nonneg (k : ℕ) : 0 ≤ cSize co p k ∧ 0 ≤ cSize₀ co p k := by
  obtain ⟨a, b, c⟩ := let₃_pos h co
  have := h.V; have := h.W; have := h.T; have := h.x₄; have := h.x₅; have := h.x₆; have := h.y₀
  have := h.z₀; have := h.cpl_pos
  constructor
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [cSize] <;> positivity
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [cSize₀] <;> positivity

theorem cSize_mean {k : ℕ} (hk : k ≤ 2) : cSize co p k ≤ 5 := by
  have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆; have hs := h.sum
  have y0 := h.y₀; have y1 := h.y₁; have z0 := h.z₀; have z1 := h.z₁
  have g0 := h.cpl_pos; have g1 := h.cpl_le
  have m : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a0 a1 b0 b1 => by
    nlinarith
  have gz := m g0.le g1 z0.le z1.le
  have c0 : 0 ≤ p.x₅ + p.x₆ := by positivity
  have c1 : p.x₅ + p.x₆ ≤ 1 := by linarith
  have k1 := m (by positivity : 0 ≤ p.x₄ + p.x₅) (by linarith) z0.le z1.le
  have k2 := m c0 c1 y0.le y1.le
  have k3 := m c0 c1 (by positivity : 0 ≤ p.cpl * p.z) gz
  interval_cases k <;> simp only [cSize] <;> linarith [mul_assoc (p.x₅ + p.x₆) p.cpl p.z]

/-- At the first corner the means are bounded by the monomials of the checked lists. -/
theorem cSize_mean_eq {k : ℕ} (hk : k = 1 ∨ k = 2) :
    cSize 0 p k = ovSum (ovSz k) (p.log₉ 0) := by
  rcases hk with rfl | rfl <;> simp only [ovSz, ovSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, cSize]
  · rw [pad h 0 [0, 0, 0, 1] 0 0 0 1 0 0 0 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h 0 [0, 0, 0, 0, 1, 0, 0, 0, 1] 0 0 0 0 1 0 0 0 1 (by simp [ovDot, OvPt.log₉]),
      pad h 0 [0, 0, 0, 0, 0, 1, 1] 0 0 0 0 0 1 1 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h 0 [0, 0, 0, 0, 0, 1, 0, 1, 1] 0 0 0 0 0 1 0 1 1 (by simp [ovDot, OvPt.log₉])]
    simp only [OvPt.let₃]; ring
  · rw [pad h 0 [0, 0, 0, 0, 0, 0, 1] 0 0 0 0 0 0 1 0 0 (by simp [ovDot, OvPt.log₉]),
      pad h 0 [0, 0, 0, 0, 0, 0, 0, 1, 1] 0 0 0 0 0 0 0 1 1 (by simp [ovDot, OvPt.log₉])]
    ring

end

/-- **The bounds satisfy the conditions of the checked classes.** -/
theorem cSize_sizes {ι : Type*} {S : Set ι} {pt : ι → OvPt} (hS : ∀ i ∈ S, (pt i).Ok) (co : ℕ)
    (zl soft : Bool) (hco : soft = true → co = 0) :
    OvSizes S (fun i => (pt i).log₉ co) zl soft (fun k i => cSize co (pt i) k) where
  neg := fun i hi => (hS i hi).log₉_neg co
  nonneg := fun k i hi => (cSize_nonneg (hS i hi) co k).1
  cov := fun k h3 h8 => ⟨1, zero_le_one, fun i hi =>
    (cSize_eq (hS i hi) co h3 h8).le.trans (one_mul _).ge⟩
  mean := ⟨5, by norm_num, fun k hk i hi => cSize_mean (hS i hi) co hk⟩
  low := fun _ => ⟨1, zero_le_one, fun i hi => by
    simp only [ovSz, ovSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cSize]
    rw [pad (hS i hi) co [0, 0, 0, 0, 0, 0, 0, 0, 1] 0 0 0 0 0 0 0 0 1
      (by simp [ovDot, OvPt.log₉])]
    simp⟩
  soft := fun h => by
    obtain rfl := hco h
    exact ⟨⟨1, zero_le_one, fun i hi =>
      (cSize_mean_eq (hS i hi) (Or.inl rfl)).le.trans (one_mul _).ge⟩, ⟨1, zero_le_one, fun i hi =>
        (cSize_mean_eq (hS i hi) (Or.inr rfl)).le.trans (one_mul _).ge⟩⟩

/-! ### The covariances of f3c at a corner -/

/-- The shift of the corner by `k₁`. -/
@[expose] def cMu : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 0

/-- The shift of the corner by `k₃`. -/
@[expose] def cNuC : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- The means and the covariances at a corner. -/
@[expose] noncomputable def cCov (μ ν : ℤ) (α : Fin 8 → ℝ) : ℕ → ℝ
  | 0 => cS α 0
  | 1 => cS α 1
  | 2 => cS α 2
  | 3 => cC α 0 0
  | 4 => cC α 0 1 + μ * cC α 0 0 + ν * cC α 0 2
  | 5 => cC α 0 2
  | 6 => cC α 1 1 + 2 * μ * cC α 0 1 + 2 * ν * cC α 1 2 + μ ^ 2 * cC α 0 0 +
      2 * (μ * ν) * cC α 0 2 + ν ^ 2 * cC α 2 2
  | 7 => cC α 1 2 + μ * cC α 0 2 + ν * cC α 2 2
  | 8 => cC α 2 2
  | _ => 0

/-- The covariances at a corner without the last block, with given means. -/
@[expose] noncomputable def cCov₀ (ν : ℤ) (s : ℕ → ℝ) (α : Fin 8 → ℝ) : ℕ → ℝ
  | 0 => s 0
  | 1 => s 1
  | 2 => s 2
  | 6 => 1 / (2 * bV α) + (ν - bQ α) ^ 2 / (2 * bW α)
  | 7 => (ν - bQ α) / (2 * bW α)
  | 8 => 1 / (2 * bW α)
  | _ => 0

/-- **The mean in terms of the corner.** -/
theorem aeval_corner (N : MvPolynomial (Fin 10) ℤ) (μ ν : ℤ) (d : ℂ) (α : Fin 8 → ℝ) :
    aeval (cPt d α) N = aeval (cVal d (cCov μ ν α)) (cCorner μ ν N) := by
  rw [cCorner, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [cVal, cCov, cPt, Fin.ext_iff] <;> ring

/-- The leading part in terms of the function of the subtraction term. -/
theorem aeval_cLeadP (q : Fin 10 → ℂ) : aeval q cLeadP = 16 * (q 9 - 1) * (q 9 - 2) ^ 2 *
    (q 9 + 2) * (q 9 + 4) * (q 0 * ((q 9 - 2) * q 0 - 2)) * cG (q 9) (q 6) (q 7) (q 8) := by
  have hd : ∀ l : List ℤ, aeval q (cDim l) = Poly.eval (q 9) l := fun l => by
    induction l with
    | nil => simp [cDim]
    | cons a l ih =>
      have e : cDim (a :: l) = C a + X 9 * cDim l := rfl
      simp [e, ih]
  have hs : ∀ T : List (ℕ × ℕ × ℕ × List ℤ), aeval q (T.map fun r => cDim r.2.2.2 *
      (X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1)).sum = (T.map fun r => Poly.eval (q 9) r.2.2.2 *
        (q 6 ^ r.1 * q 7 ^ r.2.1 * q 8 ^ r.2.2.1)).sum := fun T => by
    induction T with
    | nil => simp
    | cons r T ih => simp [ih, hd]
  rw [cLeadP, map_mul, hs, cG]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, aeval_X]

section Pos

variable {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i)
include h

theorem aeval_lead₀ (ν : ℤ) (d : ℂ) (s : ℕ → ℝ) :
    aeval (cUncorner ν (cVal d (cCov₀ ν s α))) cLeadP =
      16 * (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4) * (s 0 * ((d - 2) * s 0 - 2)) *
        cG d (cP22 α) (cP23 α) (cP33 α) := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'
  have hV' : (bV α : ℂ) ≠ 0 := by exact_mod_cast hV
  have hW' : (bW α : ℂ) ≠ 0 := by exact_mod_cast hW
  have e3 : cP33 α = 1 / (2 * bW α) := by
    rw [cP33, ← bVW h, show α 1 + α 4 + α 5 + α 6 = bV α by unfold bV; ring]; field_simp
  have e2 : cP23 α = -bQ α / (2 * bW α) := by
    rw [cP23, ← bVW h, bQ]; field_simp
  have e1 : cP22 α = 1 / (2 * bV α) + bQ α ^ 2 / (2 * bW α) := by
    have k : bV α * (α 2 + α 5 + α 6 + α 7) = bV α * bW α + (α 5 + α 6) ^ 2 := by
      rw [bVW h, cUP_eq]; unfold bV; ring
    rw [cP22, ← bVW h, bQ]
    field_simp
    linear_combination k
  rw [aeval_cLeadP, e1, e2, e3]
  have q9 : cUncorner ν (cVal d (cCov₀ ν s α)) 9 = d := by simp [cUncorner, cVal]
  have q0 : cUncorner ν (cVal d (cCov₀ ν s α)) 0 = s 0 := by simp [cUncorner, cVal, cCov₀]
  have q8 : cUncorner ν (cVal d (cCov₀ ν s α)) 8 = ((1 / (2 * bW α) : ℝ) : ℂ) := by
    simp [cUncorner, cVal, cCov₀, Fin.ext_iff]
  have q7 : cUncorner ν (cVal d (cCov₀ ν s α)) 7 = ((-bQ α / (2 * bW α) : ℝ) : ℂ) := by
    simp [cUncorner, cVal, cCov₀, Fin.ext_iff]; ring
  have q6 : cUncorner ν (cVal d (cCov₀ ν s α)) 6 =
      ((1 / (2 * bV α) + bQ α ^ 2 / (2 * bW α) : ℝ) : ℂ) := by
    simp [cUncorner, cVal, cCov₀, Fin.ext_iff]; ring
  rw [q9, q0, q8, q7, q6]

/-- The covariances at a corner in block coordinates. -/
theorem cCov_eq (μ ν : ℤ) {c₁ c₂ : ℝ} (h1 : c₁ = μ - bR α) (h2 : c₂ = ν - bQ α) :
    cCov μ ν α 3 = 1 / (2 * bT α) ∧ cCov μ ν α 4 = (c₁ + c₂ * bG α) / (2 * bT α) ∧
      cCov μ ν α 5 = bG α / (2 * bT α) ∧
      cCov μ ν α 6 = 1 / (2 * bV α) + c₂ ^ 2 / (2 * bW α) + (c₁ + c₂ * bG α) ^ 2 / (2 * bT α) ∧
      cCov μ ν α 7 = c₂ / (2 * bW α) + (c₁ + c₂ * bG α) * bG α / (2 * bT α) ∧
      cCov μ ν α 8 = 1 / (2 * bW α) + bG α ^ 2 / (2 * bT α) := by
  have k0 := cC_one h 0; have k1 := cC_one h 1; have k2 := cC_one h 2
  simp only [show ¬ ((0 : Fin 3) = 1) by decide, show ¬ ((2 : Fin 3) = 1) by decide,
    ite_true, ite_false] at k0 k1 k2
  rw [cC_symm 1 0] at k0
  rw [cC_symm 2 0] at k0
  rw [cC_symm 2 1] at k1
  rw [cC_00 h, cC_02 h] at k0
  rw [cC_02 h, cC_22 h] at k2
  rw [k0, k2] at k1
  subst h1 h2
  refine ⟨cC_00 h, ?_, cC_02 h, ?_, ?_, cC_22 h⟩ <;> simp only [cCov] <;>
    simp only [k0, k1, k2, cC_00 h, cC_02 h, cC_22 h] <;> ring

end Pos

end QED.ThreeLoopE.SetEF3c
