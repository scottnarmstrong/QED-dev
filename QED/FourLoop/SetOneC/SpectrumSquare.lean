/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumFeynman
public import QED.FourLoop.SetOneC.SpectrumWick
public import QED.Integration.LoopParamAlgebra

/-!
# Completing the square with one external momentum

The line momenta are `k i = a i · ℓ + c i k`, with one external momentum `k`. At an interior point
`x` of the simplex let `A` be the matrix of the quadratic form `∑ i, x i (a i · ℓ)²`. The minimum
over `u` of `∑ i, x i (c i + a i · u)²` is attained at one point; `resid i` is the value of
`c i + a i · u` there, and `least = ∑ i, x i (resid i)²`. Then the combined denominator is
`Q (ℓ + shift) + M² (x) + least (x) k² - i ε` (`comb_square`).

`fixed_word` evaluates the loop integral at fixed `x` for a numerator which is a product of
components of line momenta.
-/

@[expose] public section

open Complex MeasureTheory Filter Matrix
open QED.WickModel QED.PowerCounting QED.TwoLoop
open QED.TwoLoop.Bridge (propDenom)
open QED.Integration.LoopParam (symanzikMatrix coefVec posDef_symanzikMatrix)
open QED.Integration.LoopWick (minkQuad euclQuad wickArg wickIntegral)
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} (a : Fin (m + 1) → Fin L → ℤ) (c : Fin (m + 1) → ℝ)

/-- The rows as real numbers. -/
def rows (i : Fin (m + 1)) (s : Fin L) : ℝ := (a i s : ℝ)

/-- The rows determine the loop momenta. -/
def Spanning : Prop := ∀ y : Fin L → ℝ, (∀ i, ∑ s, rows a i s * y s = 0) → y = 0

/-- The matrix of the loop quadratic form at a point of the simplex. -/
def quadMat (x : Fin m → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  symanzikMatrix (rows a) (simplexPoint x)

/-- The shift which completes the square, per unit of external momentum. -/
def shift (x : Fin m → ℝ) : Fin L → ℝ :=
  (quadMat a x)⁻¹ *ᵥ coefVec (rows a) (simplexPoint x) c

/-- The coefficient of the external momentum in line `i` after the shift. -/
def resid (x : Fin m → ℝ) (i : Fin (m + 1)) : ℝ := c i - ∑ s, rows a i s * shift a c x s

/-- The coefficient of the square of the external momentum in the combined denominator. -/
def least (x : Fin m → ℝ) : ℝ := ∑ i, simplexPoint x i * resid a c x i ^ 2

variable {a c}

theorem quadMat_posDef (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) :
    (quadMat a x).PosDef := posDef_symanzikMatrix _ (point_pos hx) ha

/-- The normal equations. -/
theorem resid_normal (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) (s : Fin L) :
    ∑ i, simplexPoint x i * (resid a c x i * rows a i s) = 0 := by
  have hdet : IsUnit (quadMat a x).det :=
    isUnit_iff_ne_zero.mpr (quadMat_posDef ha hx).det_pos.ne'
  have h : quadMat a x *ᵥ shift a c x = coefVec (rows a) (simplexPoint x) c := by
    rw [shift, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := congrFun h s
  simp only [mulVec, dotProduct, quadMat, symanzikMatrix, of_apply, coefVec] at h1
  have h2 : ∑ i, simplexPoint x i * (rows a i s * ∑ t, rows a i t * shift a c x t) =
      ∑ t, (∑ i, simplexPoint x i * rows a i s * rows a i t) * shift a c x t := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
  have h3 : ∀ i, simplexPoint x i * (resid a c x i * rows a i s) =
      simplexPoint x i * rows a i s * c i -
        simplexPoint x i * (rows a i s * ∑ t, rows a i t * shift a c x t) := fun i => by
    rw [resid]; ring
  simp only [h3, Finset.sum_sub_distrib]
  rw [h2, h1, sub_self]

/-- **Orthogonality**: the residual is orthogonal to all loop flows. -/
theorem square_split (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (u : Fin L → ℝ) (t : ℝ) :
    ∑ i, simplexPoint x i * (∑ s, rows a i s * u s + resid a c x i * t) ^ 2 =
      ∑ i, simplexPoint x i * (∑ s, rows a i s * u s) ^ 2 + least a c x * t ^ 2 := by
  have h : ∑ i, simplexPoint x i * (resid a c x i * ∑ s, rows a i s * u s) = 0 := by
    have h1 : ∑ i, simplexPoint x i * (resid a c x i * ∑ s, rows a i s * u s) =
        ∑ s, (∑ i, simplexPoint x i * (resid a c x i * rows a i s)) * u s := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    exact Finset.sum_eq_zero fun s _ => by rw [resid_normal ha hx, zero_mul]
  have h2 : ∀ i, simplexPoint x i * (∑ s, rows a i s * u s + resid a c x i * t) ^ 2 =
      simplexPoint x i * (∑ s, rows a i s * u s) ^ 2 +
        2 * t * (simplexPoint x i * (resid a c x i * ∑ s, rows a i s * u s)) +
          simplexPoint x i * resid a c x i ^ 2 * t ^ 2 := fun i => by ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h, least]
  ring

/-- `least` is the minimum. -/
theorem least_le (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) (u : Fin L → ℝ) :
    least a c x ≤ ∑ i, simplexPoint x i * (c i + ∑ s, rows a i s * u s) ^ 2 := by
  have h := square_split (c := c) ha hx (u + shift a c x) 1
  have h1 : ∀ i, ∑ s, rows a i s * (u + shift a c x) s + resid a c x i * 1 =
      c i + ∑ s, rows a i s * u s := fun i => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, resid]
    ring
  simp only [h1] at h
  rw [h, one_pow, mul_one]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
    mul_nonneg (point_pos hx i).le (sq_nonneg _))

theorem least_nonneg {x : Fin m → ℝ} (hx : x ∈ simplexSet m) : 0 ≤ least a c x :=
  Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 i) (sq_nonneg _)

theorem resid_sq_le {x : Fin m → ℝ} (hx : x ∈ simplexSet m) (i : Fin (m + 1)) :
    simplexPoint x i * resid a c x i ^ 2 ≤ least a c x :=
  Finset.single_le_sum (f := fun i => simplexPoint x i * resid a c x i ^ 2)
    (fun j _ => mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 j) (sq_nonneg _))
    (Finset.mem_univ i)

/-! ### Quadratic forms -/

theorem form_line (x : Fin m → ℝ) (u : Fin L → ℝ) :
    ∑ s, ∑ t, quadMat a x s t * (u s * u t) =
      ∑ i, simplexPoint x i * (∑ s, rows a i s * u s) ^ 2 := by
  have h : ∀ i, simplexPoint x i * (∑ s, rows a i s * u s) ^ 2 =
      ∑ s, ∑ t, simplexPoint x i * rows a i s * rows a i t * (u s * u t) := fun i => by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [h, quadMat, symanzikMatrix, of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]

theorem reading_apply (r : Fin L → ℤ) (ℓ : Loops L) (μ : Fin 4) :
    reading r ℓ μ = ∑ s, (r s : ℝ) * ℓ s μ := by
  simp [reading, Finset.sum_apply]

/-- The Euclidean form. -/
theorem eucl_lines (x : Fin m → ℝ) (ℓ : Loops L) :
    euclQuad (quadMat a x) ℓ = ∑ i, simplexPoint x i * ∑ μ, reading (a i) ℓ μ ^ 2 := by
  have h1 : euclQuad (quadMat a x) ℓ =
      ∑ μ, ∑ s, ∑ t, quadMat a x s t * (ℓ s μ * ℓ t μ) := by
    simp only [euclQuad, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  simp only [h1, form_line, Finset.mul_sum, reading_apply]
  rw [Finset.sum_comm]
  rfl

/-- The Minkowski form. -/
theorem mink_lines (x : Fin m → ℝ) (ℓ : Loops L) :
    minkQuad (quadMat a x) ℓ =
      ∑ i, simplexPoint x i * Minkowski.dot (reading (a i) ℓ) (reading (a i) ℓ) := by
  have h1 : minkQuad (quadMat a x) ℓ = -(∑ s, ∑ t, quadMat a x s t * (ℓ s 0 * ℓ t 0)) +
      ∑ j : Fin 3, ∑ s, ∑ t, quadMat a x s t * (ℓ s j.succ * ℓ t j.succ) := by
    simp only [minkQuad, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  simp only [h1, form_line, QED.Integration.TwoLoop.minkowski_dot_self, mul_add, mul_neg,
    Finset.mul_sum, reading_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  rfl

/-- The shift of the loop momenta. -/
def shifted (a : Fin (m + 1) → Fin L → ℤ) (c : Fin (m + 1) → ℝ) (x : Fin m → ℝ)
    (k : Fin 4 → ℝ) : Loops L := fun s => shift a c x s • k

theorem momentum_shifted (x : Fin m → ℝ) (k : Fin 4 → ℝ) (i : Fin (m + 1)) (ℓ : Loops L) :
    momentum (a i) (c i • k) ℓ = reading (a i) (ℓ + shifted a c x k) + resid a c x i • k := by
  funext μ
  have h1 : ∀ s, (a i s : ℝ) * (ℓ s μ + shift a c x s * k μ) =
      (a i s : ℝ) * ℓ s μ + (rows a i s * shift a c x s) * k μ := fun s => by
    unfold rows; ring
  simp only [momentum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reading_apply,
    shifted, h1, Finset.sum_add_distrib, resid, ← Finset.sum_mul]
  ring

/-- The square of the combined mass. -/
def massSq (M : Fin (m + 1) → ℝ) (x : Fin m → ℝ) : ℝ := ∑ i, simplexPoint x i * M i ^ 2

/-- The mass term of the combined denominator. -/
def term (a : Fin (m + 1) → Fin L → ℤ) (c M : Fin (m + 1) → ℝ) (ε s : ℝ) (x : Fin m → ℝ) : ℂ :=
  ((massSq M x + least a c x * s : ℝ) : ℂ) - (ε : ℂ) * I

/-- **The square.** -/
theorem comb_square (ha : Spanning a) (M : Fin (m + 1) → ℝ) (ε : ℝ) {x : Fin m → ℝ}
    (hx : x ∈ openSimplex m) (k : Fin 4 → ℝ) (ℓ : Loops L) :
    ∑ i, (simplexPoint x i : ℂ) * propDenom (M i) ε (momentum (a i) (c i • k) ℓ) =
      ((minkQuad (quadMat a x) (ℓ + shifted a c x k) : ℝ) : ℂ) +
        term a c M ε (Minkowski.dot k k) x := by
  set u := ℓ + shifted a c x k with hu
  have hdot : ∑ i, simplexPoint x i *
      Minkowski.dot (momentum (a i) (c i • k) ℓ) (momentum (a i) (c i • k) ℓ) =
        minkQuad (quadMat a x) u + least a c x * Minkowski.dot k k := by
    have h : ∀ μ, ∑ i, simplexPoint x i * (momentum (a i) (c i • k) ℓ μ) ^ 2 =
        ∑ i, simplexPoint x i * reading (a i) u μ ^ 2 + least a c x * k μ ^ 2 := fun μ => by
      have := square_split (c := c) ha hx (fun s => u s μ) (k μ)
      simp only [momentum_shifted (a := a) (c := c) x k, ← hu, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, reading_apply]
      exact this
    simp only [mink_lines, QED.Integration.TwoLoop.minkowski_dot_self, mul_add, mul_neg,
      Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, h 0]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin (m + 1))) (t := Finset.univ (α := Fin 3)),
      Finset.sum_comm (s := Finset.univ (α := Fin (m + 1))) (t := Finset.univ (α := Fin 3))]
    simp only [fun j : Fin 3 => h j.succ, Finset.sum_add_distrib]
    ring
  have h1 : ∑ i, (simplexPoint x i : ℂ) = 1 := by exact_mod_cast sum_simplexPoint x
  have h2 : ∑ i, (simplexPoint x i : ℂ) * propDenom (M i) ε (momentum (a i) (c i • k) ℓ) =
      ((∑ i, simplexPoint x i * Minkowski.dot (momentum (a i) (c i • k) ℓ)
        (momentum (a i) (c i • k) ℓ) + massSq M x : ℝ) : ℂ) -
          (∑ i, (simplexPoint x i : ℂ)) * ((ε : ℂ) * I) := by
    simp only [propDenom, massSq, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← mul_add]
    push_cast
    rfl
  rw [h2, hdot, h1, term]
  push_cast
  ring

/-- Translation of the energy-first integral. -/
theorem jef_translate (F : Loops L → ℂ) (u : Loops L) :
    jointEnergyFirstIntegral L (fun ℓ => F (ℓ + u)) = jointEnergyFirstIntegral L F := by
  unfold jointEnergyFirstIntegral
  have h : ∀ (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ),
      (fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ)) + u =
        fun s => Fin.cons ((t + fun s => u s 0) s) ((v + fun s => Fin.tail (u s)) s) := by
    intro v t
    funext s μ
    refine Fin.cases ?_ (fun j => ?_) μ <;> simp [Fin.tail]
  simp only [h]
  have h1 : ∀ v : Fin L → Fin 3 → ℝ, (∫ t : Fin L → ℝ, F fun s =>
      Fin.cons ((t + fun s => u s 0) s) ((v + fun s => Fin.tail (u s)) s)) =
        ∫ t : Fin L → ℝ, F fun s => Fin.cons (t s) ((v + fun s => Fin.tail (u s)) s) := fun v =>
    integral_add_right_eq_self (fun t : Fin L → ℝ => F fun s =>
      Fin.cons (t s) ((v + fun s => Fin.tail (u s)) s)) _
  simp only [h1]
  exact integral_add_right_eq_self (fun v : Fin L → Fin 3 → ℝ =>
    ∫ t : Fin L → ℝ, F fun s => Fin.cons (t s) (v s)) _

end

end QED.FourLoop.DressedLoop.Spectrum

end
