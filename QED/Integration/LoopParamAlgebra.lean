/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.TwoLoopParametricAlgebra

/-!
# Symanzik data and quadratic identities for any number of loops

These definitions and identities extend the two-loop completion of the square in
`QED/Integration/TwoLoopParametricAlgebra.lean`.
-/

public section

open Complex Matrix

namespace QED.Integration.LoopParam

open QED.Integration.Spatial (quadForm)
open QED.Integration.TwoLoop (minkowski_dot_eq minkowski_dot_self)

variable {L m : ℕ}

/-- The momentum `kᵢ(ℓ) = ∑ₛ αᵢₛ ℓₛ + pᵢ` of line `i`. -/
@[expose] def lineMomentum (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (i : Fin (m + 1)) (ℓ : Fin L → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => ∑ s, α i s * ℓ s μ + p i μ

/-- The Minkowski denominator `Dᵢ(ℓ) = kᵢ·kᵢ + Mᵢ² - iε` of line `i` (mostly-plus metric). -/
@[expose] noncomputable def lineDenom (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) (i : Fin (m + 1)) (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  ((Minkowski.dot (lineMomentum α p i ℓ) (lineMomentum α p i ℓ) + M i ^ 2 : ℝ) : ℂ) -
    (ε : ℂ) * I

/-- The Symanzik matrix `A(z)ₛₜ = ∑ᵢ zᵢ αᵢₛ αᵢₜ`. -/
@[expose] def symanzikMatrix (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun s t => ∑ i, z i * α i s * α i t

/-- The first Symanzik polynomial `U(z) = det A(z)`. -/
@[expose] def symanzikU (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ) : ℝ :=
  (symanzikMatrix α z).det

/-- The four-vectors `Bₛ(z) = ∑ᵢ zᵢ αᵢₛ pᵢ`. -/
@[expose] def symanzikVector (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (z : Fin (m + 1) → ℝ) : Fin L → Fin 4 → ℝ :=
  fun s μ => ∑ i, z i * α i s * p i μ

/-- The remainder `V(z) = ∑ᵢ zᵢ (Mᵢ² + pᵢ·pᵢ) - ∑ₛₜ (A(z)⁻¹)ₛₜ Bₛ(z)·Bₜ(z)` (Minkowski
products); it is `F/U` for the second Symanzik polynomial `F`. -/
@[expose] noncomputable def symanzikV (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (z : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, z i * (M i ^ 2 + Minkowski.dot (p i) (p i)) -
    ∑ s, ∑ t, (symanzikMatrix α z)⁻¹ s t *
      Minkowski.dot (symanzikVector α p z s) (symanzikVector α p z t)

/-- The loop momenta with energies `t` and spatial components `v`, as in the joint energy-first
integral. -/
@[expose] def loopMomenta (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : Fin L → Fin 4 → ℝ :=
  fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ)

/-- The coefficient vector `βₛ = ∑ᵢ zᵢ αᵢₛ qᵢ` of a column `q`. -/
@[expose] def coefVec (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ) (q : Fin (m + 1) → ℝ) :
    Fin L → ℝ :=
  fun s => ∑ i, z i * α i s * q i

/-- The remainder `∑ᵢ zᵢ qᵢ² - βᵀ A⁻¹ β` of completing the square for one column `q`. -/
@[expose] noncomputable def remainder (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, z i * q i ^ 2 - coefVec α z q ⬝ᵥ (symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q

/-- The energy shift `τ = A⁻¹ b⁰`. -/
@[expose] noncomputable def energyShift (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (z : Fin (m + 1) → ℝ) : Fin L → ℝ :=
  (symanzikMatrix α z)⁻¹ *ᵥ coefVec α z (fun i => p i 0)

/-- The spatial shift `σ = A⁻¹ b⃗`, componentwise. -/
@[expose] noncomputable def spatialShift (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (z : Fin (m + 1) → ℝ) : Fin L → Fin 3 → ℝ :=
  fun s c => ((symanzikMatrix α z)⁻¹ *ᵥ coefVec α z (fun i => p i c.succ)) s

private theorem quadForm_eq_sum_dotProduct (A : Matrix (Fin L) (Fin L) ℝ)
    (v : Fin L → Fin 3 → ℝ) :
    quadForm A v = ∑ c : Fin 3, (fun s => v s c) ⬝ᵥ A *ᵥ (fun s => v s c) := by
  rw [Spatial.quadForm_eq_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3)) (t := Finset.univ (α := Fin L))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3)) (t := Finset.univ (α := Fin L))]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem symanzikMatrix_isSymm (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ) :
    (symanzikMatrix α z).IsSymm := by
  ext s t
  simp only [transpose_apply, symanzikMatrix, of_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑ᵢ zᵢ (αᵢ·y + qᵢ)² = yᵀ A y + 2 β·y + ∑ᵢ zᵢ qᵢ²`. -/
private theorem sum_mul_sq_eq (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → ℝ) (y : Fin L → ℝ) :
    ∑ i, z i * (∑ s, α i s * y s + q i) ^ 2 =
      y ⬝ᵥ symanzikMatrix α z *ᵥ y + 2 * (coefVec α z q ⬝ᵥ y) + ∑ i, z i * q i ^ 2 := by
  simp only [dotProduct, mulVec, symanzikMatrix, coefVec, of_apply]
  have hquad : (∑ s, y s * ∑ t, (∑ i, z i * α i s * α i t) * y t) =
      ∑ i, z i * (∑ s, α i s * y s) ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))
      (t := Finset.univ (α := Fin (m + 1)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have hlin : (∑ s, (∑ i, z i * α i s * q i) * y s) =
      ∑ i, (∑ s, α i s * y s) * (z i * q i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hquad, hlin, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form of `A(z)` is `∑ᵢ zᵢ (αᵢ·y)²`. -/
private theorem dotProduct_symanzikMatrix_mulVec (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ)
    (y : Fin L → ℝ) :
    y ⬝ᵥ symanzikMatrix α z *ᵥ y = ∑ i, z i * (∑ s, α i s * y s) ^ 2 := by
  have := sum_mul_sq_eq α z 0 y
  simp only [Pi.zero_apply, add_zero] at this
  rw [this]
  simp [coefVec, dotProduct]

/-- Completing the square: `(y + A⁻¹β)ᵀ A (y + A⁻¹β) = yᵀAy + 2 β·y + βᵀA⁻¹β`. -/
private theorem dotProduct_mulVec_add_inv {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.IsSymm)
    (hdet : IsUnit A.det) (y β : Fin L → ℝ) :
    (y + A⁻¹ *ᵥ β) ⬝ᵥ A *ᵥ (y + A⁻¹ *ᵥ β) = y ⬝ᵥ A *ᵥ y + 2 * (β ⬝ᵥ y) + β ⬝ᵥ A⁻¹ *ᵥ β := by
  have h1 : A *ᵥ (A⁻¹ *ᵥ β) = β := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h2 : (A⁻¹ *ᵥ β) ⬝ᵥ A *ᵥ y = β ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, h1]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2,
    dotProduct_comm (A⁻¹ *ᵥ β) β, dotProduct_comm y β]
  ring

/-- `∑ᵢ zᵢ (αᵢ·y + qᵢ)² = (y + A⁻¹β)ᵀ A (y + A⁻¹β) + (∑ᵢ zᵢ qᵢ² - βᵀA⁻¹β)`. -/
private theorem sum_mul_sq_eq_shift (α : Fin (m + 1) → Fin L → ℝ) (z : Fin (m + 1) → ℝ)
    (hdet : symanzikU α z ≠ 0) (q : Fin (m + 1) → ℝ) (y : Fin L → ℝ) :
    ∑ i, z i * (∑ s, α i s * y s + q i) ^ 2 =
      (y + (symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q) ⬝ᵥ symanzikMatrix α z *ᵥ
          (y + (symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q) + remainder α z q := by
  rw [dotProduct_mulVec_add_inv (symanzikMatrix_isSymm α z) (isUnit_iff_ne_zero.mpr hdet),
    sum_mul_sq_eq, remainder]
  ring

private theorem remainder_nonneg (α : Fin (m + 1) → Fin L → ℝ) {z : Fin (m + 1) → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hdet : symanzikU α z ≠ 0) (q : Fin (m + 1) → ℝ) :
    0 ≤ remainder α z q := by
  have h := sum_mul_sq_eq_shift α z hdet q (-((symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q))
  rw [neg_add_cancel, zero_dotProduct, zero_add] at h
  rw [← h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)

private theorem remainder_le (α : Fin (m + 1) → Fin L → ℝ) {z : Fin (m + 1) → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hdet : symanzikU α z ≠ 0) (q : Fin (m + 1) → ℝ) :
    remainder α z q ≤ ∑ i, z i * q i ^ 2 := by
  have h := sum_mul_sq_eq_shift α z hdet q 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hq : 0 ≤ ((symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q) ⬝ᵥ
      symanzikMatrix α z *ᵥ ((symanzikMatrix α z)⁻¹ *ᵥ coefVec α z q) := by
    rw [dotProduct_symanzikMatrix_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)
  linarith

/-- The remainder in components: `V = ∑ᵢ zᵢ Mᵢ² - R(p⁰) + ∑_c R(p^c)`. -/
private theorem symanzikV_eq (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (z : Fin (m + 1) → ℝ) :
    symanzikV α p M z = ∑ i, z i * M i ^ 2 - remainder α z (fun i => p i 0) +
      ∑ c : Fin 3, remainder α z (fun i => p i c.succ) := by
  have h1 : ∑ i, z i * (M i ^ 2 + Minkowski.dot (p i) (p i)) =
      ∑ i, z i * M i ^ 2 - ∑ i, z i * p i 0 ^ 2 + ∑ c : Fin 3, ∑ i, z i * p i c.succ ^ 2 := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [minkowski_dot_self]
    simp only [Fin.sum_univ_three]
    ring
  rw [symanzikV, h1]
  let B := symanzikVector α p z
  let C := (symanzikMatrix α z)⁻¹
  have hb (μ : Fin 4) :
      coefVec α z (fun i => p i μ) ⬝ᵥ C *ᵥ coefVec α z (fun i => p i μ) =
        ∑ s, ∑ t, C s t * (B s μ * B t μ) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
      change B s μ * (C s t * B t μ) = _
      ring
  have hc : (∑ c : Fin 3, ∑ s, ∑ t, C s t * (B s c.succ * B t c.succ)) =
      ∑ s, ∑ t, ∑ c : Fin 3, C s t * (B s c.succ * B t c.succ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
  change _ - (∑ s, ∑ t, C s t * Minkowski.dot (B s) (B t)) = _
  simp only [minkowski_dot_eq, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, remainder, Finset.sum_sub_distrib]
  dsimp only [C] at hb hc ⊢
  simp_rw [hb, hc]
  ring

/-- **Completing the square.** For barycentric `z` with `U(z) ≠ 0`, the combined denominator is
`∑ᵢ zᵢ Dᵢ = -(t + τ)ᵀ A (t + τ) + ((v + σ)ᵀ A (v + σ) + V - iε)`. -/
theorem sum_mul_lineDenom_eq (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) {z : Fin (m + 1) → ℝ} (hz1 : ∑ i, z i = 1)
    (hdet : symanzikU α z ≠ 0) (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    ∑ i, (z i : ℂ) * lineDenom α p M ε i (loopMomenta t v) =
      -(((t + energyShift α p z) ⬝ᵥ symanzikMatrix α z *ᵥ (t + energyShift α p z) : ℝ) : ℂ) +
        (((quadForm (symanzikMatrix α z) (v + spatialShift α p z) : ℝ) : ℂ) +
          (((symanzikV α p M z : ℝ) : ℂ) - (ε : ℂ) * I)) := by
  -- the real part
  have hk0 : ∀ i, lineMomentum α p i (loopMomenta t v) 0 = ∑ s, α i s * t s + p i 0 := by
    intro i; simp [lineMomentum, loopMomenta]
  have hkc : ∀ i (c : Fin 3), lineMomentum α p i (loopMomenta t v) c.succ =
      ∑ s, α i s * v s c + p i c.succ := by
    intro i c; simp [lineMomentum, loopMomenta]
  have hreal : ∑ i, z i * (Minkowski.dot (lineMomentum α p i (loopMomenta t v))
      (lineMomentum α p i (loopMomenta t v)) + M i ^ 2) =
      -((t + energyShift α p z) ⬝ᵥ symanzikMatrix α z *ᵥ (t + energyShift α p z)) +
        (quadForm (symanzikMatrix α z) (v + spatialShift α p z) + symanzikV α p M z) := by
    have he := sum_mul_sq_eq_shift α z hdet (fun i => p i 0) t
    have hs : ∀ c : Fin 3, ∑ i, z i * (∑ s, α i s * v s c + p i c.succ) ^ 2 =
        (fun s => (v + spatialShift α p z) s c) ⬝ᵥ symanzikMatrix α z *ᵥ
          (fun s => (v + spatialShift α p z) s c) + remainder α z (fun i => p i c.succ) := by
      intro c
      exact sum_mul_sq_eq_shift α z hdet (fun i => p i c.succ) (fun s => v s c)
    have hsum : ∑ i, z i * (Minkowski.dot (lineMomentum α p i (loopMomenta t v))
        (lineMomentum α p i (loopMomenta t v)) + M i ^ 2) =
        -∑ i, z i * (∑ s, α i s * t s + p i 0) ^ 2 +
          ∑ c : Fin 3, ∑ i, z i * (∑ s, α i s * v s c + p i c.succ) ^ 2 +
            ∑ i, z i * M i ^ 2 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [minkowski_dot_self, hk0]
      simp only [hkc, Fin.sum_univ_three]
      ring
    rw [hsum, he, symanzikV_eq]
    simp only [hs, quadForm_eq_sum_dotProduct, energyShift, Finset.sum_add_distrib]
    ring
  have hz1' : ∑ i, (z i : ℂ) = 1 := by exact_mod_cast hz1
  have hc : ∑ i, (z i : ℂ) * lineDenom α p M ε i (loopMomenta t v) =
      ((∑ i, z i * (Minkowski.dot (lineMomentum α p i (loopMomenta t v))
        (lineMomentum α p i (loopMomenta t v)) + M i ^ 2) : ℝ) : ℂ) -
          (∑ i, (z i : ℂ)) * ((ε : ℂ) * I) := by
    simp only [lineDenom, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    push_cast
    rfl
  rw [hc, hreal, hz1']
  push_cast
  ring

/-- The denominators at the loop momenta `(t, v)`, explicitly. -/
theorem lineDenom_loopMomenta_loopParam (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (ε : ℝ) (i : Fin (m + 1)) (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    lineDenom α p M ε i (loopMomenta t v) =
      ((-(∑ s, α i s * t s + p i 0) ^ 2 + ∑ c : Fin 3, (∑ s, α i s * v s c + p i c.succ) ^ 2 +
        M i ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I := by
  have hk0 : lineMomentum α p i (loopMomenta t v) 0 = ∑ s, α i s * t s + p i 0 := by
    simp [lineMomentum, loopMomenta]
  have hkc : ∀ c : Fin 3, lineMomentum α p i (loopMomenta t v) c.succ =
      ∑ s, α i s * v s c + p i c.succ := by
    intro c; simp [lineMomentum, loopMomenta]
  rw [lineDenom, minkowski_dot_self, hk0]
  simp only [hkc]

/-! ### Bounds on the remainders -/

/-- On the simplex, `|V(z)| ≤ ∑ᵢ (Mᵢ² + ∑_μ (pᵢ^μ)²)`. -/
theorem abs_symanzikV_le (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) {z : Fin (m + 1) → ℝ} (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hdet : symanzikU α z ≠ 0) :
    |symanzikV α p M z| ≤ ∑ i, (M i ^ 2 + ∑ μ, p i μ ^ 2) := by
  have hzle : ∀ i, z i ≤ 1 := fun i => by
    rw [← hz1]
    exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  have hle : ∀ q : Fin (m + 1) → ℝ, ∑ i, z i * q i ^ 2 ≤ ∑ i, q i ^ 2 := fun q =>
    Finset.sum_le_sum fun i _ => by nlinarith [hz i, hzle i, sq_nonneg (q i)]
  have hnn : ∀ q : Fin (m + 1) → ℝ, 0 ≤ ∑ i, z i * q i ^ 2 := fun q =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)
  have r0 := remainder_nonneg α hz hdet (fun i => p i 0)
  have r0' := remainder_le α hz hdet (fun i => p i 0)
  have rc := fun c : Fin 3 => remainder_nonneg α hz hdet (fun i => p i c.succ)
  have rc' := fun c : Fin 3 => remainder_le α hz hdet (fun i => p i c.succ)
  have hM := hle M
  have hM0 := hnn M
  have h0 := hle (fun i => p i 0)
  have hc := fun c : Fin 3 => hle (fun i => p i c.succ)
  have htot : ∑ i, (M i ^ 2 + ∑ μ, p i μ ^ 2) = ∑ i, M i ^ 2 + ∑ i, p i 0 ^ 2 +
      ∑ c : Fin 3, ∑ i, p i c.succ ^ 2 := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    ring
  rw [symanzikV_eq, htot, abs_le]
  simp only [Fin.sum_univ_three] at *
  have := rc 0; have := rc 1; have := rc 2
  have := rc' 0; have := rc' 1; have := rc' 2
  have := hc 0; have := hc 1; have := hc 2
  constructor <;> nlinarith

/-- At fixed spatial momenta, the real part of the shifted constant is bounded on the simplex:
`|(v + σ)ᵀ A (v + σ) + V| ≤ ∑ᵢ ((pᵢ⁰)² + Mᵢ² + ∑_c (αᵢ·v_c + pᵢ^c)²)`. -/
theorem abs_re_shifted_le_loopParam (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) {z : Fin (m + 1) → ℝ} (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hdet : symanzikU α z ≠ 0) (v : Fin L → Fin 3 → ℝ) :
    |quadForm (symanzikMatrix α z) (v + spatialShift α p z) + symanzikV α p M z| ≤
      ∑ i, (p i 0 ^ 2 + M i ^ 2 + ∑ c : Fin 3, (∑ s, α i s * v s c + p i c.succ) ^ 2) := by
  have hzle : ∀ i, z i ≤ 1 := fun i => by
    rw [← hz1]
    exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  have hle : ∀ q : Fin (m + 1) → ℝ, ∑ i, z i * q i ^ 2 ≤ ∑ i, q i ^ 2 := fun q =>
    Finset.sum_le_sum fun i _ => by nlinarith [hz i, hzle i, sq_nonneg (q i)]
  have hnn : ∀ q : Fin (m + 1) → ℝ, 0 ≤ ∑ i, z i * q i ^ 2 := fun q =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)
  -- `(v + σ)ᵀ A (v + σ) + ∑_c R_c = ∑_c ∑ᵢ zᵢ (αᵢ·v_c + pᵢ^c)²`
  have hs : quadForm (symanzikMatrix α z) (v + spatialShift α p z) +
      ∑ c : Fin 3, remainder α z (fun i => p i c.succ) =
      ∑ c : Fin 3, ∑ i, z i * (∑ s, α i s * v s c + p i c.succ) ^ 2 := by
    rw [quadForm_eq_sum_dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_mul_sq_eq_shift α z hdet (fun i => p i c.succ) (fun s => v s c)]
    rfl
  have r0 := remainder_nonneg α hz hdet (fun i => p i 0)
  have r0' := remainder_le α hz hdet (fun i => p i 0)
  have hM := hle M
  have hM0 := hnn M
  have h0 := hle (fun i => p i 0)
  have hc : ∀ c : Fin 3, ∑ i, z i * (∑ s, α i s * v s c + p i c.succ) ^ 2 ≤
      ∑ i, (∑ s, α i s * v s c + p i c.succ) ^ 2 := fun c => hle _
  have hc0 : ∀ c : Fin 3, 0 ≤ ∑ i, z i * (∑ s, α i s * v s c + p i c.succ) ^ 2 :=
    fun c => hnn _
  have htot : ∑ i, (p i 0 ^ 2 + M i ^ 2 + ∑ c : Fin 3, (∑ s, α i s * v s c + p i c.succ) ^ 2) =
      ∑ i, p i 0 ^ 2 + ∑ i, M i ^ 2 +
        ∑ c : Fin 3, ∑ i, (∑ s, α i s * v s c + p i c.succ) ^ 2 := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  have hV := symanzikV_eq α p M z
  rw [htot, abs_le]
  simp only [Fin.sum_univ_three] at *
  have := hc 0; have := hc 1; have := hc 2
  have := hc0 0; have := hc0 1; have := hc0 2
  constructor <;> nlinarith

/-! ### Positive definiteness on the interior -/

theorem posDef_symanzikMatrix (α : Fin (m + 1) → Fin L → ℝ) {z : Fin (m + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0) :
    (symanzikMatrix α z).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun y hy => ?_⟩
  · ext s t
    simp only [conjTranspose_apply, star_trivial, symanzikMatrix, of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [star_trivial, dotProduct_symanzikMatrix_mulVec]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hz i).le (sq_nonneg _)) ?_
    have h : ∃ i, (∑ s, α i s * y s) ≠ 0 := by
      by_contra! h
      exact hy (hspan y h)
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_univ _, mul_pos (hz i) (sq_pos_of_ne_zero hi)⟩

end QED.Integration.LoopParam
