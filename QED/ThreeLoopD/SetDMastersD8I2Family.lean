/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2Def
public import QED.DimReg.TwoLoopBridgeLP
import QED.DimReg.BetaPrimeNested

/-!
# The Symanzik polynomials of the I₂ face

The order is the first two massive triangle coordinates, the remaining
massive line, the two photons, and the last triangle coordinate.
On the section where the triangle coordinates sum to one, the polynomials
reduce to those in `QED/ThreeLoopD/SetDMastersI2Def.lean`.
-/

public section

open Complex MvPolynomial QED.DimReg

namespace QED.ThreeLoopD

/-- The projective family of the I₂ label. -/
@[expose]
noncomputable def d8I2Family : FeynmanFamily 6 :=
  let a : MvPolynomial (Fin 6) ℝ := X 0
  let w := X 1
  let z := X 2
  let p := X 3
  let q := X 4
  let b := X 5
  let t := a + w + b
  let first := t * (p * q + q * z + z * p) +
    p * (a * b + b * w) + q * (a * b + a * w) + z * (a * w + b * w) + a * b * w
  ⟨3, first, t * first + z ^ 2 * (t * (p + q) + w * (a + b))⟩

theorem d8I2Family_homogeneous : d8I2Family.IsHomogeneous := by
  let a := isHomogeneous_X (σ := Fin 6) ℝ 0
  let w := isHomogeneous_X (σ := Fin 6) ℝ 1
  let z := isHomogeneous_X (σ := Fin 6) ℝ 2
  let p := isHomogeneous_X (σ := Fin 6) ℝ 3
  let q := isHomogeneous_X (σ := Fin 6) ℝ 4
  let b := isHomogeneous_X (σ := Fin 6) ℝ 5
  let t := (a.add w).add b
  have U : d8I2Family.U.IsHomogeneous 3 :=
    ((((t.mul (((p.mul q).add (q.mul z)).add (z.mul p))).add
      (p.mul ((a.mul b).add (b.mul w)))).add
      (q.mul ((a.mul b).add (a.mul w)))).add
      (z.mul ((a.mul w).add (b.mul w)))).add ((a.mul b).mul w)
  exact ⟨U, (t.mul U).add ((z.pow 2).mul ((t.mul (p.add q)).add (w.mul (a.add b))))⟩

/-- The value of the homogeneous determinant at the six Schwinger parameters. -/
theorem d8I2Family_evalU (x : Fin 6 → ℝ) :
    eval x d8I2Family.U =
      (x 0 + x 1 + x 5) * (x 3 * x 4 + x 4 * x 2 + x 2 * x 3) +
        x 3 * (x 0 * x 5 + x 5 * x 1) + x 4 * (x 0 * x 5 + x 0 * x 1) +
        x 2 * (x 0 * x 1 + x 5 * x 1) + x 0 * x 5 * x 1 := by
  simp only [d8I2Family, map_add, map_mul, eval_X]

/-- The on-shell second polynomial is the mass sum times the determinant plus the
quadratic correction from the on-shell line. -/
theorem d8I2Family_evalF (x : Fin 6 → ℝ) :
    eval x d8I2Family.F = (x 0 + x 1 + x 5) * eval x d8I2Family.U +
      x 2 ^ 2 * ((x 0 + x 1 + x 5) * (x 3 + x 4) + x 1 * (x 0 + x 5)) := by
  simp only [d8I2Family, map_add, map_mul, map_pow, eval_X]

theorem d8I2Family_U_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I2Family.U := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  rw [d8I2Family_evalU]
  positivity

theorem d8I2Family_F_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I2Family.F := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  have hU := d8I2Family_U_pos x hx
  rw [d8I2Family_evalF]
  positivity

/-- The unit-index projective kernel as a function of barycentric coordinates. -/
@[expose]
noncomputable def d8I2Projective (ε : ℂ) (x : Fin 6 → ℝ) : ℂ :=
  (eval x d8I2Family.U : ℂ) ^ (-2 + 4 * ε) * (eval x d8I2Family.F : ℂ) ^ (-3 * ε)

/-- The unit-index projective kernel has degree minus six. -/
theorem d8I2Projective_smul (ε : ℂ) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (t : ℝ) (ht : 0 < t) :
    d8I2Projective ε (t • x) = (t ^ (5 + 1 : ℕ))⁻¹ • d8I2Projective ε x := by
  unfold d8I2Projective
  change _ = (t ^ (6 : ℕ))⁻¹ • _
  have hU := d8I2Family_U_pos x hx
  have hF := d8I2Family_F_pos x hx
  have hP := d8I2Family_homogeneous
  have hU' : d8I2Family.U.IsHomogeneous 3 := hP.1
  have hF' : d8I2Family.F.IsHomogeneous 4 := hP.2
  rw [LPChange.eval_smul_of_isHomogeneous hU', LPChange.eval_smul_of_isHomogeneous hF',
    cpow_ofReal_mul (pow_nonneg ht.le _) hU.le,
    cpow_ofReal_mul (pow_nonneg ht.le _) hF.le, Complex.real_smul]
  have h : ((t ^ 3 : ℝ) : ℂ) ^ (-2 + 4 * ε) * ((t ^ 4 : ℝ) : ℂ) ^ (-3 * ε) =
      (((t ^ 6 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [LPChange.cpow_ofReal_pos (pow_pos ht 3), LPChange.cpow_ofReal_pos (pow_pos ht 4),
      ← Complex.exp_add, Real.log_pow, Real.log_pow, ofReal_inv, ofReal_pow,
      ← cpow_natCast, ← cpow_neg, LPChange.cpow_ofReal_pos ht]
    congr 1
    push_cast
    ring
  linear_combination ((eval x d8I2Family.U : ℂ) ^ (-2 + 4 * ε) *
    (eval x d8I2Family.F : ℂ) ^ (-3 * ε)) * h

/-- On the triangle section the determinant is the first polynomial in the I₂ definition. -/
theorem d8I2Family_evalU_section (x w z p q : ℝ) :
    eval (![ (1 - w) * x, w, z, p, q, (1 - w) * (1 - x)] : Fin 6 → ℝ) d8I2Family.U =
      i2U x w z p q := by
  rw [d8I2Family_evalU]
  simp [i2U, i2LineA, i2LineB, i2LineC]
  ring

/-- On the triangle section the second polynomial agrees with the I₂ definition. -/
theorem d8I2Family_evalF_section (x w z p q : ℝ) :
    eval (![ (1 - w) * x, w, z, p, q, (1 - w) * (1 - x)] : Fin 6 → ℝ) d8I2Family.F =
      i2F x w z p q := by
  rw [d8I2Family_evalF, d8I2Family_evalU_section]
  change ((1 - w) * x + w + (1 - w) * (1 - x)) * i2U x w z p q +
    z ^ 2 * (((1 - w) * x + w + (1 - w) * (1 - x)) * (p + q) +
      w * ((1 - w) * x + (1 - w) * (1 - x))) = _
  unfold i2F i2LineA i2LineB
  ring

end QED.ThreeLoopD
