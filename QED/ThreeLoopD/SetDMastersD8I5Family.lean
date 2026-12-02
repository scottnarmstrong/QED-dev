/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8UnitPowers

/-!
# Symanzik polynomials for the triangle with an attached bubble in I₅

The active order is the two triangle photons, the outer electron, the
triangle electron, and the two massive bubble lines.
-/

public section

open MeasureTheory Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

/-- The factorized homogeneous I₅ family. -/
@[expose]
noncomputable def d8I5Family : FeynmanFamily 6 :=
  let a : MvPolynomial (Fin 6) ℝ := X 0
  let b := X 1
  let c := X 2
  let h := X 3
  let p := X 4
  let q := X 5
  let L := a + b + h
  let S := p + q
  let U := S * (L * c + a * (b + h)) + L * p * q
  ⟨3, U, U * S + S * (h ^ 2 * (c + a) + L * c ^ 2 + 2 * c * a * h) + p * q * h ^ 2⟩

theorem d8I5Family_homogeneous : d8I5Family.IsHomogeneous := by
  let a := isHomogeneous_X (σ := Fin 6) ℝ 0
  let b := isHomogeneous_X (σ := Fin 6) ℝ 1
  let c := isHomogeneous_X (σ := Fin 6) ℝ 2
  let h := isHomogeneous_X (σ := Fin 6) ℝ 3
  let p := isHomogeneous_X (σ := Fin 6) ℝ 4
  let q := isHomogeneous_X (σ := Fin 6) ℝ 5
  let L := (a.add b).add h
  let S := p.add q
  let U := (S.mul ((L.mul c).add (a.mul (b.add h)))).add ((L.mul p).mul q)
  have h2 : (2 : MvPolynomial (Fin 6) ℝ).IsHomogeneous 0 := by
    simpa only [map_ofNat] using (isHomogeneous_C (σ := Fin 6) (2 : ℝ))
  have H := ((h2.mul c).mul a).mul h
  exact ⟨U, ((U.mul S).add (S.mul (((h.pow 2).mul (c.add a)).add
    (L.mul (c.pow 2)) |>.add H))).add ((p.mul q).mul (h.pow 2))⟩

/-- The determinant in the six active coordinates. -/
@[expose]
def d8I5U (x : Fin 6 → ℝ) : ℝ :=
  (x 4 + x 5) * ((x 0 + x 1 + x 3) * x 2 + x 0 * (x 1 + x 3)) +
    (x 0 + x 1 + x 3) * x 4 * x 5

theorem d8I5Family_evalU (x : Fin 6 → ℝ) : eval x d8I5Family.U = d8I5U x := by
  simp only [d8I5Family, d8I5U, map_add, map_mul, eval_X]

theorem d8I5Family_evalF (x : Fin 6 → ℝ) :
    eval x d8I5Family.F = d8I5U x * (x 4 + x 5) +
      (x 4 + x 5) * (x 3 ^ 2 * (x 2 + x 0) + (x 0 + x 1 + x 3) * x 2 ^ 2 +
        2 * x 2 * x 0 * x 3) + x 4 * x 5 * x 3 ^ 2 := by
  simp only [d8I5Family, d8I5U, map_add, map_mul, map_pow, map_ofNat, eval_X]

theorem d8I5Family_U_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I5Family.U := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hh := hx 3
  have hp := hx 4
  have hq := hx 5
  rw [d8I5Family_evalU, d8I5U]
  positivity

theorem d8I5Family_F_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I5Family.F := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hh := hx 3
  have hp := hx 4
  have hq := hx 5
  have hu : 0 < d8I5U x := by rw [← d8I5Family_evalU]; exact d8I5Family_U_pos x hx
  rw [d8I5Family_evalF]
  positivity

/-- The same determinant and numerator in the Gaussian factors. -/
theorem d8I5Family_eval_form {x : Fin 6 → ℝ} (hx : ∀ i, 0 < x i) :
    let a := x 0
    let b := x 1
    let c := x 2
    let h := x 3
    let p := x 4
    let q := x 5
    let L := a + b + h
    let S := p + q
    let T := c + a * (b + h) / L + p * q / S
    d8I5U x = S * L * T ∧ eval x d8I5Family.F / d8I5U x =
      S + h ^ 2 / L + (c + a * h / L) ^ 2 / T := by
  dsimp only
  let a := x 0
  let b := x 1
  let c := x 2
  let h := x 3
  let p := x 4
  let q := x 5
  let L := a + b + h
  let S := p + q
  let T := c + a * (b + h) / L + p * q / S
  have hL : 0 < L := add_pos (add_pos (hx 0) (hx 1)) (hx 3)
  have hS : 0 < S := add_pos (hx 4) (hx 5)
  have hT : 0 < T := add_pos (add_pos (hx 2)
    (div_pos (mul_pos (hx 0) (add_pos (hx 1) (hx 3))) hL))
    (div_pos (mul_pos (hx 4) (hx 5)) hS)
  change d8I5U x = S * L * T ∧ _ = S + h ^ 2 / L + (c + a * h / L) ^ 2 / T
  have hU : d8I5U x = S * L * T := by
    change S * (L * c + a * (b + h)) + L * p * q = S * L * T
    dsimp [T]
    field_simp [hS.ne', hL.ne']
  refine ⟨hU, ?_⟩
  rw [d8I5Family_evalF, hU]
  change ((S * L * T) * S + S * (h ^ 2 * (c + a) + L * c ^ 2 + 2 * c * a * h) +
    p * q * h ^ 2) / (S * L * T) = _
  field_simp [hS.ne', hL.ne', hT.ne']
  dsimp only [T]
  field_simp [hS.ne', hL.ne']
  dsimp only [L]
  ring

end QED.ThreeLoopD
