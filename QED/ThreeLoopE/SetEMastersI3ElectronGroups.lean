/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronBoundary

/-!
# Grouped electron poles

The coefficients of 1/f, 1/(f+q) and 1/(f-p) are grouped before taking
derivatives or endpoint limits.
-/

public section

open Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The coefficient of the pole at zero, with the sign extracted. -/
@[expose] noncomputable def i3eElectronGroupP (c e f : ℝ) : ℝ :=
  i3eElectronColumn c e f .a + i3eElectronColumn c e f .c

/-- The coefficient at -q, with the sign extracted. -/
@[expose] noncomputable def i3eElectronGroupQ (c e f : ℝ) : ℝ :=
  i3eElectronColumn c e f .b + i3eElectronColumn c e f .d -
    (c / (c + e)) * i3eElectronBoundary c e f

/-- The coefficient of the removable pole at p. -/
@[expose] noncomputable def i3eElectronGroupR (c e f : ℝ) : ℝ :=
  i3eElectronColumn c e f .c + i3eElectronColumn c e f .d

/-- The grouped column formula for the electron integrand. -/
theorem i3eElectronPartialFractions_eq_groups {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) :
    let p := c / e
    let q := c * e / (c + e)
    i3eElectronPartialFractions c e f =
      (-(i3eElectronGroupP c e f / f) - i3eElectronGroupQ c e f / (f + q) +
        i3eElectronGroupR c e f / (f - p)) / (c * e) := by
  intro p q
  let δ := i3VDel c e f
  let j := δ / e
  let a := c + e + e ^ 2
  let A := (j, c + f - j)
  let B := ((c + e) * j, δ - (c + e) * j)
  let C := (j, c + f - j + f ^ 2)
  let D := (a * j, (1 + e + f) * δ - a * j)
  let R : ℝ × ℝ := (0, 1)
  let N := fun (P Q : ℝ × ℝ) => Q.2 * i3ePhotonQuotient P.1 P.2 Q.1 Q.2
  let F := fun i =>
    (i3eElectronIntercept c e f i, i3eElectronEnd c e f i - i3eElectronIntercept c e f i)
  have hA : F .a = A := by simp only [F, A, i3eElectronIntercept, i3eInterceptFactor,
    i3eElectronEnd, one_mul, j, δ]
  have hB : F .b = B := rfl
  have hC : F .c = C := by
    change (1 * j, c + f + f ^ 2 - 1 * j) = (j, c + f - j + f ^ 2)
    simp only [one_mul]
    congr 1
    ring
  have hD : F .d = D := rfl
  have hM (i k : I3eElectronFactor) : N (F i) (F k) = i3eElectronMoment c e f i k :=
    i3eElectronMoment_eq_quotient hc he hf hne i k
  have hR (k : I3eElectronFactor) : N R (F k) = i3eElectronMomentR c e f k :=
    i3eElectronMomentR_eq_quotient hc he hf hne k
  have hδeq : δ = (c + e) * (f + q) := i3e_delta_factor (add_pos hc he).ne'
  have hconst : c / δ = (c / (c + e)) / (f + q) := by rw [hδeq, div_mul_eq_div_div]
  change (c / δ * i3eCompactPhoton c e f 1 -
    (3 * N A A + N B A - 3 * N C A - N R A) / f -
    (-4 * N B B + 3 * N D B + N R B) / (f + q) +
    ((f - p)⁻¹ - f⁻¹) * (-4 * N A C + 4 * N C C - N D C + N R C) +
    ((f - p)⁻¹ - (f + q)⁻¹) * (4 * N B D - 3 * N D D - N R D)) / (c * e) = _
  rw [← hA, ← hB, ← hC, ← hD, hconst, ← i3eElectronBoundary_eq_compact hc he hf]
  simp only [hM, hR, i3eElectronGroupP, i3eElectronGroupQ, i3eElectronGroupR, i3eElectronColumn]
  ring

/-- The derivative of the first grouped coefficient. -/
theorem hasDerivAt_i3eElectronGroupP {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (fun y => i3eElectronGroupP (x * (1 - x)) e y)
      (i3eElectronColumnRate x e f .a + i3eElectronColumnRate x e f .c) f :=
  (hasDerivAt_i3eElectronColumn hx he hf hne .a).add
    (hasDerivAt_i3eElectronColumn hx he hf hne .c)

/-- The derivative of the second grouped coefficient. -/
theorem hasDerivAt_i3eElectronGroupQ {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    let c := x * (1 - x)
    let r := (c + f)⁻¹
    let s := (f + x)⁻¹ + (f + (1 - x))⁻¹
    let v := (f + c * e / (c + e))⁻¹
    let t := (1 + e + f)⁻¹
    HasDerivAt (fun y => i3eElectronGroupQ c e y)
      (i3eElectronColumnRate x e f .b + i3eElectronColumnRate x e f .d -
        (c / (c + e)) * (i3eElectronBoundaryLog c e f * (r - 2 * s + 2 * v - 2 * t) +
          (r + t - s) * i3eElectronBoundaryFactor c e f)) f := by
  intro c r s v t
  exact ((hasDerivAt_i3eElectronColumn hx he hf hne .b).add
    (hasDerivAt_i3eElectronColumn hx he hf hne .d)).sub
    ((hasDerivAt_i3eElectronBoundary hx he hf).const_mul (c / (c + e)))

/-- The derivative of the coefficient at the removable pole. -/
theorem hasDerivAt_i3eElectronGroupR {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (fun y => i3eElectronGroupR (x * (1 - x)) e y)
      (i3eElectronColumnRate x e f .c + i3eElectronColumnRate x e f .d) f :=
  (hasDerivAt_i3eElectronColumn hx he hf hne .c).add
    (hasDerivAt_i3eElectronColumn hx he hf hne .d)

end QED.ThreeLoopE
