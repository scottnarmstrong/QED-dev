/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhotonPartial

/-!
# Four last-photon log rows and their rational weights

Index the four log quotients and give their rational coefficients
in terms of the affine table. The first is the centered determinant
term. The three other weights have only negative poles.
-/

public section

open Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The order of the four factors in each log quotient. -/
@[expose] def i1FourPhotonLogIndex (row i : Fin 4) : Fin 14 :=
  ![![0,6,2,4],![1,7,3,5],![2,7,3,6],![4,7,5,6]] row i

/-- The first two factors are in the numerator and the last two in the denominator. -/
@[expose] def i1FourPhotonLogSign (i : Fin 4) : ℝ := ![1,1,-1,-1] i

/-- The four rational weights in the last photon. -/
@[expose] noncomputable def i1FourPhotonRational (y : Fin 8 → ℝ) (row : Fin 4) (x : ℝ) : ℝ :=
  let v (i : Fin 14) := i1LastValue y i x
  ![(v 0)^2/(2*(v 8)^2*v 10*v 11), -(v 1)^2/(2*(v 9)^2*v 10*v 11),
    v 10/(2*v 11*(v 12)^2), v 11/(2*v 10*(v 13)^2)] row

/-- The four affine logarithm combinations. -/
@[expose] noncomputable def i1FourPhotonLog (y : Fin 8 → ℝ) (row : Fin 4) (x : ℝ) : ℝ :=
  ∑ i, i1FourPhotonLogSign i * log (i1LastValue y (i1FourPhotonLogIndex row i) x)

/-- The four-term algebra using the last-photon table. -/
theorem i1TwoPhotonKernel_eq_fourAffine {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {x : ℝ} (hx : 0 < x) (hN : i1LastValue y 8 x ≠ 0) :
    i1TwoPhotonKernel (Function.update y 7 x) =
      ∑ row, i1FourPhotonRational y row x * i1FourPhotonLog y row x := by
  let t := Function.update y 7 x
  let v (i : Fin 14) := i1LastValue y i x
  have H (i : Fin 14) : i1LastOriginal t i = v i := i1LastOriginal_update y i x
  have hN' : (i1RawQ t).1 ≠ 0 := by
    change i1LastOriginal t 8 ≠ 0
    rwa [H]
  have hP (i : Fin 14) (hi : i ≠ 8) := (i1LastValue_pos h0 h1 h2 h3 h4 i hi hx.le).ne'
  have he (i j k l : Fin 14) (hi : i ≠ 8) (hj : j ≠ 8) (hk : k ≠ 8) (hl : l ≠ 8) :
      log (v i*v j/(v k*v l)) =
        log (v i)+log (v j) - (log (v k)+log (v l)) := by
    rw [log_div (mul_ne_zero (hP i hi) (hP j hj)) (mul_ne_zero (hP k hk) (hP l hl)),
      log_mul (hP i hi) (hP j hj), log_mul (hP k hk) (hP l hl)]
  have he' := i1TwoPhotonKernel_eq_fourTerms
    (by simpa [t,Function.update] using h0) (by simpa [t,Function.update] using h1)
    (by simpa [t,Function.update] using h2) (by simpa [t,Function.update] using h3)
    (by simpa [t,Function.update] using h4) (by simpa [t] using hx) hN'
  rw [he']
  change (i1LastOriginal t 0)^2/(2*(i1LastOriginal t 8)^2*
      i1LastOriginal t 10*i1LastOriginal t 11) *
      log (i1LastOriginal t 0*i1LastOriginal t 6/(i1LastOriginal t 2*i1LastOriginal t 4)) -
    (i1LastOriginal t 1)^2/(2*(i1LastOriginal t 9)^2*
      i1LastOriginal t 10*i1LastOriginal t 11) *
      log (i1LastOriginal t 1*i1LastOriginal t 7/(i1LastOriginal t 3*i1LastOriginal t 5)) +
    i1LastOriginal t 10/(2*i1LastOriginal t 11*(i1LastOriginal t 12)^2) *
      log (i1LastOriginal t 2*i1LastOriginal t 7/(i1LastOriginal t 3*i1LastOriginal t 6)) +
    i1LastOriginal t 11/(2*i1LastOriginal t 10*(i1LastOriginal t 13)^2) *
      log (i1LastOriginal t 4*i1LastOriginal t 7/(i1LastOriginal t 5*i1LastOriginal t 6)) = _
  simp only [H]
  rw [he 0 6 2 4 (by decide) (by decide) (by decide) (by decide),
    he 1 7 3 5 (by decide) (by decide) (by decide) (by decide),
    he 2 7 3 6 (by decide) (by decide) (by decide) (by decide),
    he 4 7 5 6 (by decide) (by decide) (by decide) (by decide)]
  simp [i1FourPhotonLog, i1FourPhotonRational, i1FourPhotonLogIndex,
    i1FourPhotonLogSign, Fin.sum_univ_four, v]
  ring

/-- The negative root indices for each of the three outside terms. -/
@[expose] def i1FourOutsideRootIndex (row i : Fin 3) : Fin 14 :=
  ![![9,10,11],![12,11,9],![13,10,9]] row i

/-- The simple coefficients at those poles, including the sign of each rational weight. -/
@[expose] noncomputable def i1FourOutsideSimple (y : Fin 8 → ℝ) (row i : Fin 3) : ℝ :=
  let A := i1FourDeterminantSimple y 1 9 10 11
  let B := i1FourDeterminantSimple y 1 9 11 10
  let C := i1FourCorrectionDoubleRootSimple y 10 11 12
  let D := i1FourCorrectionDoubleRootSimple y 11 10 13
  ![![A+B,-A,-B],![C,-C,0],![D,-D,0]] row i

/-- The double coefficients at the outside poles. -/
@[expose] noncomputable def i1FourOutsideDouble (y : Fin 8 → ℝ) (row i : Fin 3) : ℝ :=
  ![![-i1FourDeterminantDouble y 1 9 10 11,0,0],
    ![i1FourCorrectionDouble y 10 11 12,0,0],
    ![i1FourCorrectionDouble y 11 10 13,0,0]] row i

/-- The logarithmic baseline cancels in each outside row. -/
theorem i1FourOutsideSimple_sum (y : Fin 8 → ℝ) (row : Fin 3) :
    ∑ i, i1FourOutsideSimple y row i = 0 := by
  fin_cases row <;> simp [i1FourOutsideSimple, Fin.sum_univ_three]

/-- Every last-photon factor used by the four logarithms is positive on the ray. -/
theorem i1FourPhotonLogCoeff_pos {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (row i : Fin 4) :
    0 < (i1LastAffine y (i1FourPhotonLogIndex row i)).1 ∧
      0 ≤ (i1LastAffine y (i1FourPhotonLogIndex row i)).2 := by
  have hi : i1FourPhotonLogIndex row i ≠ 8 := by fin_cases row <;> fin_cases i <;> decide
  exact ⟨i1LastAffine_intercept_pos h0 h1 h2 h3 h4 _ hi,
    i1LastAffine_slope_nonneg h0 h1 h2 h3 h4 _⟩

end QED.ThreeLoopE
