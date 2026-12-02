/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8Schwinger
import QED.DimReg.BetaPrimeNested

/-!
# The independent tadpole in I₁₅

The first two parameters form the bubble of the sunrise, the third is
its on-shell line, and the last is the tadpole. The determinant and
the Schwinger exponential both separate in the tadpole parameter.
-/

public section

open Complex MeasureTheory Set MvPolynomial QED.DimReg

namespace QED.ThreeLoopD

/-- The factorized I₁₅ Symanzik family in the order `[5, 6, 3, 4]`. -/
@[expose]
noncomputable def d8I15Family : FeynmanFamily 4 :=
  let a : MvPolynomial (Fin 4) ℝ := X 0
  let b := X 1
  let z := X 2
  let t := X 3
  let U := a * b + (a + b) * z
  ⟨3, t * U, t * (U * (a + b + t) + (a + b) * z ^ 2)⟩

theorem d8I15Family_homogeneous : d8I15Family.IsHomogeneous := by
  let a := isHomogeneous_X (σ := Fin 4) ℝ 0
  let b := isHomogeneous_X (σ := Fin 4) ℝ 1
  let z := isHomogeneous_X (σ := Fin 4) ℝ 2
  let t := isHomogeneous_X (σ := Fin 4) ℝ 3
  let hs := a.add b
  let hU := (a.mul b).add (hs.mul z)
  exact ⟨t.mul hU, t.mul ((hU.mul (hs.add t)).add (hs.mul (z.pow 2)))⟩

/-- The sunrise determinant in its three Schwinger parameters. -/
@[expose]
def d8I15SunriseU (x : Fin 3 → ℝ) : ℝ :=
  x 0 * x 1 + (x 0 + x 1) * x 2

theorem d8I15SunriseU_pos {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) : 0 < d8I15SunriseU x := by
  have H := mem_posOrthant.mp hx
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  unfold d8I15SunriseU
  positivity

theorem d8I15Family_evalU (x : Fin 4 → ℝ) :
    eval x d8I15Family.U = x 3 * (x 0 * x 1 + (x 0 + x 1) * x 2) := by
  simp only [d8I15Family, map_add, map_mul, eval_X]

theorem d8I15Family_evalF (x : Fin 4 → ℝ) :
    eval x d8I15Family.F =
      x 3 * ((x 0 * x 1 + (x 0 + x 1) * x 2) * (x 0 + x 1 + x 3) +
        (x 0 + x 1) * x 2 ^ 2) := by
  simp only [d8I15Family, map_add, map_mul, map_pow, eval_X]

theorem d8I15Family_U_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I15Family.U := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  rw [d8I15Family_evalU]
  positivity

theorem d8I15Family_F_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < eval x d8I15Family.F := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  rw [d8I15Family_evalF]
  positivity

/-- The Schwinger density after removing the unit-mass tadpole from I₁₅. -/
@[expose]
noncomputable def d8I15SunriseSchwinger (D : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  (d8I15SunriseU x : ℂ) ^ (-D) *
    exp (-((x 0 + x 1 + (x 0 + x 1) * x 2 ^ 2 / d8I15SunriseU x : ℝ) : ℂ))

private noncomputable def d8I15TadDensity (a : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * exp (- (t : ℂ))

private theorem d8I15TadDensity_ne_zero (a : ℂ) {t : ℝ} (ht : 0 < t) :
    d8I15TadDensity a t ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))) (exp_ne_zero _)

private theorem d8I15Schwinger_snoc (D E : ℂ) {t : ℝ} (ht : 0 < t)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    d8I15Family.schwIntegrand ![1, 1, 1, E] (2 * D) (Fin.snoc x t) =
      d8I15TadDensity (E - D) t * d8I15SunriseSchwinger D x := by
  have hU := d8I15SunriseU_pos hx
  have hu : eval (Fin.snoc x t) d8I15Family.U = t * d8I15SunriseU x := by
    exact d8I15Family_evalU (Fin.snoc x t)
  have he : eval (Fin.snoc x t) d8I15Family.F / eval (Fin.snoc x t) d8I15Family.U =
      t + (x 0 + x 1 + (x 0 + x 1) * x 2 ^ 2 / d8I15SunriseU x) := by
    rw [hu, d8I15Family_evalF]
    change t * (d8I15SunriseU x * (x 0 + x 1 + t) + (x 0 + x 1) * x 2 ^ 2) /
      (t * d8I15SunriseU x) = _
    field_simp [ht.ne', hU.ne']
    ring
  unfold FeynmanFamily.schwIntegrand d8I15SunriseSchwinger d8I15TadDensity
  rw [he, hu, show 2 * D / 2 = D by ring, cpow_ofReal_mul ht.le hU.le]
  simp only [Fin.prod_univ_four]
  change ((x 0 : ℂ) ^ (1 - 1) * (x 1 : ℂ) ^ (1 - 1) * (x 2 : ℂ) ^ (1 - 1) *
    (t : ℂ) ^ (E - 1)) * (_ * _) * _ = _
  rw [ofReal_add, neg_add, exp_add]
  simp only [sub_self, cpow_zero, mul_one, one_mul]
  have hw : (t : ℂ) ^ (E - 1) * (t : ℂ) ^ (-D) = (t : ℂ) ^ (E - D - 1) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
    congr 1
    ring
  rw [← hw]
  ring

/-- For an absolutely convergent tadpole index, the normalized I₁₅ family
is the Gamma-normalized tadpole times the Schwinger sunrise integral. -/
theorem d8I15Family_factor {D E : ℂ}
    (hE : 0 < (E - D).re) (hA : 0 < (3 + E - 3 * D).re) (hB : 0 < (4 * D - 3 - E).re)
    (hI : LPConvergent d8I15Family.lpPoly ![1, 1, 1, E] (2 * D)) :
    IntegrableOn (d8I15SunriseSchwinger D) (posOrthant 3) ∧
      d8I15Family.integral ![1, 1, 1, E] (2 * D) =
        Gamma (E - D) / Gamma E * (∫ x in posOrthant 3, d8I15SunriseSchwinger D x) := by
  have hA' : d8I15Family.projA ![1, 1, 1, E] (2 * D) = 3 + E - 3 * D := by
    simp [FeynmanFamily.projA, d8I15Family, Fin.sum_univ_four]
    ring
  have hB' : d8I15Family.projB ![1, 1, 1, E] (2 * D) = 4 * D - 3 - E := by
    simp [FeynmanFamily.projB, d8I15Family, Fin.sum_univ_four]
    ring
  obtain ⟨hS, he⟩ := d8_integral_eq_schwinger d8I15Family _ _
    d8I15Family_homogeneous d8I15Family_U_pos d8I15Family_F_pos
    (by rwa [hA']) (by rwa [hB']) hI
  refine ⟨d8_integrableOn_of_snoc_factor
    (fun _ ht _ hx => d8I15Schwinger_snoc D E ht hx)
    (fun _ ht => d8I15TadDensity_ne_zero _ ht) hS, ?_⟩
  rw [he, d8_integral_posOrthant_snoc_factor (fun _ ht _ hx => d8I15Schwinger_snoc D E ht hx)]
  have he' : (∫ t in Ioi (0 : ℝ), d8I15TadDensity (E - D) t) = Gamma (E - D) := by
    have H := SchwingerProj.integral_ray hE (c := 1) one_pos
    simpa only [one_mul, ofReal_one, one_cpow, d8I15TadDensity] using H
  rw [he']
  simp [Fin.prod_univ_four, Gamma_one, div_mul_eq_mul_div]

end QED.ThreeLoopD
