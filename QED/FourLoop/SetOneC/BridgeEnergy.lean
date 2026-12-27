/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeLevel

/-!
# The integrals over the squared energy

With `n = s + K + L`, `r = √(n² - 4 K L)`, the velocity `b = √(1 - 4 / s)` and
`l = log ((n + b r) / (n - b r))`, the inner integrals over the weight `a` at fixed squared energy
are `l / r` and `b s / (r² + s K L)`. So the two auxiliary integrals over the triangle and the
integral over its edge are integrals of elementary functions over `s > 4`
(`integral_auxOne`, `integral_auxTwo`, `integral_edgeDens`). The result is `loopDensity_eq`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The sum `n = s + K + L`. -/
def energySum (K L s : ℝ) : ℝ := s + K + L

/-- The root `r = √(n² - 4 K L)`. -/
def energyRoot (K L s : ℝ) : ℝ := √(energySum K L s ^ 2 - 4 * K * L)

/-- The logarithm `l`. -/
def energyLog (K L s : ℝ) : ℝ :=
  Real.log ((energySum K L s + velocity s * energyRoot K L s) /
    (energySum K L s - velocity s * energyRoot K L s))

/-- The factor `1 / (n + r)`. -/
def energyG (K L s : ℝ) : ℝ := (energySum K L s + energyRoot K L s)⁻¹

section Inner

variable {K L s : ℝ} (hK : 0 < K) (hL : 0 < L)
include hK hL

theorem energyRoot_sq (hs : 0 < s) :
    energyRoot K L s ^ 2 = energySum K L s ^ 2 - 4 * K * L ∧ 0 < energyRoot K L s ∧
      energyRoot K L s < energySum K L s := by
  have h1 : 0 < energySum K L s ^ 2 - 4 * K * L := by
    unfold energySum
    nlinarith [sq_nonneg (K - L), mul_pos hs hK, mul_pos hs hL, mul_pos hs hs]
  have h2 : energyRoot K L s ^ 2 = _ := Real.sq_sqrt h1.le
  have h3 : 0 < energySum K L s := by unfold energySum; positivity
  refine ⟨h2, Real.sqrt_pos.2 h1, lt_of_pow_lt_pow_left₀ 2 h3.le ?_⟩
  rw [h2]
  linarith [mul_pos hK hL]

/-- The derivative factor at the two ends. -/
theorem levelRho_end (hs : 4 < s) {ε : ℝ} (hε : ε ^ 2 = 1) :
    levelRho K L ((1 + ε * velocity s) / 2) s =
      (energySum K L s + ε * velocity s * (energySum K L s - 2 * K)) / 2 := by
  obtain ⟨⟨b0, b1⟩, hb⟩ := velocity_mem hs
  have h0 : 0 < s := by linarith
  have h1 : 0 ≤ (energySum K L s + ε * velocity s * (energySum K L s - 2 * K)) / 2 := by
    have h2 : |ε| = 1 := by
      have : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 this
    have h3 : |energySum K L s - 2 * K| ≤ energySum K L s :=
      abs_le.2 ⟨by unfold energySum; linarith, by linarith⟩
    have h4 : |ε * velocity s * (energySum K L s - 2 * K)| ≤ energySum K L s := by
      rw [abs_mul, abs_mul, h2, one_mul, abs_of_pos b0]
      exact (mul_le_of_le_one_left (abs_nonneg _) b1.le).trans h3
    linarith [neg_le_of_abs_le h4]
  have hb' : velocity s ^ 2 * s = s - 4 := by
    rw [hb]
    field_simp
  have e : radicand K L ((1 + ε * velocity s) / 2) s =
      ((energySum K L s + ε * velocity s * (energySum K L s - 2 * K)) / 2) ^ 2 := by
    unfold radicand energySum
    linear_combination K * s * velocity s ^ 2 * hε + K * hb'
  rw [levelRho, e, Real.sqrt_sq h1]

omit hK hL in
theorem hasDerivAt_radicand (a : ℝ) : HasDerivAt (fun a => radicand K L a s)
    (2 * ((energySum K L s ^ 2 - 4 * K * L) * a + (2 * K * L - energySum K L s * K))) a := by
  have i := hasDerivAt_id' a
  unfold radicand
  refine ((((i.const_mul (s + K + L)).sub_const K).fun_pow 2).fun_add
    ((((i.fun_mul (i.const_sub 1)).mul_const L).const_add 1).const_mul (4 * K))).congr_deriv ?_
  unfold energySum
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

theorem hasDerivAt_levelRho {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a => levelRho K L a s)
      (((energySum K L s ^ 2 - 4 * K * L) * a + (2 * K * L - energySum K L s * K)) /
        levelRho K L a s) a := by
  have h1 := levelRho_pos (s := s) hK hL ha
  have h2 : radicand K L a s ≠ 0 := (Real.sqrt_pos.1 h1).ne'
  refine ((hasDerivAt_radicand a).sqrt h2).congr_deriv ?_
  rw [← levelRho, mul_div_mul_left _ _ two_ne_zero]

omit hK hL in
theorem radicand_eq (a : ℝ) : radicand K L a s = (energySum K L s ^ 2 - 4 * K * L) * a ^ 2 +
    2 * (2 * K * L - energySum K L s * K) * a + (K ^ 2 + 4 * K) := by
  unfold radicand energySum
  ring

theorem levelRho_sq {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    levelRho K L a s ^ 2 = radicand K L a s :=
  Real.sq_sqrt (Real.sqrt_pos.1 (levelRho_pos (s := s) hK hL ha)).le

omit hK hL in
theorem ends_subset (hs : 4 < s) :
    uIcc ((1 - velocity s) / 2) ((1 + velocity s) / 2) ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨b0, b1⟩, -⟩ := velocity_mem hs
  rw [uIcc_of_le (by linarith)]
  rintro a ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

theorem continuousOn_levelRho : ContinuousOn (fun a => levelRho K L a s) (Ioo 0 1) :=
  fun _ ha => (hasDerivAt_levelRho hK hL ha).continuousAt.continuousWithinAt

theorem velocity_mul_root_lt (hs : 4 < s) :
    velocity s * energyRoot K L s < energySum K L s := by
  obtain ⟨⟨b0, b1⟩, -⟩ := velocity_mem hs
  obtain ⟨-, h1, h2⟩ := energyRoot_sq hK hL (by linarith : 0 < s)
  nlinarith

/-- **The first inner integral.** -/
theorem integral_inv_levelRho (hs : 4 < s) :
    ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2), (levelRho K L a s)⁻¹ =
      energyLog K L s / energyRoot K L s := by
  have h0 : 0 < s := by linarith
  obtain ⟨r2, r0, rn⟩ := energyRoot_sq hK hL h0
  have hsub := ends_subset hs
  set r := energyRoot K L s with hr
  set n := energySum K L s with hn
  set c := 2 * K * L - n * K with hc
  -- the argument of the logarithm is positive
  have pos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < r * levelRho K L a s + r ^ 2 * a + c := fun a ha => by
    have h1 := levelRho_pos (s := s) hK hL ha
    have h2 := levelRho_sq (s := s) hK hL ha
    rw [radicand_eq, ← hn, ← hc, ← r2] at h2
    have h3 : (r ^ 2 * a + c) ^ 2 < (r * levelRho K L a s) ^ 2 := by
      have h4 : (r * levelRho K L a s) ^ 2 - (r ^ 2 * a + c) ^ 2 =
          4 * K * (r ^ 2 + s * K * L) := by
        rw [mul_pow, h2, r2, hc, hn]
        unfold energySum
        ring
      have : 0 < 4 * K * (r ^ 2 + s * K * L) := by positivity
      linarith
    have h5 := abs_lt.1 (abs_lt_of_sq_lt_sq h3 (by positivity))
    linarith [h5.1]
  have hd : ∀ a ∈ uIcc ((1 - velocity s) / 2) ((1 + velocity s) / 2),
      HasDerivAt (fun a => Real.log (r * levelRho K L a s + r ^ 2 * a + c) / r)
        (levelRho K L a s)⁻¹ a := fun a ha => by
    have ha' := hsub ha
    have h1 := levelRho_pos (s := s) hK hL ha'
    have h2 := pos a ha'
    have d1 := hasDerivAt_levelRho (s := s) hK hL ha'
    rw [← hn, ← hc, ← r2] at d1
    refine ((((d1.const_mul r).fun_add ((hasDerivAt_id' a).const_mul (r ^ 2))).add_const c).log
      h2.ne').div_const r |>.congr_deriv ?_
    generalize levelRho K L a s = ρ at *
    rw [div_div, div_eq_iff (by positivity)]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
    (((continuousOn_levelRho hK hL).mono hsub).inv₀ fun a ha =>
      (levelRho_pos hK hL (hsub ha)).ne')), ← sub_div]
  congr 1
  have e1 := levelRho_end hK hL hs (ε := 1) (by norm_num)
  have e2 := levelRho_end hK hL hs (ε := -1) (by norm_num)
  rw [one_mul, ← hn] at e1
  rw [show (1 + -1 * velocity s) / 2 = (1 - velocity s) / 2 by ring, ← hn] at e2
  have m1 := pos _ (hsub right_mem_uIcc)
  have m2 := pos _ (hsub left_mem_uIcc)
  have hbr := velocity_mul_root_lt hK hL hs
  rw [← hr, ← hn] at hbr
  rw [← Real.log_div m1.ne' m2.ne', energyLog, ← hr, ← hn, e1, e2]
  rw [e1] at m1
  rw [e2] at m2
  congr 1
  have f1 : r * ((n + velocity s * (n - 2 * K)) / 2) + r ^ 2 * ((1 + velocity s) / 2) + c =
      (n - 2 * K + r) / 2 * (n + velocity s * r) := by
    linear_combination (1 / 2) * r2
  have f2 : r * ((n + -1 * velocity s * (n - 2 * K)) / 2) + r ^ 2 * ((1 - velocity s) / 2) + c =
      (n - 2 * K + r) / 2 * (n - velocity s * r) := by
    linear_combination (1 / 2) * r2
  rw [f1, f2]
  rw [f2] at m2
  have h3 : (n - 2 * K + r) / 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at m2
    exact lt_irrefl _ m2
  exact mul_div_mul_left _ _ h3

omit hK hL in
/-- The numerator of the primitive of the second inner integral at the ends. -/
theorem cube_numerator {b r : ℝ} (r2 : r ^ 2 = energySum K L s ^ 2 - 4 * K * L)
    (hb : b ^ 2 * s = s - 4) :
    K * (r ^ 2 * ((1 + b) / 2) + (2 * K * L - energySum K L s * K)) - (energySum K L s - 2 * K) *
      ((2 * K * L - energySum K L s * K) * ((1 + b) / 2) + (K ^ 2 + 4 * K)) =
      K * s * b * (energySum K L s + b * (energySum K L s - 2 * K)) := by
  rw [r2]
  unfold energySum
  linear_combination -K * (s + L - K) * hb

/-- **The second inner integral.** -/
theorem integral_cube_levelRho (hs : 4 < s) :
    ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2),
      (K + a * (energySum K L s - 2 * K)) / levelRho K L a s ^ 3 =
        velocity s * s / (energyRoot K L s ^ 2 + s * K * L) := by
  have h0 : 0 < s := by linarith
  obtain ⟨r2, r0, rn⟩ := energyRoot_sq hK hL h0
  obtain ⟨⟨b0, b1⟩, hb⟩ := velocity_mem hs
  have hsub := ends_subset hs
  set r := energyRoot K L s with hr
  set n := energySum K L s with hn
  set c := 2 * K * L - n * K with hc
  have Q0 : 0 < r ^ 2 + s * K * L := by positivity
  have hQ : r ^ 2 * (K ^ 2 + 4 * K) - c ^ 2 = 4 * K * (r ^ 2 + s * K * L) := by
    rw [r2, hc, hn]
    unfold energySum
    ring
  have hd : ∀ a ∈ uIcc ((1 - velocity s) / 2) ((1 + velocity s) / 2),
      HasDerivAt (fun a => (K * (r ^ 2 * a + c) - (n - 2 * K) * (c * a + (K ^ 2 + 4 * K))) /
          (4 * K * (r ^ 2 + s * K * L) * levelRho K L a s))
        ((K + a * (n - 2 * K)) / levelRho K L a s ^ 3) a := fun a ha => by
    have ha' := hsub ha
    have h1 := levelRho_pos (s := s) hK hL ha'
    have h2 := levelRho_sq (s := s) hK hL ha'
    rw [radicand_eq, ← hn, ← hc, ← r2] at h2
    have d1 := hasDerivAt_levelRho (s := s) hK hL ha'
    rw [← hn, ← hc, ← r2] at d1
    have i := hasDerivAt_id' a
    refine (((((i.const_mul (r ^ 2)).add_const c).const_mul K).fun_sub
      (((i.const_mul c).add_const (K ^ 2 + 4 * K)).const_mul (n - 2 * K))).fun_div
        (d1.const_mul (4 * K * (r ^ 2 + s * K * L))) (by positivity)).congr_deriv ?_
    have hM : 0 < 4 * K * (r ^ 2 + s * K * L) := by positivity
    rw [← hQ] at hM ⊢
    generalize levelRho K L a s = ρ at *
    have key : (K * r ^ 2 - (n - 2 * K) * c) * ρ ^ 2 -
        (K * (r ^ 2 * a + c) - (n - 2 * K) * (c * a + (K ^ 2 + 4 * K))) * (r ^ 2 * a + c) =
        (r ^ 2 * (K ^ 2 + 4 * K) - c ^ 2) * (K + a * (n - 2 * K)) := by
      rw [h2]
      ring
    generalize r ^ 2 * (K ^ 2 + 4 * K) - c ^ 2 = M at *
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    linear_combination key
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
    (ContinuousOn.div (by fun_prop) (((continuousOn_levelRho hK hL).mono hsub).pow 3)
      fun a ha => (pow_pos (levelRho_pos hK hL (hsub ha)) 3).ne'))]
  have e1 := levelRho_end hK hL hs (ε := 1) (by norm_num)
  have e2 := levelRho_end hK hL hs (ε := -1) (by norm_num)
  rw [one_mul, ← hn] at e1
  rw [show (1 + -1 * velocity s) / 2 = (1 - velocity s) / 2 by ring, ← hn] at e2
  have m1 := levelRho_pos (s := s) hK hL (hsub right_mem_uIcc)
  have m2 := levelRho_pos (s := s) hK hL (hsub left_mem_uIcc)
  rw [e1] at m1 ⊢
  rw [e2] at m2 ⊢
  have hb' : velocity s ^ 2 * s = s - 4 := by
    rw [hb]
    field_simp
  have n1 := cube_numerator (b := velocity s) r2 hb'
  have n2 := cube_numerator (b := -velocity s) r2 (by rw [neg_sq]; exact hb')
  rw [← sub_eq_add_neg] at n2
  rw [n1, n2]
  have z1 : n + velocity s * (n - 2 * K) ≠ 0 := by linarith
  have z2 : n + -velocity s * (n - 2 * K) ≠ 0 := by linarith
  rw [show n + -1 * velocity s * (n - 2 * K) = n + -velocity s * (n - 2 * K) by ring]
  generalize n + velocity s * (n - 2 * K) = A at *
  generalize n + -velocity s * (n - 2 * K) = B at *
  generalize r ^ 2 + s * K * L = Q at *
  have hQ0 : Q ≠ 0 := Q0.ne'
  field_simp
  ring

end Inner

/-! ### The auxiliary integrands in the new variables -/

/-- The relations between the variables of the triangle and the squared energy. -/
theorem level_relations {K L a d : ℝ} (hK : 0 < K) (hL : 0 < L) (h : (a, d) ∈ ksUTri) :
    4 < levelS K L a d ∧
    coefN d K + a * (1 - a) * L = a * d * energySum K L (levelS K L a d) ∧
    gapA K (a, d) L = a * d * energyRoot K L (levelS K L a d) ∧
    rootA K (a, d) L = 2 * L * energyG K L (levelS K L a d) / (a * d) := by
  have hm : (a, levelS K L a d) ∈ levelDom := by
    rw [← image_level hK hL]
    exact ⟨(a, d), h, rfl⟩
  have hs : 4 < levelS K L a d := by
    by_contra h'
    have h1 : a ∈ {x | (x, levelS K L a d) ∈ levelDom} := hm
    rw [levelDom_slice, ite_eq_right h'] at h1
    exact h1
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have had : 0 < a * d := mul_pos h1 h2
  have e1 : coefN d K + a * (1 - a) * L = a * d * energySum K L (levelS K L a d) := by
    unfold energySum levelS coefN
    field_simp
    ring
  have e2 : gapA K (a, d) L = a * d * energyRoot K L (levelS K L a d) := by
    have : (coefN d K + a * (1 - a) * L) ^ 2 - 4 * (K * (a * d) ^ 2) * L =
        (a * d) ^ 2 * (energySum K L (levelS K L a d) ^ 2 - 4 * K * L) := by
      rw [e1]
      ring
    change √((coefN d K + a * (1 - a) * L) ^ 2 - 4 * (K * (a * d) ^ 2) * L) = _
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq had.le]
    rfl
  refine ⟨hs, e1, e2, ?_⟩
  have e : rootA K (a, d) L = 2 * L / (coefN d K + a * (1 - a) * L + gapA K (a, d) L) := rfl
  obtain ⟨-, r0, rn⟩ := energyRoot_sq hK hL (by linarith : 0 < levelS K L a d)
  have : energySum K L (levelS K L a d) + energyRoot K L (levelS K L a d) ≠ 0 := by linarith
  rw [e, e1, e2, energyG]
  field_simp

/-- The factor in the first auxiliary integral. -/
def energyPoly (K L s : ℝ) : ℝ :=
  64 * (K + L - 2) + 64 * (4 - (K + L) ^ 2) / energySum K L s - 64 * K * L * energyG K L s

theorem auxOne_level {K L a d : ℝ} (hK : 0 < K) (hL : 0 < L) (h : (a, d) ∈ ksUTri) :
    auxOne K L (a, d) = levelRho K L a (levelS K L a d) / (a * d) *
      (energyG K L (levelS K L a d) * energyPoly K L (levelS K L a d) *
        (levelRho K L a (levelS K L a d))⁻¹) := by
  obtain ⟨hs, -, -, e⟩ := level_relations hK hL h
  have hρ := levelRho_pos (s := levelS K L a d) hK hL ⟨h.1, by
    have := h.2.1; have := h.2.2; simp only at *; linarith⟩
  have h1 : 0 < a := h.1
  have h2 : 0 < d := h.2.1
  obtain ⟨r2, r0, rn⟩ := energyRoot_sq hK hL (by linarith : 0 < levelS K L a d)
  have et : a * d * rootA K (a, d) L = 2 * L * energyG K L (levelS K L a d) := by
    rw [e]
    field_simp
  simp only [auxOne, energyPoly, et]
  rw [e]
  unfold energyG
  generalize levelRho K L a (levelS K L a d) = ρ at *
  generalize energyRoot K L (levelS K L a d) = r at *
  generalize energySum K L (levelS K L a d) = n at *
  have h3 : n + r ≠ 0 := by linarith
  have h4 : n ≠ 0 := by linarith
  have h5 : 64 * (4 - (K + L) ^ 2) * (2 * L * (n + r)⁻¹) / (L + K * (2 * L * (n + r)⁻¹) ^ 2) =
      64 * (4 - (K + L) ^ 2) / n := by
    have h6 : L + K * (2 * L * (n + r)⁻¹) ^ 2 = 2 * L * (n + r)⁻¹ * n := by
      field_simp
      linear_combination r2
    have h7 : 2 * L * (n + r)⁻¹ ≠ 0 := by positivity
    rw [h6]
    field_simp
  rw [h5]
  field_simp
  ring

/-- **The first auxiliary integral** over the squared energy. -/
theorem integral_auxOne {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => energyG K L s * energyPoly K L s *
        (energyLog K L s / energyRoot K L s)) (Ioi 4) ∧
      ∫ p in ksUTri, auxOne K L p = ∫ s in Ioi (4 : ℝ), energyG K L s * energyPoly K L s *
        (energyLog K L s / energyRoot K L s) := by
  obtain ⟨i, e⟩ := integral_level hK hL
    (integrableOn_tri_of_continuousOn (continuousOn_aux hK hL).1)
    (h := fun a s => energyG K L s * energyPoly K L s * (levelRho K L a s)⁻¹)
    fun a d h => auxOne_level hK hL h
  have c : ∀ s ∈ Ioi (4 : ℝ), ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2),
      energyG K L s * energyPoly K L s * (levelRho K L a s)⁻¹ =
        energyG K L s * energyPoly K L s * (energyLog K L s / energyRoot K L s) := fun s hs => by
    rw [intervalIntegral.integral_const_mul, integral_inv_levelRho hK hL hs]
  exact ⟨i.congr_fun c measurableSet_Ioi, e.trans (setIntegral_congr_fun measurableSet_Ioi c)⟩

/-! ### The second auxiliary integral -/

/-- The integrand of the second auxiliary integral after an integration by parts. -/
def auxTwo' (K L : ℝ) (p : ℝ × ℝ) : ℝ :=
  16 * (2 - K) * (2 - L) / L * (rootA K p L * p.2 *
    ((K * p.2 ^ 2 + (1 + p.1 * (1 - p.1) * L)) + 2 * K * p.2 * (1 - p.1 - p.2)) /
      (K * p.2 ^ 2 + (1 + p.1 * (1 - p.1) * L)) ^ 2)

theorem edge_den_pos {K L a d : ℝ} (hK : 0 < K) (hL : 0 < L) (ha : 0 ≤ a) (had : a ≤ 1) :
    0 < K * d ^ 2 + (1 + a * (1 - a) * L) := by
  have h1 : 0 ≤ 1 - a := by linarith
  positivity

theorem continuousOn_auxTwo' {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ContinuousOn (auxTwo' K L) closedTri := by
  have hq := continuousOn_rootA hK.le hL
  unfold auxTwo'
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun p hp => (pow_pos (edge_den_pos hK hL hp.1 ?_) 2).ne')
  linarith [hp.2.1, hp.2.2]

/-- The integration by parts in the second weight. -/
theorem hasDerivAt_parts {K L a d : ℝ} (hK : 0 < K) (hL : 0 < L) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (had : a + d ≤ 1) : HasDerivAt (fun d => 16 * (2 - K) * (2 - L) / L *
      ((1 - a - d) * rootA K (a, d) L * d / (K * d ^ 2 + (1 + a * (1 - a) * L))))
      (auxTwo K L (a, d) - auxTwo' K L (a, d)) d := by
  have Z0 := edge_den_pos (d := d) hK hL ha (by linarith)
  have m0 := minus_pos hK.le hL ha hd had
  have rel := rootA_eq hK.le hL ha hd had
  have i := hasDerivAt_id' d
  have dq := hasDerivAt_rootA_snd hK.le hL ha hd had
  have dZ : HasDerivAt (fun d => K * d ^ 2 + (1 + a * (1 - a) * L)) (2 * K * d) d :=
    (((i.fun_pow 2).const_mul K).add_const _).congr_deriv (by simp; ring)
  refine (((((i.const_sub (1 - a)).fun_mul dq).fun_mul i).fun_div dZ Z0.ne').const_mul
    (16 * (2 - K) * (2 - L) / L)).congr_deriv ?_
  simp only [auxTwo, auxTwo']
  generalize rootA K (a, d) L = q at *
  have key : L - K * (a * d * q) ^ 2 + d * q * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K) =
      q * (K * d ^ 2 + (1 + a * (1 - a) * L)) := by linear_combination rel
  generalize 2 * K * a ^ 2 * d * q - (1 - 2 * d) * K = Y at *
  generalize L - K * (a * d * q) ^ 2 = m at *
  generalize K * d ^ 2 + (1 + a * (1 - a) * L) = Z at *
  field_simp
  linear_combination (1 - a - d) * q * (2 - K) * (2 - L) * Z * key

theorem integral_auxTwo_eq {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ∫ p in ksUTri, auxTwo K L p = ∫ p in ksUTri, auxTwo' K L p := by
  have c1 := (continuousOn_aux hK hL).2
  have c2 := continuousOn_auxTwo' hK hL
  have h := integral_div_tri (P := fun _ _ => 0) (P' := fun _ _ => 0)
    (Q := fun a d => 16 * (2 - K) * (2 - L) / L *
      ((1 - a - d) * rootA K (a, d) L * d / (K * d ^ 2 + (1 + a * (1 - a) * L))))
    (Q' := fun a d => auxTwo K L (a, d) - auxTwo' K L (a, d))
    (fun a d _ _ _ => hasDerivAt_const a 0)
    (fun a d ha hd had => hasDerivAt_parts hK hL ha hd had) continuousOn_const (c1.sub c2)
  simp only [zero_add, sub_self, integral_zero, mul_zero, zero_div, zero_mul] at h
  rw [integral_sub (integrableOn_tri_of_continuousOn c1) (integrableOn_tri_of_continuousOn c2)] at h
  linarith

theorem auxTwo'_level {K L a d : ℝ} (hK : 0 < K) (hL : 0 < L) (h : (a, d) ∈ ksUTri) :
    auxTwo' K L (a, d) = levelRho K L a (levelS K L a d) / (a * d) *
      (32 * (2 - K) * (2 - L) * energyG K L (levelS K L a d) *
        ((K + a * (energySum K L (levelS K L a d) - 2 * K)) /
          levelRho K L a (levelS K L a d) ^ 3)) := by
  obtain ⟨-, e1, -, e⟩ := level_relations hK hL h
  have hr := levelRho_eq hK hL h
  have h1 : 0 < a := h.1
  have h2 : 0 < d := h.2.1
  have h3 : a + d < 1 := h.2.2
  have Z0 := edge_den_pos (d := d) hK hL h1.le (by linarith)
  have hr' : levelRho K L a (levelS K L a d) = (K * d ^ 2 + (1 + a * (1 - a) * L)) / d := by
    rw [hr]
    field_simp
  have en : K + a * (energySum K L (levelS K L a d) - 2 * K) =
      ((K * d ^ 2 + (1 + a * (1 - a) * L)) + 2 * K * d * (1 - a - d)) / d := by
    rw [eq_div_iff h2.ne']
    unfold coefN at e1
    linear_combination -e1
  simp only [auxTwo']
  rw [e, en, hr']
  generalize energyG K L (levelS K L a d) = g
  generalize K * d ^ 2 + (1 + a * (1 - a) * L) = Z at *
  field_simp
  ring

/-- **The second auxiliary integral** over the squared energy. -/
theorem integral_auxTwo {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => 32 * (2 - K) * (2 - L) * energyG K L s *
        (velocity s * s / (energyRoot K L s ^ 2 + s * K * L))) (Ioi 4) ∧
      ∫ p in ksUTri, auxTwo K L p = ∫ s in Ioi (4 : ℝ), 32 * (2 - K) * (2 - L) * energyG K L s *
        (velocity s * s / (energyRoot K L s ^ 2 + s * K * L)) := by
  obtain ⟨i, e⟩ := integral_level hK hL
    (integrableOn_tri_of_continuousOn (continuousOn_auxTwo' hK hL))
    (h := fun a s => 32 * (2 - K) * (2 - L) * energyG K L s *
      ((K + a * (energySum K L s - 2 * K)) / levelRho K L a s ^ 3))
    fun a d h => auxTwo'_level hK hL h
  have c : ∀ s ∈ Ioi (4 : ℝ), ∫ a in ((1 - velocity s) / 2)..((1 + velocity s) / 2),
      32 * (2 - K) * (2 - L) * energyG K L s *
        ((K + a * (energySum K L s - 2 * K)) / levelRho K L a s ^ 3) =
      32 * (2 - K) * (2 - L) * energyG K L s *
        (velocity s * s / (energyRoot K L s ^ 2 + s * K * L)) := fun s hs => by
    rw [intervalIntegral.integral_const_mul, integral_cube_levelRho hK hL hs]
  rw [integral_auxTwo_eq hK hL]
  exact ⟨i.congr_fun c measurableSet_Ioi, e.trans (setIntegral_congr_fun measurableSet_Ioi c)⟩

/-! ### The edge -/

theorem image_edge : (fun x : ℝ => (x * (1 - x))⁻¹) '' Ioo 0 (1 / 2) = Ioi 4 := by
  ext s
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have h3 : 0 < x * (1 - x) := mul_pos h1 (by linarith)
    have h4 : x * (1 - x) < 1 / 4 := by nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
    simp only [mem_Ioi]
    rw [lt_inv_comm₀ (by norm_num) h3]
    linarith
  · intro hs
    obtain ⟨⟨b0, b1⟩, hb⟩ := velocity_mem hs
    have h0 : 0 < s := by linarith [mem_Ioi.1 hs]
    refine ⟨(1 - velocity s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have : (1 - velocity s) / 2 * (1 - (1 - velocity s) / 2) = s⁻¹ := by
      have e : (1 - velocity s) / 2 * (1 - (1 - velocity s) / 2) = (1 - velocity s ^ 2) / 4 := by
        ring
      rw [e, hb]
      field_simp
      ring
    simp only [this, inv_inv]

theorem edgeDens_level {K L x : ℝ} (hK : 0 < K) (hL : 0 < L) (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    edgeDens K L x = |-(1 - 2 * x) / (x * (1 - x)) ^ 2| *
      (velocity (x * (1 - x))⁻¹ * (2 * energyG K L (x * (1 - x))⁻¹ - ((x * (1 - x))⁻¹)⁻¹)) := by
  have h0 : 0 < x := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 - 2 * x := by linarith [hx.2]
  have hG : 0 < x * (1 - x) := mul_pos h0 h1
  have hs : 0 < (x * (1 - x))⁻¹ := inv_pos.2 hG
  have hv : velocity (x * (1 - x))⁻¹ = 1 - 2 * x := by
    rw [velocity, div_inv_eq_mul, show 1 - 4 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring,
      Real.sqrt_sq h2.le]
  obtain ⟨r2, r0, rn⟩ := energyRoot_sq hK hL hs
  have hn : energySum K L (x * (1 - x))⁻¹ = (x * (1 - x))⁻¹ + K + L := rfl
  have e1 : coefN (1 - x) K + x * (1 - x) * L =
      x * (1 - x) * energySum K L (x * (1 - x))⁻¹ := by
    rw [hn]
    unfold coefN
    field_simp
    ring
  have e2 : gapA K (x, 1 - x) L = x * (1 - x) * energyRoot K L (x * (1 - x))⁻¹ := by
    have : (coefN (1 - x) K + x * (1 - x) * L) ^ 2 - 4 * (K * (x * (1 - x)) ^ 2) * L =
        (x * (1 - x)) ^ 2 * (energySum K L (x * (1 - x))⁻¹ ^ 2 - 4 * K * L) := by
      rw [e1]
      ring
    change √((coefN (1 - x) K + x * (1 - x) * L) ^ 2 - 4 * (K * (x * (1 - x)) ^ 2) * L) = _
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG.le]
    rfl
  have e : rootA K (x, 1 - x) L =
      2 * L / (coefN (1 - x) K + x * (1 - x) * L + gapA K (x, 1 - x) L) := rfl
  rw [edgeDens, e, e1, e2, hv, abs_div, abs_neg, abs_of_pos h2, abs_of_pos (by positivity),
    show 1 - 4 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring, energyG, inv_inv]
  generalize energyRoot K L (x * (1 - x))⁻¹ = r at *
  generalize energySum K L (x * (1 - x))⁻¹ = n at *
  generalize x * (1 - x) = G at *
  generalize 1 - 2 * x = b at *
  have h3 : n + r ≠ 0 := by linarith
  have hS : G * (K + L) = G * n - 1 := by
    rw [hn]
    field_simp
    ring
  have key : (K * G * (2 * L / (G * n + G * r)) ^ 2 - (K + L) * (2 * L / (G * n + G * r))) / L =
      G⁻¹ ^ 2 * (2 * (n + r)⁻¹ - G) := by
    have h4 : G * n + G * r = G * (n + r) := by ring
    rw [h4]
    field_simp
    linear_combination (-2 * (n + r)) * hS + G * r2
  rw [mul_div_assoc, key]
  field_simp

/-- **The integral over the edge** over the squared energy. -/
theorem integral_edgeDens {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => velocity s * (2 * energyG K L s - s⁻¹)) (Ioi 4) ∧
      ∫ x in Ioo (0 : ℝ) 1, edgeDens K L x =
        2 * ∫ s in Ioi (4 : ℝ), velocity s * (2 * energyG K L s - s⁻¹) := by
  have hder : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun x : ℝ => (x * (1 - x))⁻¹)
      (-(1 - 2 * x) / (x * (1 - x)) ^ 2) (Ioo 0 (1 / 2)) x := fun x hx => by
    have h1 : x * (1 - x) ≠ 0 := (mul_pos hx.1 (by linarith [hx.2])).ne'
    have i := hasDerivAt_id' x
    refine (((i.fun_mul (i.const_sub 1)).fun_inv h1).congr_deriv ?_).hasDerivWithinAt
    ring
  have hinj : InjOn (fun x : ℝ => (x * (1 - x))⁻¹) (Ioo 0 (1 / 2)) := by
    intro x hx y hy h
    have h1 : x * (1 - x) = y * (1 - y) := inv_injective h
    have h2 : (x - y) * (1 - x - y) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith [hx.2, hy.2]
  have hc := continuousOn_edgeDens hK hL
  have i1 : IntegrableOn (edgeDens K L) (Ioo 0 1) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (edgeDens K L) (Ioo 0 (1 / 2)) :=
    i1.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have half : ∫ x in Ioo (0 : ℝ) 1, edgeDens K L x =
      2 * ∫ x in Ioo (0 : ℝ) (1 / 2), edgeDens K L x := by
    have hsym : ∀ x, edgeDens K L (1 - x) = edgeDens K L x := fun x => by
      have e : rootA K (1 - x, x) L = rootA K (x, 1 - x) L := by
        simp only [rootA, coefN]
        ring_nf
      simp only [edgeDens, sub_sub_cancel, e]
      ring
    have j1 : IntervalIntegrable (edgeDens K L) volume 0 (1 / 2) :=
      ContinuousOn.intervalIntegrable (hc.mono (by
        rw [uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_right (by norm_num)))
    have j2 : IntervalIntegrable (edgeDens K L) volume (1 / 2) 1 :=
      ContinuousOn.intervalIntegrable (hc.mono (by
        rw [uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_left (by norm_num)))
    have h := intervalIntegral.integral_comp_sub_left (a := 1 / 2) (b := 1) (edgeDens K L) 1
    simp only [hsym] at h
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals j1 j2, h]
    ring
  constructor
  · rw [← image_edge,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact i2.congr_fun (fun x hx => edgeDens_level hK hL hx) measurableSet_Ioo
  · rw [half, ← image_edge, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => edgeDens_level hK hL hx

/-! ### The result -/

/-- The integrand over the squared energy. -/
def energyDens (K L s : ℝ) : ℝ :=
  energyG K L s * energyPoly K L s * (energyLog K L s / energyRoot K L s) +
    16 * (velocity s * (2 * energyG K L s - s⁻¹)) +
    32 * (2 - K) * (2 - L) * energyG K L s *
      (velocity s * s / (energyRoot K L s ^ 2 + s * K * L))

/-- **The two classes at positive momenta** as an integral over the squared energy. -/
theorem loopDensity_eq {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (energyDens K L) (Ioi 4) ∧ loopDensity K L = L / (48 * K) *
      (80 - 48 * bubble K - 48 * bubble L - ∫ s in Ioi (4 : ℝ), energyDens K L s) := by
  obtain ⟨i1, e1⟩ := integral_auxOne hK hL
  obtain ⟨i2, e2⟩ := integral_auxTwo hK hL
  obtain ⟨i3, e3⟩ := integral_edgeDens hK hL
  have h := integral_classes hK hL
  have i4 := (i1.add (i3.const_mul 16)).add i2
  refine ⟨i4, ?_⟩
  have e4 := integral_add (i1.add (i3.const_mul 16)) i2
  have e5 := integral_add i1 (i3.const_mul 16)
  simp only [Pi.add_apply] at e4 e5
  rw [integral_const_mul] at e5
  have e6 : ∫ s in Ioi (4 : ℝ), energyDens K L s = _ := e4
  rw [e6, e5, ← e1, ← e2]
  rw [e3] at h
  have h7 : loopDensity K L = L / (48 * K) * (48 * K / L * loopDensity K L) := by
    field_simp
  rw [h7]
  congr 1
  linarith

end

end QED.FourLoop.DressedLoop.Bridge

end
