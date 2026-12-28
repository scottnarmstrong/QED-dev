/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Spectral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Group IV(a) as an integral over a photon mass

* `heavyLbl T`: the light-by-light integral at equal masses in which one photon has the squared mass
  `T`, summed over the three photons;
* `abs_heavyLbl_le`: it is `O(T ^ (-a))` if the integrand is integrable with the weight
  `(1 + Q₁² + Q₂²) ^ a`, here for `a = 1/8`;
* `a1EightSetIVa_eq_integral`: **the coefficient of the group is the integral of
  `massWeight T * heavyLbl T` over `T > 4`**, and this integral converges absolutely.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoop (piHatTwo)
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopA

/-- The light-by-light integral at equal masses with one photon of squared mass `T` and two massless
photons, summed over the three positions of the massive photon. -/
noncomputable def heavyLbl (T : ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, integrand 1 q * photonSum (massPhoton T) q

/-- The weight `(1 + Q₁² + Q₂²) ^ a` is allowed: the integrand stays absolutely integrable. -/
def Grows (a : ℝ) : Prop := IntegrableOn (fun q => integrand 1 q * grow a q.1 q.2.1) domain

theorem grows_eighth : Grows (1 / 8) :=
  integrableOn_integrand_mul one_pos (measurable_grow _) (D := 1) fun q _ => by
    rw [one_mul, abs_of_nonneg]
    unfold grow
    positivity

/-! ### The sum over the photons -/

theorem photonSum_nonneg {P : ℝ → ℝ} (hP : ∀ s, 0 < s → 0 ≤ P s) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ domain) : 0 ≤ photonSum P q := by
  have h1 := hP _ (pow_pos hq.1 2)
  have h2 := hP _ (pow_pos hq.2.1 2)
  have h3 := hP _ (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)
  unfold photonSum
  positivity

theorem photonSum_massPhoton_le {a T : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hT : 0 < T)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    photonSum (massPhoton T) q ≤ 6 * (T ^ (-a) * grow a q.1 q.2.1) := by
  have hg : 0 ≤ T ^ (-a) := Real.rpow_nonneg hT.le _
  have h := abs_photonSum_le (P := massPhoton T) (D := T ^ (-a) * (2 * grow a q.1 q.2.1)) hq
    fun s hs hsq => by
      rw [abs_of_nonneg (massPhoton_nonneg hT.le hs.le)]
      refine (massPhoton_le_rpow hT hs h0 h1).trans ?_
      gcongr
      unfold grow
      calc s ^ a ≤ (2 * (1 + q.1 ^ 2 + q.2.1 ^ 2)) ^ a := by
            gcongr
            linarith
        _ = 2 ^ a * (1 + q.1 ^ 2 + q.2.1 ^ 2) ^ a := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ (1 : ℝ) * (1 + q.1 ^ 2 + q.2.1 ^ 2) ^ a := by
            gcongr
            norm_num
        _ = _ := by rw [Real.rpow_one]
  have := le_abs_self (photonSum (massPhoton T) q)
  linarith

theorem measurable_photonSum_massPhoton :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ => photonSum (massPhoton p.2) p.1 := by
  have m := measurable_thirdSq.comp
    (measurable_fst : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ => p.1)
  exact ((measurable_massPhoton.comp (measurable_snd.prodMk
    (by fun_prop : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1 ^ 2))).add
    (measurable_massPhoton.comp (measurable_snd.prodMk
      (by fun_prop : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.2.1 ^ 2)))).add
    (measurable_massPhoton.comp (measurable_snd.prodMk m))

/-! ### The integral at one mass -/

/-- The integral that defines `heavyLbl T` converges absolutely. -/
theorem integrableOn_heavyLbl {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun q => integrand 1 q * photonSum (massPhoton T) q) domain :=
  integrableOn_integrand_mul one_pos (measurable_photonSum
    (measurable_massPhoton.comp (measurable_const.prodMk measurable_id)))
    (D := 6 * T ^ (-(1 / 8) : ℝ)) fun q hq => by
      rw [abs_of_nonneg (photonSum_nonneg (fun s hs => massPhoton_nonneg hT.le hs.le) hq)]
      exact (photonSum_massPhoton_le (a := 1 / 8) (by norm_num) (by norm_num) hT hq).trans_eq
        (mul_assoc _ _ _).symm

/-- **The bound for a heavy photon.** Every weight which the integrand allows gives a power of
`T`. -/
theorem abs_heavyLbl_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ha : Grows a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 0 < T → |heavyLbl T| ≤ C * T ^ (-a) := by
  refine ⟨1 / (24 * Real.pi) * (6 * ∫ q in domain, |integrand 1 q * grow a q.1 q.2.1|),
    by positivity, fun T hT => ?_⟩
  unfold heavyLbl
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (24 * Real.pi)), mul_assoc]
  gcongr
  calc |∫ q in domain, integrand 1 q * photonSum (massPhoton T) q|
      ≤ ∫ q in domain, 6 * T ^ (-a) * |integrand 1 q * grow a q.1 q.2.1| := by
        refine norm_integral_le_of_norm_le
          (f := fun q => integrand 1 q * photonSum (massPhoton T) q)
          (ha.norm.const_mul (6 * T ^ (-a))) ?_
        refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
        have g0 : 0 ≤ grow a q.1 q.2.1 := by unfold grow; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg g0,
          abs_of_nonneg (photonSum_nonneg (fun s hs => massPhoton_nonneg hT.le hs.le) hq)]
        calc _ ≤ |integrand 1 q| * (6 * (T ^ (-a) * grow a q.1 q.2.1)) := by
              gcongr
              exact photonSum_massPhoton_le h0 h1 hT hq
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

/-! ### The exchange of the integrals -/

private theorem integrable_pair : Integrable
    (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      integrand 1 p.1 * (massWeight p.2 * photonSum (massPhoton p.2) p.1))
    ((volume.restrict domain).prod (volume.restrict (Ioi 4))) := by
  have h := (grows_eighth.norm.mul_prod
    (integrableOn_massWeight_mul_rpow (a := 1 / 8) (by norm_num))).const_mul 6
  refine Integrable.mono' h ?_ ?_
  · have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × ℝ => integrand 1 p.1)
        ((volume.restrict domain).prod (volume.restrict (Ioi 4))) :=
      (integrableOn_lblMaster one_pos).aestronglyMeasurable.comp_fst
    exact h1.mul ((measurable_massWeight.comp measurable_snd).mul
      measurable_photonSum_massPhoton).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_domain.prod measurableSet_Ioi) ?_
    rintro ⟨q, T⟩ ⟨hq, hT⟩
    have h4 : (4 : ℝ) < T := hT
    have hT0 : 0 < T := by linarith
    have w0 := massWeight_nonneg hT0.le
    have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
    have p0 := photonSum_nonneg (fun s hs => massPhoton_nonneg hT0.le hs.le) hq
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg w0, abs_of_nonneg g0, abs_of_nonneg p0]
    calc _ ≤ |integrand 1 q| * (massWeight T *
          (6 * (T ^ (-(1 / 8) : ℝ) * grow (1 / 8) q.1 q.2.1))) := by
          gcongr
          exact photonSum_massPhoton_le (by norm_num) (by norm_num) hT0 hq
      _ = _ := by ring

private theorem photonSum_piHatTwo {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    photonSum piHatTwo q = ∫ T in Ioi 4, massWeight T * photonSum (massPhoton T) q := by
  have i : ∀ s : ℝ, 0 < s → IntegrableOn (fun T => massWeight T * massPhoton T s) (Ioi 4) :=
    fun s hs => by
      refine Integrable.mono' ((integrableOn_massWeight_mul_rpow one_pos).mul_const s)
        (measurable_massWeight.mul (measurable_massPhoton.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun T hT => ?_)
      have h4 : (4 : ℝ) < T := hT
      have hT0 : 0 < T := by linarith
      have w0 := massWeight_nonneg hT0.le
      rw [Real.norm_of_nonneg (mul_nonneg w0 (massPhoton_nonneg hT0.le hs.le)), mul_assoc]
      gcongr
      simpa using massPhoton_le_rpow hT0 hs zero_le_one le_rfl
  have s1 := pow_pos hq.1 2
  have s2 := pow_pos hq.2.1 2
  have s3 := thirdSq_pos hq.1 hq.2.1 hq.2.2.1
  have i12 : IntegrableOn (fun T => massWeight T * massPhoton T (q.1 ^ 2) +
      massWeight T * massPhoton T (q.2.1 ^ 2)) (Ioi 4) := (i _ s1).add (i _ s2)
  unfold photonSum
  simp only [mul_add]
  rw [integral_add i12 (i _ s3), integral_add (i _ s1) (i _ s2),
    piHatTwo_eq_integral s1.le, piHatTwo_eq_integral s2.le, piHatTwo_eq_integral s3.le]

/-- **The coefficient of group IV(a) as an integral over the squared mass of a photon.** -/
theorem a1EightSetIVa_eq_integral :
    a1EightSetIVa = ∫ T in Ioi 4, massWeight T * heavyLbl T := by
  have h : ∫ q in domain, integrand 1 q * photonSum piHatTwo q = ∫ T in Ioi 4,
      massWeight T * ∫ q in domain, integrand 1 q * photonSum (massPhoton T) q := by
    calc _ = ∫ q in domain, ∫ T in Ioi 4,
          integrand 1 q * (massWeight T * photonSum (massPhoton T) q) :=
        setIntegral_congr_fun measurableSet_domain fun q hq => by
          rw [integral_const_mul, photonSum_piHatTwo hq]
      _ = _ := integral_integral_swap integrable_pair
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun T => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        beta_reduce
        ring
  unfold a1EightSetIVa heavyLbl
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  beta_reduce
  ring

/-- The integral over the photon mass converges absolutely. -/
theorem integrableOn_massWeight_mul_heavyLbl :
    IntegrableOn (fun T => massWeight T * heavyLbl T) (Ioi 4) := by
  have h := integrable_pair.integral_prod_right.const_mul (1 / (24 * Real.pi))
  refine h.congr (ae_of_all _ fun T => ?_)
  simp only [heavyLbl]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  ring

end QED.FourLoop.LoopA
end
