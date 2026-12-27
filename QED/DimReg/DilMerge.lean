/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Values of integrals with equal lines

Let `f` map the lines `ι` onto the lines `κ`, and let `X j` be the sum of the parameters `x i` of
the lines with `f i = j`. If the powers `k i + 1` add up to `n j + 1`, then the density
`∏ x i ^ k i / (k i)! * G X` in the parameters `x` has the same value as the density
`∏ X j ^ n j / (n j)! * G X` in the parameters `X`: this is `HasVal.merge`. No condition on `G` is
needed.
-/

@[expose] public section

open MeasureTheory Set ENNReal

namespace QED.DimReg.DilVal

/-! ### The measures `x ^ k / k! dx` -/

/-- The point mass at `0` for `n = 0` and `x ^ (n - 1) / (n - 1)! dx` on `x > 0` for `n > 0`. -/
noncomputable def powMeas : ℕ → Measure ℝ
  | 0 => .dirac 0
  | k + 1 => (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ k / k.factorial)

instance (n : ℕ) : SigmaFinite (powMeas n) := by
  cases n with
  | zero => exact inferInstanceAs (SigmaFinite (Measure.dirac (0 : ℝ)))
  | succ k => exact inferInstanceAs (SigmaFinite ((volume.restrict (Ioi 0)).withDensity _))

theorem lintegral_powMeas (k : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂powMeas (k + 1) =
      ∫⁻ x, (Ioi 0).indicator (fun x => ENNReal.ofReal (x ^ k / k.factorial) * g x) x := by
  rw [powMeas, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_indicator measurableSet_Ioi]
  rfl

theorem powMeas_one_conv (k : ℕ) : powMeas 1 ∗ powMeas (k + 1) = powMeas (k + 2) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_conv hg, lintegral_powMeas _ (by fun_prop), lintegral_powMeas _ hg]
  let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y ^ k / k.factorial)
  have hw : Measurable w := by fun_prop
  have e1 (x : ℝ) : (Ioi 0).indicator (fun x => ENNReal.ofReal (x ^ 0 / Nat.factorial 0) *
      ∫⁻ y, g (x + y) ∂powMeas (k + 1)) x =
        ∫⁻ y, (Ioi 0).indicator 1 x * (Ioi 0).indicator w y * g (x + y) := by
    rw [show (fun x => ENNReal.ofReal (x ^ 0 / Nat.factorial 0) *
        ∫⁻ y, g (x + y) ∂powMeas (k + 1)) = fun x => ENNReal.ofReal (x ^ 0 / Nat.factorial 0) *
          ∫⁻ y, (Ioi 0).indicator (fun y => w y * g (x + y)) y from funext fun x => by
      rw [lintegral_powMeas k (g := fun y => g (x + y)) (by fun_prop)]]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hx, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        ENNReal.ofReal_one, one_mul, Pi.one_apply]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy, w]
    · simp [indicator_of_notMem hx]
  have m1 : Measurable fun p : ℝ × ℝ =>
      (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) p.1 * (Ioi 0).indicator w p.2 * g (p.1 + p.2) :=
    (((measurable_one.indicator measurableSet_Ioi).comp measurable_fst).mul
      ((hw.indicator measurableSet_Ioi).comp measurable_snd)).mul
        (hg.comp (measurable_fst.add measurable_snd))
  have m2 : Measurable fun p : ℝ × ℝ =>
      (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (p.2 - p.1) * (Ioi 0).indicator w p.1 * g p.2 :=
    (((measurable_one.indicator measurableSet_Ioi).comp (measurable_snd.sub measurable_fst)).mul
      ((hw.indicator measurableSet_Ioi).comp measurable_fst)).mul (hg.comp measurable_snd)
  simp only [e1]
  rw [lintegral_lintegral_swap m1.aemeasurable]
  have e2 (y : ℝ) : ∫⁻ x, (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x * (Ioi 0).indicator w y *
      g (x + y) = ∫⁻ z, (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (z - y) *
        (Ioi 0).indicator w y * g z := by
    rw [← lintegral_sub_right_eq_self _ y]
    simp only [sub_add_cancel]
  simp only [e2]
  rw [lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hz]
    have m3 : Measurable fun y : ℝ =>
        (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (z - y) * (Ioi 0).indicator w y :=
      ((measurable_one.indicator measurableSet_Ioi).comp (measurable_const.sub measurable_id)).mul
        (hw.indicator measurableSet_Ioi)
    rw [lintegral_mul_const _ m3]
    congr 1
    have e3 (y : ℝ) : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (z - y) * (Ioi 0).indicator w y =
        (Ioo 0 z).indicator w y := by
      by_cases h1 : 0 < y <;> by_cases h2 : y < z <;> simp [indicator, h1, h2]
    simp only [e3]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hz),
        intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      simp
    · exact ((by fun_prop : Continuous fun y : ℝ => y ^ k / k.factorial).integrableOn_Icc
        (a := 0) (b := z)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have := hy.1.le
      positivity
  · rw [indicator_of_notMem hz, lintegral_eq_zero_iff (by exact m2.comp measurable_prodMk_right)]
    refine .of_forall fun y => ?_
    simp only [mem_Ioi, not_lt] at hz
    by_cases h1 : 0 < y
    · have : ¬ 0 < z - y := by linarith
      simp [indicator, this]
    · simp [indicator, h1]

theorem powMeas_conv (a b : ℕ) : powMeas a ∗ powMeas b = powMeas (a + b) := by
  have h1 (n : ℕ) : powMeas 1 ∗ powMeas n = powMeas (n + 1) := by
    cases n with
    | zero => exact Measure.conv_dirac_zero _
    | succ k => exact powMeas_one_conv k
  induction a with
  | zero => rw [zero_add]; exact Measure.dirac_zero_conv _
  | succ a ih =>
    rw [← h1, Measure.conv_assoc, ih, h1]
    congr 1
    omega

/-- **The sum of the coordinates.** -/
theorem map_sum_powMeas (ι : Type*) [Fintype ι] (ν : ι → ℕ) :
    (Measure.pi fun i => powMeas (ν i)).map (fun x => ∑ i, x i) = powMeas (∑ i, ν i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ ν : ι → ℕ,
    (Measure.pi fun i => powMeas (ν i)).map (fun x => ∑ i, x i) = powMeas (∑ i, ν i))
    (fun α β _ e h ν => ?_) (fun ν => ?_) (fun α _ h ν => ?_) ι ν
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := (measurePreserving_piCongrLeft (fun i => powMeas (ν i)) e).map_eq
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), ← Equiv.sum_comp e ν, ← h]
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by
      simp [MeasurableEquiv.coe_piCongrLeft]
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Measure.map_const, Measure.pi_of_empty]
    simp [powMeas]
  · rw [← Measure.pi_map_piOptionEquivProd, Measure.map_map (by fun_prop) (by fun_prop),
      Fintype.sum_option, ← powMeas_conv, Measure.conv_comm, Measure.conv, ← h,
      ← Measure.map_id (μ := powMeas (ν none)), Measure.map_prod_map _ _ (by fun_prop)
        measurable_id, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
    congr 1
    funext x
    simp only [Function.comp_apply, Fintype.sum_option]
    exact add_comm _ _

/-! ### Merging equal lines -/

section Merge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)

/-- The sums of the parameters of the lines with the same image. -/
def merge {R : Type*} [AddCommMonoid R] (x : ι → R) (j : κ) : R := ∑ i with f i = j, x i

omit [DecidableEq κ] in
/-- The product measure on a disjoint union. -/
theorem pi_sigma_eq {F : κ → Type*} [∀ j, Fintype (F j)] (ν : (Σ j, F j) → ℕ) :
    (Measure.pi fun j => Measure.pi fun i => powMeas (ν ⟨j, i⟩)).map
      (fun x (p : Σ j, F j) => x p.1 p.2) = Measure.pi fun p => powMeas (ν p) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs)]
  have : (fun (x : ∀ j, F j → ℝ) (p : Σ j, F j) => x p.1 p.2) ⁻¹' univ.pi s =
      univ.pi fun j => univ.pi fun i => s ⟨j, i⟩ := by
    ext x
    simp [Sigma.forall]
  rw [this, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => Measure.pi_pi _ _

/-- **The sums over the fibres.** -/
theorem map_merge_powMeas (ν : ι → ℕ) :
    (Measure.pi fun i => powMeas (ν i)).map (merge f) =
      Measure.pi fun j => powMeas (merge f ν j) := by
  let e := (Equiv.sigmaFiberEquiv f).symm
  have h1 := (measurePreserving_piCongrLeft
    (fun i => powMeas (ν i)) (Equiv.sigmaFiberEquiv f)).map_eq
  have h2 (j : κ) := map_sum_powMeas {i // f i = j} fun i => ν i
  have h3 (j : κ) : ∑ i : {i // f i = j}, ν i = merge f ν j :=
    (Finset.sum_subtype _ (by simp) _).symm
  have h4 (j : κ) : SigmaFinite ((Measure.pi fun i : {i // f i = j} => powMeas (ν i)).map
      fun x => ∑ i, x i) := by rw [h2]; infer_instance
  have hm : Measurable (merge f : (ι → ℝ) → κ → ℝ) := by unfold merge; fun_prop
  rw [← h1, Measure.map_map hm (by fun_prop),
    ← pi_sigma_eq (F := fun j => {i // f i = j}) (fun p => ν (Equiv.sigmaFiberEquiv f p)),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [← h3, ← h2]
  rw [← Measure.pi_map_pi fun j => by fun_prop]
  congr 1
  funext x j
  simp only [Function.comp_apply, merge]
  rw [Finset.sum_subtype (p := fun i => f i = j) _ (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  have := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) (Equiv.sigmaFiberEquiv f)
    (fun p : Σ j, {i // f i = j} => x p.1 p.2) ⟨f i, i, rfl⟩
  exact this

/-- The weight `∏ x i ^ k i / (k i)!`. -/
noncomputable def weight (k : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, x i ^ k i / (k i).factorial

theorem weight_nonneg (k : ι → ℕ) {x : ι → ℝ} (hx : x ∈ orth ι) : 0 ≤ weight k x :=
  Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (mem_orth.1 hx i).le _) (Nat.cast_nonneg _)

/-- The integral of a product of functions of the coordinates. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] (μ : Measure ℝ) [SigmaFinite μ]
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ y, g i y ∂μ := by
  have hm {ι : Type _} [Fintype ι] (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
      Measurable fun x : ι → ℝ => ∏ i, g i (x i) :=
    Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ g : ι → ℝ → ℝ≥0∞,
    (∀ i, Measurable (g i)) → ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ => μ) =
      ∏ i, ∫⁻ y, g i y ∂μ) (fun α β _ e h g hg => ?_) (fun g _ => ?_)
      (fun α _ h g hg => ?_) ι g hg
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← (measurePreserving_piCongrLeft (fun _ => μ) e).map_eq,
      lintegral_map (hm g hg) (by fun_prop), ← Equiv.prod_comp e, ← h _ fun i => hg (e i)]
    refine lintegral_congr fun x => ?_
    rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => by simp [MeasurableEquiv.coe_piCongrLeft]
  · rw [Measure.pi_of_empty]
    simp
  · rw [← Measure.pi_map_piOptionEquivProd (fun _ : Option α => μ),
      lintegral_map (hm g hg) (by fun_prop), Fintype.prod_option, ← h _ fun i => hg (some i),
      mul_comm,
      ← lintegral_prod_mul (hm _ fun i => hg (some i)).aemeasurable (hg none).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Fintype.prod_option]
    exact mul_comm _ _

theorem pi_powMeas (k : ι → ℕ) : (Measure.pi fun i => powMeas (k i + 1)) =
    (volume.restrict (orth ι)).withDensity fun x => ENNReal.ofReal (weight k x) := by
  refine Measure.pi_eq fun s hs => ?_
  have h1 : volume.restrict (orth ι) = Measure.pi fun _ => volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_pi_pi _ _
  have h2 : ∫⁻ x in univ.pi s, ENNReal.ofReal (weight k x) ∂volume.restrict (orth ι) =
      ∫⁻ x, ∏ i, (s i).indicator (fun y => ENNReal.ofReal (y ^ k i / (k i).factorial)) (x i)
        ∂volume.restrict (orth ι) := by
    rw [← lintegral_indicator (.univ_pi hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    by_cases h : x ∈ univ.pi s
    · rw [indicator_of_mem h, weight, ENNReal.ofReal_prod_of_nonneg fun i _ =>
        div_nonneg (pow_nonneg (mem_orth.1 hx i).le _) (Nat.cast_nonneg _)]
      exact Finset.prod_congr rfl fun i _ => by rw [indicator_of_mem (h i (mem_univ i))]
    · rw [indicator_of_notMem h]
      simp only [mem_pi, mem_univ, true_imp_iff, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (.univ_pi hs), h2, h1,
    lintegral_pi_prod (volume.restrict (Ioi 0)) fun i => ?_]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [powMeas, withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  · exact (by fun_prop : Measurable fun y : ℝ =>
      ENNReal.ofReal (y ^ k i / (k i).factorial)).indicator (hs i)

theorem integrable_powMeas (k : ι → ℕ) (G : (ι → ℝ) → ℂ) :
    Integrable G (Measure.pi fun i => powMeas (k i + 1)) ↔
      IntegrableOn (fun x => (weight k x : ℂ) * G x) (orth ι) := by
  rw [pi_powMeas, integrable_withDensity_iff_integrable_smul' (by unfold weight; fun_prop)
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  rw [ENNReal.toReal_ofReal (weight_nonneg k hx), Complex.real_smul]

theorem integral_powMeas (k : ι → ℕ) (G : (ι → ℝ) → ℂ) :
    ∫ x, G x ∂(Measure.pi fun i => powMeas (k i + 1)) =
      ∫ x in orth ι, (weight k x : ℂ) * G x := by
  rw [pi_powMeas, integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  rw [ENNReal.toReal_ofReal (weight_nonneg k hx), Complex.real_smul]

theorem weight_scale (k : ι → ℕ) (μ : ι → ℤ) (t : ℝ) (x : ι → ℝ) :
    weight k (fun i => t ^ μ i * x i) = (∏ i, (t ^ μ i) ^ k i) * weight k x := by
  simp only [weight, ← Finset.prod_mul_distrib, mul_pow, mul_div_assoc]

/-- The function that multiplies the weight after the operators of a list. -/
noncomputable def appW (n : κ → ℕ) : List (Dil κ) → ((κ → ℝ) → ℂ) → (κ → ℝ) → ℂ
  | [], G => G
  | p :: A, G => fun X => (∏ j, ((p.t : ℂ) ^ p.μ j) ^ (n j + 1)) *
      appW n A G (fun j => p.t ^ p.μ j * X j) - p.c * appW n A G X

omit [DecidableEq κ] in
theorem app_weight (n : κ → ℕ) (G : (κ → ℝ) → ℂ) : ∀ (A : List (Dil κ)) (X : κ → ℝ),
    app A (fun X => (weight n X : ℂ) * G X) X = weight n X * appW n A G X
  | [], X => rfl
  | p :: A, X => by
    have hp : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.pos.ne'
    simp only [app, appW, dil, app_weight n G A, weight_scale, pow_succ, Finset.prod_mul_distrib,
      ← DilVal.prod_zpow_eq hp]
    push_cast
    ring

variable {f}

omit [Fintype κ] in
theorem merge_scale (μ : κ → ℤ) (t : ℝ) (x : ι → ℝ) :
    merge f (fun i => t ^ μ (f i) * x i) = fun j => t ^ μ j * merge f x j := by
  funext j
  simp only [merge, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

theorem prod_merge {M : Type*} [CommMonoid M] {k : ι → ℕ} {n : κ → ℕ}
    (h : ∀ j, merge f (fun i => k i + 1) j = n j + 1) (a : κ → M) :
    ∏ j, a j ^ (n j + 1) = ∏ i, a (f i) ^ (k i + 1) := by
  rw [← Finset.prod_fiberwise Finset.univ f fun i => a (f i) ^ (k i + 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← h, merge, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

theorem app_merge {k : ι → ℕ} {n : κ → ℕ} (h : ∀ j, merge f (fun i => k i + 1) j = n j + 1)
    (G : (κ → ℝ) → ℂ) : ∀ (A : List (Dil κ)) (x : ι → ℝ),
    app (A.map fun p => ⟨p.μ ∘ f, p.t, p.c, p.pos, p.ne_one⟩)
      (fun x => (weight k x : ℂ) * G (merge f x)) x = weight k x * appW n A G (merge f x)
  | [], X => rfl
  | p :: A, X => by
    have hp : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.pos.ne'
    simp only [List.map_cons, app, appW, dil, app_merge h G A, weight_scale, prod_merge h,
      Function.comp_apply, merge_scale]
    simp only [pow_succ, Finset.prod_mul_distrib, ← DilVal.prod_zpow_eq hp]
    push_cast
    ring

/-- **Equal lines can be merged**: the powers of the lines with the same image add up, and the
value does not change. -/
theorem HasVal.merge {k : ι → ℕ} {n : κ → ℕ} (h : ∀ j, merge f (fun i => k i + 1) j = n j + 1)
    {G : (κ → ℝ) → ℂ} {v : ℂ} (hG : HasVal (fun X => (weight n X : ℂ) * G X) v) :
    HasVal (fun x => (weight k x : ℂ) * G (DilVal.merge f x)) v := by
  obtain ⟨A, hA, hv⟩ := hG
  have hm : Measurable (DilVal.merge f : (ι → ℝ) → κ → ℝ) := by unfold DilVal.merge; fun_prop
  have h1 := map_merge_powMeas f fun i => k i + 1
  simp only [h] at h1
  have e1 : app A (fun X => (weight n X : ℂ) * G X) = fun X => (weight n X : ℂ) *
      appW n A G X := funext (app_weight n G A)
  rw [e1] at hA hv
  rw [← integrable_powMeas, ← h1] at hA
  rw [← integral_powMeas, ← h1, integral_map hm.aemeasurable hA.aestronglyMeasurable,
    integral_powMeas k fun x => appW n A G (DilVal.merge f x)] at hv
  refine ⟨A.map fun p => ⟨p.μ ∘ f, p.t, p.c, p.pos, p.ne_one⟩, ?_, ?_⟩
  · rw [funext (app_merge h G A)]
    exact (integrable_powMeas k fun x => appW n A G (DilVal.merge f x)).1
      (hA.comp_measurable hm)
  · rw [funext (app_merge h G A), hv]
    simp [fac, Function.comp_def]

end Merge

end QED.DimReg.DilVal
