/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
public import QED.ThreeLoopE.SetETraceNumerator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wick's rule for Gaussian integrals with a complex shift

* `integral_exp_neg_sum`: a product of denominators with positive real part as an integral over
  positive parameters.
* `integral_shifted_gaussian_linear`: the integral of a Gaussian times a product of linear forms is
  the sum over all pairings of the forms. The form is any positive definite real matrix, the
  variables are vectors with `D` components, and the shift is complex.
* `integral_shifted_gaussian_multilinear`: the same for a function that is linear in each of `N`
  elements of a complex vector space, for example matrices.
* `integral_gaussian_linear`, `integral_gaussian_multilinear`: the same in four dimensions.
  Each statement contains the absolute convergence of its integral.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal (orth)
open QED.ThreeLoopE.SetETrace (SeSpinMatrix)
open scoped BigOperators Classical

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The ways to pair some of `N` indices: the involutions. A fixed point is an index without a
partner. -/
def pairings (N : ℕ) : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun σ => ∀ e, σ (σ e) = e

/-- The quadratic form `∑ M i j (x i + c i) (x j + c j)` for vectors with `D` components, with real
variables `x` and a complex shift `c`. -/
def gaussianExponent {ι : Type} [Fintype ι] {D : ℕ} (M : Matrix ι ι ℝ) (c : ι → Fin D → ℂ)
    (x : ι → Fin D → ℝ) : ℂ :=
  ∑ μ, ∑ i, ∑ j, (M i j : ℂ) * ((x i μ + c i μ) * (x j μ + c j μ))

/-- **Several denominators at once.** -/
theorem integral_exp_neg_sum :
    ∀ (N : ℕ) (E : Fin N → ℂ), (∀ e, 0 < (E e).re) →
  IntegrableOn (fun s : Fin N → ℝ => Complex.exp (-∑ e, (s e : ℂ) * E e)) (orth (Fin N)) ∧
  ∫ s in orth (Fin N), Complex.exp (-∑ e, (s e : ℂ) * E e) = ∏ e, (E e)⁻¹ := by
  intro N E hE
  let f (e : Fin N) (x : ℝ) := Complex.exp (-E e * (x : ℂ))
  have hfactor (s : Fin N → ℝ) :
      Complex.exp (-∑ e, (s e : ℂ) * E e) = ∏ e, f e (s e) := by
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro e _
    change Complex.exp (-((s e : ℂ) * E e)) = Complex.exp (-E e * (s e : ℂ))
    congr 1
    ring
  have hmeasure : (volume : Measure (Fin N → ℝ)).restrict (orth (Fin N)) =
      Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ioi 0)) := by
    rw [volume_pi, orth, Measure.restrict_pi_pi]
  have hneg (e : Fin N) : (-E e).re < 0 := by simpa using hE e
  simp only [hfactor, IntegrableOn, hmeasure]
  refine ⟨Integrable.fintype_prod (fun e => integrableOn_exp_mul_complex_Ioi (hneg e) 0), ?_⟩
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro e _
  dsimp only [f]
  rw [integral_exp_mul_complex_Ioi (hneg e)]
  simp

section PairingRecurrence

variable {α : Type} [Fintype α] [LinearOrder α]

/-- Involutions that fix every index outside the indicated set. -/
private def supportedPairings (s : Finset α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun σ => Function.Involutive σ ∧ ∀ i ∉ s, σ i = i)

/-- The membership condition for involutions on a subset. -/
private theorem mem_supportedPairings {s : Finset α} {σ : Equiv.Perm α} :
    σ ∈ supportedPairings s ↔ Function.Involutive σ ∧ ∀ i ∉ s, σ i = i := by
  simp [supportedPairings]

/-- The partner of a retained index is retained. -/
private theorem partner_mem {s : Finset α} {σ : Equiv.Perm α}
    (hσ : σ ∈ supportedPairings s) {i : α} (hi : i ∈ s) : σ i ∈ s := by
  obtain ⟨hinv, hfix⟩ := mem_supportedPairings.mp hσ
  by_contra h
  exact h ((hinv i).symm.trans (hfix _ h) ▸ hi)

omit [Fintype α] in

/-- An involution preserving a two-element block commutes with its swap. -/
private theorem swap_commutes {σ : Equiv.Perm α} (hinv : Function.Involutive σ)
    {i j : α} (hij : (σ i = i ∧ σ j = j) ∨ (σ i = j ∧ σ j = i)) (k : α) :
    σ (Equiv.swap i j k) = Equiv.swap i j (σ k) := by
  by_cases hki : k = i
  · subst k
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [hi, hj]
  by_cases hkj : k = j
  · subst k
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [hi, hj]
  have hσki : σ k ≠ i := by
    intro h
    have he := (hinv k).symm.trans (congrArg σ h)
    rcases hij with ⟨hi, _⟩ | ⟨hi, _⟩
    · exact hki (he.trans hi)
    · exact hkj (he.trans hi)
  have hσkj : σ k ≠ j := by
    intro h
    have he := (hinv k).symm.trans (congrArg σ h)
    rcases hij with ⟨_, hj⟩ | ⟨_, hj⟩
    · exact hkj (he.trans hj)
    · exact hki (he.trans hj)
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hσki hσkj]

omit [Fintype α] in

/-- Adding or removing a two-element block preserves involutivity. -/
private theorem swap_involutive {σ : Equiv.Perm α} (hinv : Function.Involutive σ)
    {i j : α} (hij : (σ i = i ∧ σ j = j) ∨ (σ i = j ∧ σ j = i)) :
    Function.Involutive (σ.trans (Equiv.swap i j)) := by
  intro k
  simpa only [Equiv.trans_apply, swap_commutes hinv hij, Equiv.swap_apply_self] using hinv k

/-- Add the pair consisting of the two erased indices. -/
private theorem pair_insert {s : Finset α} {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    {σ : Equiv.Perm α} (hσ : σ ∈ supportedPairings ((s.erase i).erase j)) :
    σ.trans (Equiv.swap i j) ∈ (supportedPairings s).filter (fun τ => τ i = j) := by
  obtain ⟨hinv, hfix⟩ := mem_supportedPairings.mp hσ
  have hsi : σ i = i := hfix i (by simp)
  have hsj : σ j = j := hfix j (by simp)
  apply Finset.mem_filter.mpr
  refine ⟨mem_supportedPairings.mpr ⟨swap_involutive hinv (.inl ⟨hsi, hsj⟩), ?_⟩, ?_⟩
  · intro k hk
    have hsk : σ k = k := hfix k (fun h => hk (Finset.erase_subset _ _
      (Finset.erase_subset _ _ h)))
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    have hkj : k ≠ j := fun h => hk (h ▸ hj)
    simp [hsk, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp [hsi]

/-- Remove the pair linking two specified indices. -/
private theorem pair_remove {s : Finset α} {i j : α}
    {σ : Equiv.Perm α} (hσ : σ ∈ (supportedPairings s).filter (fun τ => τ i = j)) :
    σ.trans (Equiv.swap i j) ∈ supportedPairings ((s.erase i).erase j) := by
  obtain ⟨hs, hsi⟩ := Finset.mem_filter.mp hσ
  obtain ⟨hinv, hfix⟩ := mem_supportedPairings.mp hs
  have hsj : σ j = i := hsi ▸ hinv i
  refine mem_supportedPairings.mpr ⟨swap_involutive hinv (.inr ⟨hsi, hsj⟩), ?_⟩
  intro k hk
  by_cases hki : k = i
  · subst k; simp [hsi]
  by_cases hkj : k = j
  · subst k; simp [hsj]
  have h : k ∉ s := fun hm => hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hm⟩⟩)
  simp [hfix k h, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The factor contributed by a fixed point or by the smaller endpoint of a pair. -/
private def pairingFactor (a : α → ℂ) (K : α → α → ℂ) (σ : Equiv.Perm α) (i : α) : ℂ :=
  if σ i = i then a i else if i < σ i then K i (σ i) else 1

/-- The total weight of the supported involutions. -/
private def pairingSum (a : α → ℂ) (K : α → α → ℂ) (s : Finset α) : ℂ :=
  ∑ σ ∈ supportedPairings s, ∏ i ∈ s, pairingFactor a K σ i

/-- The empty set has one pairing with weight one. -/
private theorem pairingSum_empty (a : α → ℂ) (K : α → α → ℂ) :
    pairingSum a K ∅ = 1 := by
  have hempty : supportedPairings (∅ : Finset α) = {Equiv.refl α} := by
    ext σ
    rw [mem_supportedPairings, Finset.mem_singleton]
    constructor
    · intro h
      exact Equiv.ext (fun i => h.2 i (by simp))
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  simp [pairingSum, hempty]

/-- The fiber in which the distinguished index is fixed consists of the smaller involutions. -/
private theorem pairing_fixed_fiber {s : Finset α} {i : α} :
    (supportedPairings s).filter (fun σ => σ i = i) = supportedPairings (s.erase i) := by
  ext σ
  simp only [Finset.mem_filter, mem_supportedPairings]
  constructor
  · rintro ⟨⟨hinv, hfix⟩, hi⟩
    refine ⟨hinv, fun k hk => ?_⟩
    by_cases h : k = i
    · exact h ▸ hi
    · exact hfix k (fun hm => hk (Finset.mem_erase.mpr ⟨h, hm⟩))
  · rintro ⟨hinv, hfix⟩
    exact ⟨⟨hinv, fun k hk => hfix k (fun hm => hk (Finset.erase_subset _ _ hm))⟩,
      hfix i (by simp)⟩

/-- The weight of a pairing after inserting a specified pair. -/
private theorem pairing_insert_weight (a : α → ℂ) (K : α → α → ℂ)
    (hK : ∀ i j, K i j = K j i) {s : Finset α} {i j : α} (hi : i ∈ s)
    (hj : j ∈ s.erase i) {σ : Equiv.Perm α} (hσ : σ ∈ supportedPairings ((s.erase i).erase j)) :
    (∏ k ∈ s, pairingFactor a K (σ.trans (Equiv.swap i j)) k) =
      K i j * ∏ k ∈ (s.erase i).erase j, pairingFactor a K σ k := by
  obtain ⟨hinv, hfix⟩ := mem_supportedPairings.mp hσ
  have hsi : σ i = i := hfix i (by simp)
  have hsj : σ j = j := hfix j (by simp)
  have hji := Finset.ne_of_mem_erase hj
  have hprod :
      ∏ k ∈ (s.erase i).erase j, pairingFactor a K (σ.trans (Equiv.swap i j)) k =
        ∏ k ∈ (s.erase i).erase j, pairingFactor a K σ k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hm := partner_mem hσ hk
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hmj := Finset.ne_of_mem_erase hm
    simp only [pairingFactor, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj]
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc, hprod]
  congr 1
  rcases lt_or_gt_of_ne hji.symm with h | h
  · simp [pairingFactor, hsi, hsj, hji, hji.symm, h, h.not_gt]
  · simp [pairingFactor, hsi, hsj, hji, hji.symm, h, h.not_gt, hK j i]

/-- Split the involutions according to whether the chosen index is fixed or paired. -/
private theorem pairingSum_erase (a : α → ℂ) (K : α → α → ℂ)
    (hK : ∀ i j, K i j = K j i) {s : Finset α} {i : α} (hi : i ∈ s) :
    pairingSum a K s = a i * pairingSum a K (s.erase i) +
      ∑ j ∈ s.erase i, K i j * pairingSum a K ((s.erase i).erase j) := by
  classical
  unfold pairingSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := supportedPairings s)
    (t := s) (g := fun σ => σ i) (fun _ hσ => partner_mem hσ hi),
    ← Finset.add_sum_erase _ _ hi, pairing_fixed_fiber]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [← Finset.mul_prod_erase _ _ hi]
    have hsi := (mem_supportedPairings.mp hσ).2 i (by simp)
    simp [pairingFactor, hsi]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun σ _ => σ.trans (Equiv.swap i j))
      (fun _ hσ => pair_insert hi (Finset.mem_of_mem_erase hj) hσ) ?_ ?_ ?_
    · intro σ _ τ _ heq
      exact Equiv.ext (fun k => (Equiv.swap i j).injective (Equiv.congr_fun heq k))
    · intro τ hτ
      refine ⟨τ.trans (Equiv.swap i j), pair_remove hτ, ?_⟩
      ext k
      simp
    · intro σ hσ
      exact (pairing_insert_weight a K hK hi hj hσ).symm

end PairingRecurrence

section GaussianPolynomials

/-- One coordinate of a shifted Gaussian, multiplied by a power of that coordinate. -/
private def gaussianPower (d : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-((x : ℂ) + d) ^ 2) * ((x : ℂ) + d) ^ n

/-- Every shifted Gaussian power has an integrable real Gaussian majorant. -/
private theorem gaussianPower_integrable (d : ℂ) (n : ℕ) :
    Integrable (gaussianPower d n) := by
  let B := 1 + ‖d‖
  let C := Real.exp (d.re ^ 2 + d.im ^ 2) * B ^ n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h0 : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hn : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(1 / 2) * x ^ 2)) := by
    have h : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    convert (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) h).norm using 1
    ext x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, Real.rpow_natCast, abs_pow]
  refine ((h0.add hn).const_mul C).mono' (by unfold gaussianPower; fun_prop) ?_
  filter_upwards with x
  have hexp :
      ‖Complex.exp (-((x : ℂ) + d) ^ 2)‖ ≤
        Real.exp (d.re ^ 2 + d.im ^ 2) * Real.exp (-(1 / 2) * x ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]
    nlinarith [sq_nonneg (x + 2 * d.re)]
  have hpow : ‖(x : ℂ) + d‖ ^ n ≤ B ^ n * (1 + |x| ^ n) := by
    have htri : ‖(x : ℂ) + d‖ ≤ |x| + ‖d‖ := by
      simpa using norm_add_le (x : ℂ) d
    rcases le_total |x| 1 with hx | hx
    · have hle : ‖(x : ℂ) + d‖ ≤ B := htri.trans (add_le_add_left hx _)
      apply (pow_le_pow_left₀ (norm_nonneg _) hle n).trans
      exact le_mul_of_one_le_right (pow_nonneg hB _) (le_add_of_nonneg_right (by positivity))
    · have hle : ‖(x : ℂ) + d‖ ≤ B * |x| := by
        refine htri.trans ?_
        dsimp [B]
        nlinarith [mul_nonneg (norm_nonneg d) (sub_nonneg.mpr hx)]
      calc
        ‖(x : ℂ) + d‖ ^ n ≤ (B * |x|) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
        _ ≤ B ^ n * (1 + |x| ^ n) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pow_nonneg hB _)
  calc
    ‖gaussianPower d n x‖
        ≤ (Real.exp (d.re ^ 2 + d.im ^ 2) * Real.exp (-(1 / 2) * x ^ 2)) *
            (B ^ n * (1 + |x| ^ n)) := by
      rw [gaussianPower, norm_mul, norm_pow]
      exact mul_le_mul hexp hpow (by positivity) (by positivity)
    _ = C * (Real.exp (-(1 / 2) * x ^ 2) + |x| ^ n * Real.exp (-(1 / 2) * x ^ 2)) := by
      dsimp [C]; ring

/-- The one-dimensional moments used in the product measure. -/
private def gaussianMoment (d : ℂ) (n : ℕ) : ℂ := ∫ x, gaussianPower d n x

/-- A complex shift leaves the zeroth moment unchanged. -/
private theorem gaussianMoment_zero (d : ℂ) :
    gaussianMoment d 0 = (Real.sqrt Real.pi : ℂ) := by
  have hquad (z : ℂ) :
      gaussianMoment z 0 = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have hq := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num)
      (-2 * z) (-z ^ 2)
    have he (x : ℝ) : -(1 : ℂ) * (x : ℂ) ^ 2 + (-2 * z) * x + -z ^ 2 =
        -((x : ℂ) + z) ^ 2 := by ring
    simp_rw [he] at hq
    have hconst : -z ^ 2 - (-2 * z) ^ 2 / (4 * (-1 : ℂ)) = 0 := by ring
    rw [hconst] at hq
    simpa [gaussianMoment, gaussianPower] using hq
  rw [hquad d, ← hquad 0]
  simp only [gaussianMoment, gaussianPower, add_zero, pow_zero, mul_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, integral_complex_ofReal]
  rw [show (fun x : ℝ => Real.exp (-x ^ 2)) = (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) by
    simp]
  rw [integral_gaussian]
  simp

/-- Integration by parts trades multiplication by the shifted coordinate for a derivative. -/
private theorem gaussianMoment_succ (d : ℂ) (n : ℕ) :
    gaussianMoment d (n + 1) = (n : ℂ) / 2 * gaussianMoment d (n - 1) := by
  let f' := fun x => (n : ℂ) * gaussianPower d (n - 1) x - 2 * gaussianPower d (n + 1) x
  have hd (x : ℝ) : HasDerivAt (gaussianPower d n) (f' x) x := by
    have hz : HasDerivAt (fun t : ℝ => (t : ℂ) + d) 1 x := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).add_const d
    have h := ((hz.pow 2).neg.cexp).mul (hz.pow n)
    convert h using 1
    · rfl
    · change _ = Complex.exp (-((x : ℂ) + d) ^ 2) *
        -((2 : ℂ) * ((x : ℂ) + d) ^ (2 - 1) * 1) * ((x : ℂ) + d) ^ n +
        Complex.exp (-((x : ℂ) + d) ^ 2) * ((n : ℂ) * ((x : ℂ) + d) ^ (n - 1) * 1)
      simp only [f', gaussianPower, show 2 - 1 = 1 by decide, mul_one, pow_succ]
      ring
  have hp := (gaussianPower_integrable d (n - 1)).const_mul (n : ℂ)
  have hq := (gaussianPower_integrable d (n + 1)).const_mul (2 : ℂ)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hp.sub hq)
    (gaussianPower_integrable d n)
  change (∫ x, (n : ℂ) * gaussianPower d (n - 1) x - 2 * gaussianPower d (n + 1) x) = 0 at h
  rw [integral_sub hp hq, integral_const_mul, integral_const_mul, sub_eq_zero] at h
  simp only [gaussianMoment]
  linear_combination -h / 2

open MvPolynomial

variable {κ : Type} [Fintype κ]

/-- The unit Gaussian in product coordinates, evaluated on a polynomial. -/
private def gaussianEval (d : κ → ℂ) (p : MvPolynomial κ ℂ) (x : κ → ℝ) : ℂ :=
  Complex.exp (-∑ i, ((x i : ℂ) + d i) ^ 2) * eval (fun i => (x i : ℂ) + d i) p

/-- A monomial under the product Gaussian is the product of the one-coordinate powers. -/
private theorem gaussianEval_monomial (d : κ → ℂ) (ν : κ →₀ ℕ) (z : ℂ)
    (x : κ → ℝ) :
    gaussianEval d (monomial ν z) x = z * ∏ i, gaussianPower (d i) (ν i) (x i) := by
  rw [gaussianEval, eval_monomial, ν.prod_fintype _ (fun _ => pow_zero _),
    ← Finset.sum_neg_distrib, Complex.exp_sum]
  simp only [gaussianPower, Finset.prod_mul_distrib]
  ring

/-- Every polynomial is integrable against the shifted product Gaussian. -/
private theorem gaussianEval_integrable (d : κ → ℂ) (p : MvPolynomial κ ℂ) :
    Integrable (gaussianEval d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial ν z =>
    change Integrable (fun x => gaussianEval d (monomial ν z) x)
    simp_rw [gaussianEval_monomial]
    exact (Integrable.fintype_prod (fun i => gaussianPower_integrable (d i) (ν i))).const_mul z
  | add p q hp hq =>
    convert hp.add hq using 1
    ext x
    simp only [Pi.add_apply, gaussianEval, map_add, mul_add]

/-- Integration against the shifted Gaussian is a complex linear functional on polynomials. -/
private def gaussianIntegral (d : κ → ℂ) : MvPolynomial κ ℂ →ₗ[ℂ] ℂ where
  toFun p := ∫ x, gaussianEval d p x
  map_add' p q := by
    simpa only [gaussianEval, map_add, mul_add] using
      integral_add (gaussianEval_integrable d p) (gaussianEval_integrable d q)
  map_smul' z p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [gaussianEval, smul_eq_C_mul, mul_left_comm]

/-- The value of the Gaussian functional on a monomial separates by coordinate. -/
private theorem gaussianIntegral_monomial (d : κ → ℂ) (ν : κ →₀ ℕ) (z : ℂ) :
    gaussianIntegral d (monomial ν z) = z * ∏ i, gaussianMoment (d i) (ν i) := by
  simp only [gaussianIntegral, LinearMap.coe_mk, AddHom.coe_mk, gaussianEval_monomial,
    integral_const_mul, integral_fintype_prod_volume_eq_prod, gaussianMoment]

/-- The mass of the product Gaussian is the product of the one-coordinate masses. -/
private theorem gaussianIntegral_one (d : κ → ℂ) :
    gaussianIntegral d 1 = (Real.sqrt Real.pi : ℂ) ^ Fintype.card κ := by
  rw [← C_1, C_apply, gaussianIntegral_monomial]
  simp [gaussianMoment_zero]

/-- Gaussian integration by parts in one coordinate of a multivariate polynomial. -/
private theorem gaussianIntegral_X_mul (d : κ → ℂ) (i : κ) (p : MvPolynomial κ ℂ) :
    gaussianIntegral d (X i * p) = gaussianIntegral d (pderiv i p) / 2 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq, add_div]
  | monomial ν z =>
    rw [X, monomial_mul_monomial, one_mul, pderiv_monomial,
      gaussianIntegral_monomial, gaussianIntegral_monomial]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => gaussianMoment (d j) ((ν - Finsupp.single i (1 : ℕ)) j)) (Finset.mem_univ i)]
    have hprod :
        ∏ j ∈ Finset.univ.erase i, gaussianMoment (d j) ((Finsupp.single i (1 : ℕ) + ν) j) =
          ∏ j ∈ Finset.univ.erase i, gaussianMoment (d j) ((ν - Finsupp.single i (1 : ℕ)) j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [Nat.add_comm 1 (ν i), gaussianMoment_succ]
    ring

end GaussianPolynomials

section AffineMoments

open MvPolynomial

variable {α κ : Type} [Fintype α] [LinearOrder α] [Fintype κ]

/-- A polynomial encoding a constant plus a linear form in the Gaussian coordinates. -/
private def affinePoly (a : α → ℂ) (L : α → κ → ℂ) (i : α) : MvPolynomial κ ℂ :=
  C (a i) + ∑ k, C (L i k) * X k

omit [Fintype α] [LinearOrder α] in

/-- A partial derivative of an affine polynomial is its corresponding coefficient. -/
private theorem pderiv_affinePoly (a : α → ℂ) (L : α → κ → ℂ) (i : α) (k : κ) :
    pderiv k (affinePoly a L i) = C (L i k) := by
  simp [affinePoly, pderiv_X, Pi.single_apply, mul_ite, eq_comm]

omit [Fintype α] [Fintype κ] in

/-- Differentiate a finite product by deleting each factor once. -/
private theorem pderiv_product (f : α → MvPolynomial κ ℂ) (k : κ) (s : Finset α) :
    pderiv k (∏ i ∈ s, f i) = ∑ j ∈ s, pderiv k (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, pderiv_mul, ih, Finset.sum_insert hi, Finset.erase_insert hi,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hji.symm,
      Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
    ring

/-- Pull a constant polynomial through the Gaussian functional. -/
private theorem gaussianIntegral_C_mul (d : κ → ℂ) (z : ℂ) (p : MvPolynomial κ ℂ) :
    gaussianIntegral d (C z * p) = z * gaussianIntegral d p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The contraction of two linear forms for the density proportional to `exp (-∑ k, x k ^ 2)`. -/
private def gaussianContraction (L : α → κ → ℂ) (i j : α) : ℂ :=
  (∑ k, L i k * L j k) / 2

omit [Fintype α] in

/-- Integration by parts yields the fixed-point term and one term per possible partner. -/
private theorem gaussianIntegral_affine_mul (d : κ → ℂ) (a : α → ℂ) (L : α → κ → ℂ)
    (i : α) (s : Finset α) :
    gaussianIntegral d (affinePoly a L i * ∏ j ∈ s, affinePoly a L j) =
      a i * gaussianIntegral d (∏ j ∈ s, affinePoly a L j) +
      ∑ j ∈ s, gaussianContraction L i j *
        gaussianIntegral d (∏ k ∈ s.erase j, affinePoly a L k) := by
  rw [affinePoly, add_mul, map_add, Finset.sum_mul, map_sum, gaussianIntegral_C_mul]
  congr 1
  simp_rw [mul_assoc, gaussianIntegral_C_mul, gaussianIntegral_X_mul,
    pderiv_product, pderiv_affinePoly, map_sum, gaussianIntegral_C_mul,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [gaussianContraction, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Iterating the Gaussian recurrence gives the sum over all supported involutions. -/
private theorem gaussianIntegral_affines (d : κ → ℂ) (a : α → ℂ) (L : α → κ → ℂ)
    (s : Finset α) :
    gaussianIntegral d (∏ j ∈ s, affinePoly a L j) =
      (Real.sqrt Real.pi : ℂ) ^ Fintype.card κ * pairingSum a (gaussianContraction L) s := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp [pairingSum_empty, gaussianIntegral_one]
  have hK (i j : α) : gaussianContraction L i j = gaussianContraction L j i := by
    simp [gaussianContraction, mul_comm]
  rw [← Finset.mul_prod_erase _ _ hi, gaussianIntegral_affine_mul, pairingSum_erase a _ hK hi,
    ih _ (Finset.erase_ssubset hi), mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ih _ ((Finset.erase_ssubset hj).trans (Finset.erase_ssubset hi))]
    ring

end AffineMoments

section QuadraticForm

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

omit [DecidableEq ι] in
/-- Flattening the two sets of real coordinates preserves Lebesgue measure. -/
private theorem uncurry_preserves_volume :
    MeasurePreserving (MeasurableEquiv.curry ι (Fin D) ℝ).symm volume volume := by
  refine ⟨MeasurableEquiv.measurable _, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  have hp : (MeasurableEquiv.curry ι (Fin D) ℝ).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun μ => s (i, μ))) := by
    rw [MeasurableEquiv.coe_curry_symm, ← univ_prod_univ, uncurry_preimage_prod_pi]
  rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs),
    hp, volume_pi_pi]
  simp_rw [volume_pi_pi, Fintype.prod_prod_type]

/-- The Jacobian factor for pulling an integrable function back by a real matrix. -/
private theorem integral_pullback_mulVec {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix κ κ ℝ) (hT : T.det ≠ 0) (g : (κ → ℝ) → ℂ) (hg : Integrable g) :
    Integrable (fun x => g (T *ᵥ x)) ∧
      (∫ x, g (T *ᵥ x)) = ((|T.det⁻¹| : ℝ) : ℂ) * ∫ x, g x := by
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hT
  have ht := T.toLin'.continuous_on_pi.measurable
  have hg' : Integrable g (Measure.map T.toLin' volume) := by
    rw [hm]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hg'.comp_measurable ht, ?_⟩
  change (∫ x, g (T.toLin' x)) = _
  rw [← integral_map ht.aemeasurable hg'.aestronglyMeasurable, hm, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]

omit [DecidableEq ι] in
/-- A block-diagonal matrix acts on each component separately. -/
private theorem repeated_mulVec {R : Type} [Semiring R] (A : Matrix ι ι R)
    (v : (ι × Fin D) → R) (i : ι) (μ : Fin D) :
    (blockDiagonal (fun _ : Fin D => A) *ᵥ v) (i, μ) =
      (A *ᵥ (fun j => v (j, μ))) i := by
  change (∑ p : ι × Fin D, blockDiagonal (fun _ : Fin D => A) (i, μ) p * v p) =
    ∑ j, A i j * v (j, μ)
  rw [Fintype.sum_prod_type]
  simp [blockDiagonal_apply, ite_mul]

omit [DecidableEq ι] in
/-- The quadratic exponent in flattened coordinates is a block-diagonal matrix form. -/
private theorem expo_blockDiagonal (M : Matrix ι ι ℝ) (c : ι → Fin D → ℂ)
    (x : ι → Fin D → ℝ) :
    let z : ι × Fin D → ℂ := fun k => (x k.1 k.2 : ℂ) + c k.1 k.2
    gaussianExponent M c x =
      z ⬝ᵥ (((blockDiagonal fun _ : Fin D => M).map Complex.ofRealHom) *ᵥ z) := by
  dsimp only
  rw [blockDiagonal_map _ (⇑Complex.ofRealHom) (map_zero _)]
  unfold gaussianExponent dotProduct
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro i _
  rw [repeated_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (M i j : ℂ) * _ = _ * ((M i j : ℂ) * _)
  ring

/-- The vector of coefficients of a form in a single component. -/
private def componentForm (b : ι → ℝ) (μ : Fin D) (k : ι × Fin D) : ℝ :=
  if k.2 = μ then b k.1 else 0

omit [DecidableEq ι] in
/-- A flattened component form ignores all other components. -/
private theorem componentForm_dot (b : ι → ℝ) (μ : Fin D) (z : ι × Fin D → ℂ) :
    (fun k => (componentForm b μ k : ℂ)) ⬝ᵥ z = ∑ i, (b i : ℂ) * z (i, μ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp [componentForm, apply_ite, ite_mul]

omit [DecidableEq ι] in
/-- The repeated inverse contracts two component forms only when their components agree. -/
private theorem componentForm_contract (A : Matrix ι ι ℝ)
    (b b' : ι → ℝ) (μ ν : Fin D) :
    componentForm b μ ⬝ᵥ
        (blockDiagonal (fun _ : Fin D => A) *ᵥ componentForm b' ν) =
      if μ = ν then b ⬝ᵥ (A *ᵥ b') else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [repeated_mulVec, componentForm, ite_mul, zero_mul]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hzero : (fun _ : ι => (0 : ℝ)) = 0 := rfl
  by_cases h : μ = ν <;> simp [h, hzero, dotProduct]

/-- The sum of squares after a matrix action equals its transpose quadratic form. -/
private theorem sum_sq_mulVec {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (z : κ → ℂ) :
    (∑ k, (A *ᵥ z) k ^ 2) = z ⬝ᵥ ((Aᵀ * A) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, pow_two]

/-- Matrix inversion cancels the change of coordinates inside each linear form. -/
private theorem transformed_dot {κ : Type} [Fintype κ] [DecidableEq κ]
    {T U : Matrix κ κ ℝ} (hUT : U * T = 1) (w : κ → ℝ) (z : κ → ℂ) :
    (fun k => ((w ᵥ* U) k : ℂ)) ⬝ᵥ (T.map Complex.ofRealHom *ᵥ z) =
      (fun k => (w k : ℂ)) ⬝ᵥ z := by
  have hleft : (fun k => ((w ᵥ* U) k : ℂ)) =
      (fun k => (w k : ℂ)) ᵥ* U.map Complex.ofRealHom :=
    funext (RingHom.map_vecMul Complex.ofRealHom U w)
  rw [hleft, dotProduct_mulVec, vecMul_vecMul, ← Matrix.map_mul (f := Complex.ofRealHom), hUT,
    Matrix.map_one (⇑Complex.ofRealHom) (map_zero _) (map_one _), vecMul_one]

/-- The dot product of transformed coefficients is the inverse quadratic form on the original ones.
-/
private theorem transformed_contract {κ : Type} [Fintype κ] (U : Matrix κ κ ℝ)
    (w w' : κ → ℝ) :
    (w ᵥ* U) ⬝ᵥ (w' ᵥ* U) = w ⬝ᵥ ((U * Uᵀ) *ᵥ w') := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- Two-sided cancellation identifies the inverse of the quadratic form. -/
private theorem inverse_transpose_mul {κ : Type} [Fintype κ] [DecidableEq κ]
    {T U : Matrix κ κ ℝ} (hUT : U * T = 1) (hTU : T * U = 1) :
    (Tᵀ * T)⁻¹ = U * Uᵀ := by
  apply Matrix.inv_eq_left_inv
  calc
    (U * Uᵀ) * (Tᵀ * T) = (U * (Uᵀ * Tᵀ)) * T := by simp only [mul_assoc]
    _ = 1 := by rw [← Matrix.transpose_mul, hTU, Matrix.transpose_one, mul_one, hUT]

/-- The inverse of identical invertible blocks is the repeated inverse. -/
private theorem inverse_repeated (M : Matrix ι ι ℝ) (hM : IsUnit M.det) :
    (blockDiagonal fun _ : Fin D => M)⁻¹ = blockDiagonal fun _ : Fin D => M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← blockDiagonal_mul]
  simp_rw [Matrix.nonsing_inv_mul _ hM]
  exact blockDiagonal_one

/-- The absolute determinant of the coordinate change is the square root of the block determinant.
-/
private theorem determinant_factor {M : Matrix ι ι ℝ} (hM : 0 ≤ M.det)
    (T : Matrix (ι × Fin D) (ι × Fin D) ℝ)
    (hT : Tᵀ * T = blockDiagonal fun _ : Fin D => M) :
    |T.det| = M.det ^ ((D : ℝ) / 2) := by
  have hs : T.det ^ 2 = M.det ^ D := by
    calc
      T.det ^ 2 = (Tᵀ * T).det := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
      _ = M.det ^ D := by
        rw [hT, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM]
  congr 1
  ring

/-- The mass of the unit Gaussian in the flattened coordinates. -/
private theorem gaussian_mass (ι : Type) [Fintype ι] (D : ℕ) :
    (Real.sqrt Real.pi : ℂ) ^ Fintype.card (ι × Fin D) =
      ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ^ Fintype.card ι := by
  have hmass : Real.sqrt Real.pi ^ D = Real.pi ^ ((D : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, pow_mul, ← Complex.ofReal_pow, hmass]

open scoped MatrixOrder in
/-- A positive definite matrix has a real symmetric square root. -/
private theorem symmetric_square_root (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    ∃ S : Matrix ι ι ℝ, Sᵀ * S = M := by
  refine ⟨CFC.sqrt M, ?_⟩
  have hs : (CFC.sqrt M).IsSymm := (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm
  rw [hs.eq, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]

/-- The block coordinate change turns the integrand into a shifted unit Gaussian times a polynomial.
-/
private theorem transformed_integrand (M : Matrix ι ι ℝ)
    {T U : Matrix (ι × Fin D) (ι × Fin D) ℝ}
    (hTB : Tᵀ * T = blockDiagonal (fun _ : Fin D => M)) (hUT : U * T = 1)
    (c : ι → Fin D → ℂ) {N : ℕ} (b : Fin N → ι → ℝ) (m : Fin N → Fin D)
    (a : Fin N → ℂ) (x : ι → Fin D → ℝ) :
    let d := T.map Complex.ofRealHom *ᵥ Function.uncurry c
    let L (e : Fin N) (k : ι × Fin D) : ℂ := ((componentForm (b e) (m e) ᵥ* U) k : ℝ)
    Complex.exp (-gaussianExponent M c x) * ∏ e, (a e + ∑ i, (b e i : ℂ) * (x i (m e) +
        c i (m e))) =
      gaussianEval d (∏ e, affinePoly a L e) (T *ᵥ Function.uncurry x) := by
  intro d L
  let y := Function.uncurry x
  let z (k : ι × Fin D) : ℂ := (x k.1 k.2 : ℂ) + c k.1 k.2
  have hz : (fun k => ((T *ᵥ y) k : ℂ) + d k) = T.map Complex.ofRealHom *ᵥ z := by
    rw [show z = (Complex.ofRealHom ∘ y) + Function.uncurry c from rfl, Matrix.mulVec_add]
    funext k
    exact congrArg (fun t : ℂ => t + d k) (RingHom.map_mulVec Complex.ofRealHom T y k)
  have hsq := congrArg (fun v : ι × Fin D → ℂ => ∑ k, v k ^ 2) hz
  change _ = Complex.exp (-∑ k, (((T *ᵥ y) k : ℂ) + d k) ^ 2) *
    MvPolynomial.eval (fun k => ((T *ᵥ y) k : ℂ) + d k) (∏ e, affinePoly a L e)
  rw [hsq, hz, sum_sq_mulVec, ← Matrix.transpose_map, ← Matrix.map_mul (f := Complex.ofRealHom),
    hTB, expo_blockDiagonal]
  congr 1
  simp only [map_prod, affinePoly, map_add, MvPolynomial.eval_C, map_sum, map_mul,
    MvPolynomial.eval_X]
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  change _ = (fun k => ((componentForm (b e) (m e) ᵥ* U) k : ℂ)) ⬝ᵥ
    (T.map Complex.ofRealHom *ᵥ z)
  rw [transformed_dot hUT, componentForm_dot]

end QuadraticForm

open Matrix in
/-- **Wick's rule** in `D` dimensions, with a complex shift, for a product of linear forms. -/
theorem integral_shifted_gaussian_linear {D : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) (c : ι → Fin D → ℂ)
    {N : ℕ} (b : Fin N → ι → ℝ) (m : Fin N → Fin D) (a : Fin N → ℂ) :
    let f := fun x : ι → Fin D → ℝ =>
      Complex.exp (-gaussianExponent M c x) * ∏ e, (a e + ∑ i, (b e i : ℂ) * (x i (m e) +
          c i (m e)))
    Integrable f ∧
      ∫ x, f x = ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ^ Fintype.card ι *
        ((M.det ^ (-(D : ℝ) / 2) : ℝ) : ℂ) *
        ∑ σ ∈ pairings N, ∏ e, if σ e = e then a e else if e < σ e then
          (if m e = m (σ e) then ((dotProduct (b e) (M⁻¹.mulVec (b (σ e))) / 2 : ℝ) :
              ℂ) else 0) else 1 := by
  classical
  let κ := ι × Fin D
  let B : Matrix κ κ ℝ := blockDiagonal (fun _ : Fin D => M)
  obtain ⟨S, hS⟩ := symmetric_square_root M hM
  let T : Matrix κ κ ℝ := blockDiagonal (fun _ : Fin D => S)
  have hTB : Tᵀ * T = B := by
    change (blockDiagonal fun _ : Fin D => S)ᵀ * (blockDiagonal fun _ : Fin D => S) =
      blockDiagonal fun _ : Fin D => M
    rw [blockDiagonal_transpose, ← blockDiagonal_mul]
    simp only [hS]
  have hTabs := determinant_factor hM.det_pos.le T hTB
  have hT : T.det ≠ 0 := by
    have hpos : 0 < |T.det| := hTabs ▸ Real.rpow_pos_of_pos hM.det_pos _
    exact abs_pos.mp hpos
  let U := T⁻¹
  have hUT : U * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  have hTU : T * U = 1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  have hUB : U * Uᵀ = blockDiagonal (fun _ : Fin D => M⁻¹) := by
    rw [← inverse_transpose_mul hUT hTU, hTB]
    exact inverse_repeated M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  let w (e : Fin N) : κ → ℝ := componentForm (b e) (m e)
  let L (e : Fin N) (k : κ) : ℂ := ((w e ᵥ* U) k : ℝ)
  let d : κ → ℂ := T.map Complex.ofRealHom *ᵥ Function.uncurry c
  let P : MvPolynomial κ ℂ := ∏ e, affinePoly a L e
  have hg := integral_pullback_mulVec T hT (gaussianEval d P) (gaussianEval_integrable d P)
  let E := (MeasurableEquiv.curry ι (Fin D) ℝ).symm
  have he : MeasurePreserving E volume volume := uncurry_preserves_volume
  have hfun :
      (fun x : ι → Fin D → ℝ => Complex.exp (-gaussianExponent M c x) *
        ∏ e, (a e + ∑ i, (b e i : ℂ) * (x i (m e) + c i (m e)))) =
      (fun y : κ → ℝ => gaussianEval d P (T *ᵥ y)) ∘ E := by
    funext x
    exact transformed_integrand M hTB hUT c b m a x
  have hcontract (e j : Fin N) :
      gaussianContraction L e j =
        if m e = m j then ((dotProduct (b e) (M⁻¹ *ᵥ b j) / 2 : ℝ) : ℂ) else 0 := by
    have h := congrArg (fun x : ℝ => ((x / 2 : ℝ) : ℂ))
      (show ((w e ᵥ* U) ⬝ᵥ (w j ᵥ* U)) =
          if m e = m j then dotProduct (b e) (M⁻¹ *ᵥ b j) else 0 by
        rw [transformed_contract, hUB]
        exact componentForm_contract M⁻¹ (b e) (b j) (m e) (m j))
    by_cases hm : m e = m j <;>
      simpa [gaussianContraction, L, dotProduct, hm, Complex.ofReal_div, Complex.ofReal_sum] using h
  have hpair : supportedPairings (Finset.univ : Finset (Fin N)) = pairings N := by
    ext σ
    simp [mem_supportedPairings, pairings, Function.Involutive]
  have hjac : |T.det⁻¹| = M.det ^ (-(D : ℝ) / 2) := by
    rw [abs_inv, hTabs, neg_div, Real.rpow_neg hM.det_pos.le]
  simp only [hfun]
  refine ⟨he.integrable_comp_of_integrable hg.1, ?_⟩
  change (∫ x, gaussianEval d P (T *ᵥ E x)) = _
  rw [he.integral_comp' (fun y => gaussianEval d P (T *ᵥ y)), hg.2, hjac]
  change _ * gaussianIntegral d (∏ e, affinePoly a L e) = _
  rw [gaussianIntegral_affines, gaussian_mass, pairingSum, hpair, ← mul_assoc, mul_comm
    ((M.det ^ (-(D : ℝ) / 2) : ℝ) : ℂ)]
  simp only [pairingFactor, hcontract]

section MultilinearMoments

variable {N D : ℕ} {𝔄 : Type*}

/-- A fixed point selects the constant term and a pair selects one common component. -/
private def validChoice (σ : Equiv.Perm (Fin N)) (q : Fin N → Option (Fin D)) : Prop :=
  (∀ e, σ e = e → q e = none) ∧
  ∀ e, e < σ e → q e = q (σ e) ∧ q e ≠ none

/-- The condition at the smaller endpoint determines the choice at both endpoints. -/
private theorem validChoice_pair {σ : Equiv.Perm (Fin N)} (hσ : Function.Involutive σ)
    {q : Fin N → Option (Fin D)} (hq : validChoice σ q) {e : Fin N} (he : σ e ≠ e) :
    q e = q (σ e) ∧ q e ≠ none := by
  rcases lt_or_gt_of_ne he.symm with h | h
  · exact hq.2 e h
  · have hp := hq.2 (σ e) (by simpa only [hσ e] using h)
    rw [hσ e] at hp
    exact ⟨hp.1.symm, fun hn => hp.2 (hp.1.trans hn)⟩

/-- The scalar constant is one when a summand selects the constant term. -/
private def choiceConstant (q : Fin N → Option (Fin D)) (e : Fin N) : ℂ :=
  if q e = none then 1 else 0

/-- The scalar linear coefficient vanishes when the constant term is selected. -/
private def choiceCoefficient {ι : Type} (b : Fin N → ι → ℝ)
    (q : Fin N → Option (Fin D)) (e : Fin N) (i : ι) : ℝ :=
  if q e = none then 0 else b e i

/-- The value selected from the constant term and the component terms. -/
private def choiceMatrix (C : Fin N → 𝔄) (G : Fin D → 𝔄)
    (q : Fin N → Option (Fin D)) (e : Fin N) : 𝔄 :=
  (q e).elim (C e) G

/-- Expand each slot of the multilinear map by choosing the constant or one component. -/
private theorem multilinear_choice_expansion [AddCommMonoid 𝔄] [Module ℂ 𝔄]
    (C : Fin N → 𝔄) (G : Fin D → 𝔄) (Φ : MultilinearMap ℂ (fun _ : Fin N => 𝔄) ℂ)
    (ℓ : Fin N → Fin D → ℂ) :
    Φ (fun e => C e + ∑ μ, ℓ e μ • G μ) =
      ∑ q : Fin N → Option (Fin D), (∏ e, (q e).elim 1 (ℓ e)) * Φ (choiceMatrix C G q) := by
  let g (e : Fin N) (o : Option (Fin D)) : 𝔄 := o.elim 1 (ℓ e) • o.elim (C e) G
  have hg (e : Fin N) : C e + (∑ μ, ℓ e μ • G μ) = ∑ o, g e o := by
    rw [Fintype.sum_option]
    simp [g]
  simp_rw [hg, Φ.map_sum]
  apply Finset.sum_congr rfl
  intro q _
  change Φ (fun e => (q e).elim 1 (ℓ e) • choiceMatrix C G q e) = _
  rw [Φ.map_smul_univ, smul_eq_mul]

variable [NeZero D]

/-- The component index used in the scalar form, with zero as the default for a constant. -/
private def choiceComponent (q : Fin N → Option (Fin D)) (e : Fin N) : Fin D :=
  (q e).getD 0

/-- The real contraction matrix for the original linear forms. -/
private def formCovariance {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : Fin N → ι → ℝ) (e j : Fin N) : ℝ :=
  dotProduct (b e) (M⁻¹.mulVec (b j)) / 2

/-- Selected linear forms contract only when both choices give the same component. -/
private theorem choice_contraction {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : Fin N → ι → ℝ) (q : Fin N → Option (Fin D)) (e j : Fin N) :
    (if choiceComponent q e = choiceComponent q j then
      (formCovariance M (choiceCoefficient b q) e j : ℂ) else 0) =
    if q e = q j ∧ q e ≠ none then (formCovariance M b e j : ℂ) else 0 := by
  have hcoef (k : Fin N) :
      choiceCoefficient b q k = if q k = none then (0 : ι → ℝ) else b k := by
    by_cases h : q k = none <;> funext i <;> simp [choiceCoefficient, h]
  cases he : q e <;> cases hj : q j
  all_goals simp [hcoef, choiceComponent, formCovariance, he, hj]

/-- The scalar Wick product is the real pair weight times the compatibility indicator. -/
private theorem choice_pairing_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : Fin N → ι → ℝ) (q : Fin N → Option (Fin D)) (σ : Equiv.Perm (Fin N)) :
    (∏ e, pairingFactor (choiceConstant q)
      (fun i j => if choiceComponent q i = choiceComponent q j then
        (formCovariance M (choiceCoefficient b q) i j : ℂ) else 0) σ e) =
    if validChoice σ q then
      ((∏ e, if e < σ e then formCovariance M b e (σ e) else 1 : ℝ) : ℂ) else 0 := by
  simp_rw [pairingFactor, choice_contraction]
  by_cases hq : validChoice σ q
  · rw [ite_eq_left hq, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : σ e = e
    · simp [he, hq.1 e he, choiceConstant]
    · by_cases hl : e < σ e
      · simp only [ite_eq_right he, ite_eq_left hl, ite_eq_left (hq.2 e hl)]
      · simp [he, hl]
  · rw [ite_eq_right hq]
    by_contra hp
    apply hq
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · by_contra hn
      exact hp (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, hn, choiceConstant]))
    · by_contra hn
      exact hp (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, he.ne', hn]))

/-- Compatible choices correspond to component labels constant on pairs and zero at fixed points. -/
private theorem sum_valid_choices [AddCommMonoid 𝔄] [Module ℂ 𝔄] (C : Fin N → 𝔄) (G : Fin D → 𝔄)
    (Φ : MultilinearMap ℂ (fun _ : Fin N => 𝔄) ℂ)
    (σ : Equiv.Perm (Fin N)) (hσ : Function.Involutive σ) :
    (∑ q : Fin N → Option (Fin D) with validChoice σ q, Φ (choiceMatrix C G q)) =
      ∑ m : Fin N → Fin D with ∀ e, m (σ e) = m e ∧ (σ e = e → m e = 0),
        Φ (fun e => if σ e = e then C e else G (m e)) := by
  let select (m : Fin N → Fin D) (e : Fin N) : Option (Fin D) :=
    if σ e = e then none else some (m e)
  symm
  refine Finset.sum_bij (fun m _ => select m) ?_ ?_ ?_ ?_
  · intro m hm
    have hm := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun e he => ite_eq_left he, fun e he => ?_⟩⟩
    have hne := he.ne'
    have hne' : σ (σ e) ≠ σ e := by rw [hσ e]; exact he.ne
    simp [select, hne, hne', (hm e).1]
  · intro m hm m' hm' h
    have hm := (Finset.mem_filter.mp hm).2
    have hm' := (Finset.mem_filter.mp hm').2
    funext e
    by_cases he : σ e = e
    · rw [(hm e).2 he, (hm' e).2 he]
    · simpa only [select, ite_eq_right he, Option.some.injEq] using congrFun h e
  · intro q hq
    have hq := (Finset.mem_filter.mp hq).2
    let m (e : Fin N) : Fin D := if σ e = e then 0 else choiceComponent q e
    have hm (e : Fin N) : m (σ e) = m e ∧ (σ e = e → m e = 0) := by
      by_cases he : σ e = e
      · simp [he, m]
      · have he' : σ (σ e) ≠ σ e := by rw [hσ e]; exact Ne.symm he
        simp [m, he, he', choiceComponent, (validChoice_pair hσ hq he).1]
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
    funext e
    by_cases he : σ e = e
    · simp [select, he, hq.1 e he]
    · simpa only [select, m, ite_eq_right he, choiceComponent] using
        Option.getD_of_ne_none (validChoice_pair hσ hq he).2 0
  · intro m _
    congr 1
    funext e
    by_cases he : σ e = e <;> simp [choiceMatrix, select, he]

/-- **Wick's rule in `D` dimensions** for a function that is linear in each of `N` elements of a
vector space. An index `e` without a partner has the constant `C e`; a pair has a common
direction. -/
theorem integral_shifted_gaussian_multilinear [AddCommMonoid 𝔄] [Module ℂ 𝔄] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.PosDef) (c : ι → Fin D → ℂ) (b : Fin N → ι → ℝ)
    (C : Fin N → 𝔄) (G : Fin D → 𝔄) (Φ : MultilinearMap ℂ (fun _ : Fin N => 𝔄) ℂ) :
    let f := fun x : ι → Fin D → ℝ => Complex.exp (-gaussianExponent M c x) *
      Φ fun e => C e + ∑ μ, (∑ i, (b e i : ℂ) * (x i μ + c i μ)) • G μ
    Integrable f ∧
    ∫ x, f x = ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ^ Fintype.card ι *
      ((M.det ^ (-(D : ℝ) / 2) : ℝ) : ℂ) *
      ∑ σ ∈ pairings N,
        ((∏ e, if e < σ e then dotProduct (b e) (M⁻¹.mulVec (b (σ e))) / 2 else 1 : ℝ) : ℂ) *
        ∑ m : Fin N → Fin D with ∀ e, m (σ e) = m e ∧ (σ e = e → m e = 0),
          Φ fun e => if σ e = e then C e else G (m e) := by
  classical
  let mass : ℂ :=
    ((Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) ^ Fintype.card ι * ((M.det ^ (-(D : ℝ) / 2) : ℝ) : ℂ)
  let ℓ (x : ι → Fin D → ℝ) (e : Fin N) (μ : Fin D) : ℂ :=
    ∑ i, (b e i : ℂ) * (x i μ + c i μ)
  let F (q : Fin N → Option (Fin D)) (x : ι → Fin D → ℝ) : ℂ :=
    Complex.exp (-gaussianExponent M c x) * ∏ e, (choiceConstant q e + ∑ i,
      (choiceCoefficient b q e i : ℂ) * (x i (choiceComponent q e) + c i (choiceComponent q e)))
  let K (q : Fin N → Option (Fin D)) (e j : Fin N) : ℂ :=
    if choiceComponent q e = choiceComponent q j then
      (formCovariance M (choiceCoefficient b q) e j : ℂ) else 0
  have hW (q : Fin N → Option (Fin D)) :
      Integrable (F q) ∧ (∫ x, F q x) =
        mass * ∑ σ ∈ pairings N, ∏ e, pairingFactor (choiceConstant q) (K q) σ e :=
    integral_shifted_gaussian_linear M hM c (choiceCoefficient b q) (choiceComponent q)
        (choiceConstant q)
  have hf :
      (fun x => Complex.exp (-gaussianExponent M c x) *
        Φ (fun e => C e + ∑ μ, ℓ x e μ • G μ)) =
      fun x => ∑ q : Fin N → Option (Fin D), F q x * Φ (choiceMatrix C G q) := by
    funext x
    rw [multilinear_choice_expansion C G Φ (ℓ x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_assoc]
    unfold F
    congr 2
    apply Finset.prod_congr rfl
    intro e _
    cases h : q e <;>
      simp [choiceConstant, choiceCoefficient, choiceComponent, ℓ, h]
  have hi (q : Fin N → Option (Fin D)) :
      Integrable (fun x => F q x * Φ (choiceMatrix C G q)) :=
    (hW q).1.mul_const _
  have hq (q : Fin N → Option (Fin D)) :
      (∫ x, F q x * Φ (choiceMatrix C G q)) =
        mass * ∑ σ ∈ pairings N, (∏ e, pairingFactor (choiceConstant q) (K q) σ e) *
          Φ (choiceMatrix C G q) := by
    rw [integral_mul_const, (hW q).2, mul_assoc, Finset.sum_mul]
  dsimp only [ℓ] at hf
  simp only [hf]
  refine ⟨integrable_finsetSum _ (fun q _ => hi q), ?_⟩
  rw [integral_finsetSum _ (fun q _ => hi q)]
  simp_rw [hq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  have hinv : Function.Involutive σ := (Finset.mem_filter.mp hσ).2
  simp_rw [K, choice_pairing_weight, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [sum_valid_choices C G Φ σ hinv]
  rfl

end MultilinearMoments

/-! ### Four dimensions -/

/-- **Wick's rule** in four dimensions, with a complex shift, for a product of linear forms. -/
theorem integral_gaussian_linear :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ), M.PosDef →
  ∀ (c : ι → Fin 4 → ℂ) (N : ℕ) (b : Fin N → ι → ℝ) (m : Fin N → Fin 4) (a : Fin N → ℂ),
  let f := fun x : ι → Fin 4 → ℝ =>
    Complex.exp (-gaussianExponent M c x) * ∏ e, (a e + ∑ i, (b e i : ℂ) * (x i (m e) + c i (m e)))
  Integrable f ∧
  ∫ x, f x = ((Real.pi ^ 2 : ℝ) : ℂ) ^ Fintype.card ι * ((M.det ^ (-(2 : ℝ)) : ℝ) : ℂ) *
    ∑ σ ∈ pairings N, ∏ e, if σ e = e then a e else
      if e < σ e then (if m e = m (σ e) then ((dotProduct (b e) (M⁻¹.mulVec (b (σ e))) / 2 : ℝ) :
          ℂ) else 0) else 1 := by
  intro ι _ _ M hM c N b m a
  simpa only [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, neg_div, Real.rpow_two] using
    integral_shifted_gaussian_linear M hM c b m a

/-- **Wick's rule for matrices**: the integrand is linear in each of `N` matrices. A pair has a
common index. -/
theorem integral_gaussian_multilinear :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ), M.PosDef →
  ∀ (c : ι → Fin 4 → ℂ) (N : ℕ) (b : Fin N → ι → ℝ) (C : Fin N → SeSpinMatrix) (G : Fin 4 →
      SeSpinMatrix)
    (Φ : MultilinearMap ℂ (fun _ : Fin N => SeSpinMatrix) ℂ),
  let f := fun x : ι → Fin 4 → ℝ => Complex.exp (-gaussianExponent M c x) *
    Φ fun e => C e + ∑ μ, (∑ i, (b e i : ℂ) * (x i μ + c i μ)) • G μ
  Integrable f ∧
  ∫ x, f x = ((Real.pi ^ 2 : ℝ) : ℂ) ^ Fintype.card ι * ((M.det ^ (-(2 : ℝ)) : ℝ) : ℂ) *
    ∑ σ ∈ pairings N, ((∏ e, if e < σ e then dotProduct (b e) (M⁻¹.mulVec (b (σ e))) / 2 else 1 :
        ℝ) : ℂ) *
      ∑ m : Fin N → Fin 4 with ∀ e, m (σ e) = m e ∧ (σ e = e → m e = 0),
        Φ fun e => if σ e = e then C e else G (m e) := by
  intro ι _ _ M hM c N b C G Φ
  simpa only [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, neg_div, Real.rpow_two] using
    integral_shifted_gaussian_multilinear M hM c b C G Φ

end

end QED.FourLoop.ProperTime

end
