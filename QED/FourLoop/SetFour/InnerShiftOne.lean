/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRealLine
import QED.FourLoop.SetFourA.Num.BoundHolo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Group IV(d): from real momenta to the shifted path, and between shifted paths

* `integral_shift`: the integral of a function of the three momenta does not change if the shifts
  of the energies are multiplied by a number between zero and one, under a bound and a condition
  of differentiability at fixed spatial momenta;
* `lineInt_shift`: at fixed photon regulators the integral with at most one insertion is the same
  at real momenta and on any path with the shifts `τ r / (2 (1 + r))`, `0 ≤ τ ≤ 1`, and both
  integrals converge absolutely;
* `kernelReg_shift`: for the whole integrand the integral on the path `path` is the same as on the
  path with the shifts `τ r / (2 (1 + r))`, `0 < τ ≤ 1`.

At spatial momenta different from zero the electron denominators do not vanish at real energies.
All shifts are therefore moved together at fixed spatial momenta, from the real axis to the path.
-/

public section

open Complex MeasureTheory Matrix Set Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### Energies and spatial momenta -/

/-- The momenta with the energies `e` and the spatial parts `q`. -/
private def join (e : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  fun j => Fin.cons (e j) (q j)

/-- The energies and the spatial parts. -/
private noncomputable def split : (Fin 3 → Fin 4 → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin 3 =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin 3))

private theorem split_preserving : MeasurePreserving split :=
  (volume_preserving_pi fun _ : Fin 3 =>
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin 3))

private theorem join_split (a : Fin 3 → Fin 4 → ℝ) : join (split a).1 (split a).2 = a := by
  funext j μ
  refine Fin.cases rfl (fun l => rfl) μ

private theorem integrable_join {E : Type*} [NormedAddCommGroup E] {f : (Fin 3 → Fin 4 → ℝ) → E}
    (hf : Integrable f) : Integrable fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      f (join p.1 p.2) := by
  rw [← split_preserving.integrable_comp_emb split.measurableEmbedding]
  exact hf.congr (.of_forall fun a => by simp [join_split])

private theorem integral_join {f : (Fin 3 → Fin 4 → ℝ) → ℂ} (hf : Integrable f) :
    ∫ a, f a = ∫ q, ∫ e, f (join e q) := by
  rw [← integral_prod_symm _ (integrable_join hf)]
  refine Eq.trans ?_ (split_preserving.integral_comp split.measurableEmbedding
    fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) => f (join p.1 p.2))
  simp only [join_split]

/-- The momenta with the shift `β - w δ` of the energies. -/
private noncomputable def slide (β δ : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (w : ℂ)
    (e : Fin 3 → ℝ) : Fin 3 → Fin 4 → ℂ :=
  fun j => Fin.cons ((e j : ℂ) - I * β j + w * δ j) fun k => (q j k : ℂ)

private theorem slide_eq (β δ : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (w : ℂ) (e : Fin 3 → ℝ) :
    slide β δ q w e = constPath (fun j => β j + -w.im * δ j) (join (e + w.re • δ) q) := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp only [slide, constPath, join, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← re_add_im w]
    push_cast
    ring
  · simp [slide, constPath, join]

private theorem slide_add (β δ : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (w : ℂ) (s : ℝ)
    (e : Fin 3 → ℝ) : slide β δ q (w + s) e = slide β δ q w (e + s • δ) := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp only [slide, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp [slide]

/-- The space of the energies: all shifts are moved together. -/
private theorem integral_segment {f : (Fin 3 → Fin 4 → ℂ) → ℂ} (hf : Measurable f)
    {β c : Fin 3 → ℝ} {q : Fin 3 → Fin 3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hδ1 : ∀ j, |c j - β j| ≤ 1)
    (bound : ∀ (e : Fin 3 → ℝ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      ‖f (constPath (fun j => β j + τ * (c j - β j)) (join e q))‖ ≤ C * plain (join e q))
    (diff : ∀ (e : Fin 3 → ℝ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      DifferentiableAt ℂ f (constPath (fun j => β j + τ * (c j - β j)) (join e q)))
    (hi : Integrable fun e => plain (join e q)) :
    ∫ e, f (constPath β (join e q)) = ∫ e, f (constPath c (join e q)) := by
  set δ : Fin 3 → ℝ := fun j => c j - β j with hδ
  have mj : Measurable fun e : Fin 3 → ℝ => join e q := by
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun ρ => Fin.cases ?_ (fun l => ?_) ρ
    · simp only [join, Fin.cons_zero]; fun_prop
    · simp only [join, Fin.cons_succ]; fun_prop
  have mK (κ : Fin 3 → ℝ) (s : ℝ) : Measurable fun e : Fin 3 → ℝ =>
      f (constPath κ (join (e + s • δ) q)) :=
    hf.comp ((measurable_constPath κ).comp
      (mj.comp (measurable_id.add_const _)))
  have δ1 : ‖δ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => hδ1 j
  set Φ : ℂ → ℂ := fun w => ∫ e, f (slide β δ q w e) with hΦ
  set J : ℝ → ℂ := fun τ => ∫ e, f (constPath (fun j => β j + τ * δ j) (join e q))
    with hJ
  have hJΦ (τ : ℝ) : J τ = Φ (-I * τ) := by
    simp only [hJ, hΦ, slide_eq]
    simp
  -- the integral does not see a real translation
  have trans (w : ℂ) (s : ℝ) : Φ (w + s) = Φ w := by
    simp only [hΦ, slide_add]
    exact integral_add_right_eq_self (fun e => f (slide β δ q w e)) (s • δ)
  have hdiff {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : DifferentiableAt ℂ Φ (-I * τ) := by
    set s : Set ℂ := {w | |w.re| < 1 ∧ w.im < 0 ∧ -1 < w.im} with hs
    have so : IsOpen s :=
      (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
        ((isOpen_lt continuous_im continuous_const).inter
          (isOpen_lt continuous_const continuous_im))
    have sm : s ∈ 𝓝 (-I * (τ : ℂ)) := so.mem_nhds ⟨by simp, by simpa using h0, by simpa using h1⟩
    refine FourLoop.SetFourA.Num.Bound.differentiableAt_integral sm (fun w hw => ?_)
      (hi.const_mul (C * 3 ^ 23)) (.of_forall fun e w hw => ?_) (.of_forall fun e w hw => ?_)
    · simp only [slide_eq]
      exact (mK _ _).aestronglyMeasurable
    · obtain ⟨w1, w2, w3⟩ := hw
      rw [slide_eq]
      refine (bound _ _ (by linarith) (by linarith)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (plain_near ?_) hC
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ρ => ?_
      refine Fin.cases ?_ (fun l => ?_) ρ
      · have b := (norm_le_pi_norm δ j).trans δ1
        have : (join (e + w.re • δ) q - join e q) j 0 = w.re * δ j := by simp [join]
        rw [this, norm_mul, Real.norm_eq_abs w.re]
        nlinarith [norm_nonneg (δ j), abs_nonneg w.re]
      · simp [join]
    · obtain ⟨w1, w2, w3⟩ := hw
      have d := diff (e + w.re • δ) (-w.im) (by linarith) (by linarith)
      rw [← slide_eq] at d
      refine DifferentiableAt.comp w (g := f) (f := fun w => slide β δ q w e) d ?_
      refine differentiableAt_pi.2 fun j => differentiableAt_pi.2 fun ρ =>
        Fin.cases ?_ (fun l => ?_) ρ
      · simp only [slide, Fin.cons_zero]; fun_prop
      · simp only [slide, Fin.cons_succ]; fun_prop
  have hderiv {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : HasDerivAt J 0 τ := by
    have h := (hdiff h0 h1).hasDerivAt
    set D := deriv Φ (-I * τ)
    have line : HasDerivAt (fun s : ℝ => -I * (τ : ℂ) + (s : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add _
    have h' : HasDerivAt Φ D (-I * (τ : ℂ) + ((0 : ℝ) : ℂ)) := by simpa using h
    have k := HasDerivAt.comp (0 : ℝ) h' line
    have hconst : (Φ ∘ fun s : ℝ => -I * (τ : ℂ) + (s : ℂ)) = fun _ => Φ (-I * τ) := by
      funext s; exact trans _ s
    rw [hconst] at k
    have hD : D = 0 := by simpa using (k.unique (hasDerivAt_const _ _))
    have up : HasDerivAt (fun t : ℝ => -I * (t : ℂ)) (-I * 1) τ :=
      (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul _
    have r := HasDerivAt.comp τ h up
    rw [hD, zero_mul] at r
    rwa [show J = Φ ∘ fun t : ℝ => -I * (t : ℂ) from funext hJΦ]
  have hcont : ContinuousOn J (Icc 0 1) := by
    refine continuousOn_of_dominated (bound := fun e => C * plain (join e q)) (fun τ _ => ?_)
      (fun τ hτ => .of_forall fun e => bound e τ hτ.1 hτ.2)
      (hi.const_mul C) (.of_forall fun e τ hτ => ?_)
    · simpa using (mK (fun j => β j + τ * δ j) 0).aestronglyMeasurable
    · have d := (diff e τ hτ.1 hτ.2).continuousAt
      refine (ContinuousAt.comp (g := f)
        (f := fun τ : ℝ => constPath (fun j => β j + τ * δ j) (join e q)) d
          ?_).continuousWithinAt
      refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun ρ => Fin.cases ?_ (fun l => ?_) ρ
      · simp only [constPath, Fin.cons_zero]; fun_prop
      · simp only [constPath, Fin.cons_succ]; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun τ hτ => hderiv hτ.1 hτ.2) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hF
  have e0 : J 0 = ∫ e, f (constPath β (join e q)) := by simp [hJ]
  have e1 : J 1 = ∫ e, f (constPath c (join e q)) := by simp [hJ, hδ]
  rw [← e0, ← e1]
  exact (sub_eq_zero.1 hF.symm).symm

/-! ### The general theorem -/

/-- The shifts `τ r / (2 (1 + r))`. -/
@[expose] noncomputable def partShift (τ : ℝ) (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  τ * pathShift a j

theorem adm_part (μ : ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (a : Fin 3 → Fin 4 → ℝ) :
    Adm μ (partShift τ a) a := by
  have h := (adm_zero μ a).segment (adm_path μ a) h0 h1
  have e : (fun j => (0 : Fin 3 → ℝ) j + τ * (pathShift a j - (0 : Fin 3 → ℝ) j)) =
      partShift τ a := by
    funext j
    simp [partShift]
  rwa [e] at h

theorem measurable_part (τ : ℝ) :
    Measurable fun a : Fin 3 → Fin 4 → ℝ => constPath (partShift τ a) a := by
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun μ => Fin.cases ?_ (fun l => ?_) μ
  · simp only [constPath, partShift, pathShift, spaceNorm, Fin.cons_zero]; fun_prop
  · simp only [constPath, Fin.cons_succ]; fun_prop

theorem partShift_one (a : Fin 3 → Fin 4 → ℝ) :
    constPath (partShift 1 a) a = fun j => path (a j) := by
  rw [path_eq]
  exact congrArg (fun κ => constPath κ a) (funext fun j => one_mul _)

theorem partShift_zero (a : Fin 3 → Fin 4 → ℝ) :
    constPath (partShift 0 a) a = fun j => castE (a j) := by
  rw [← constPath_zero]
  exact congrArg (fun κ => constPath κ a) (funext fun j => zero_mul _)

/-- **The change of the shifts.** At fixed spatial momenta different from zero, `f` is bounded by a
multiple of `plain` and is differentiable at all admissible shifts. If the integrals converge
absolutely for the parts `σ` and `τ` of the shifts, then they are equal. -/
theorem integral_shift {f : (Fin 3 → Fin 4 → ℂ) → ℂ} (hf : Measurable f) {μ : ℝ}
    (bound : ∀ q : Fin 3 → Fin 3 → ℝ, (∀ j, q j ≠ 0) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a → (∀ j l, a j (Fin.succ l) = q j l) →
        ‖f (constPath κ a)‖ ≤ C * plain a)
    (diff : ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a →
      (∀ j, ∃ l : Fin 3, a j l.succ ≠ 0) → DifferentiableAt ℂ f (constPath κ a))
    {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (iσ : Integrable fun a => f (constPath (partShift σ a) a))
    (iτ : Integrable fun a => f (constPath (partShift τ a) a)) :
    ∫ a, f (constPath (partShift σ a) a) = ∫ a, f (constPath (partShift τ a) a) := by
  rw [integral_join iσ, integral_join iτ]
  have hq : ∀ᵐ q : Fin 3 → Fin 3 → ℝ, ∀ j, q j ≠ 0 :=
    ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure (Fin 3 → ℝ))) j 0
  refine integral_congr_ae ?_
  filter_upwards [hq, (integrable_join integrable_plain).prod_left_ae] with q hq hi
  obtain ⟨C, hC, hb⟩ := bound q hq
  have shift (ρ : ℝ) (e : Fin 3 → ℝ) : partShift ρ (join e q) = partShift ρ (join 0 q) := by
    funext j
    simp [partShift, pathShift, spaceNorm, join]
  have seg (e : Fin 3 → ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Adm μ (fun j =>
      partShift σ (join 0 q) j + s * (partShift τ (join 0 q) j - partShift σ (join 0 q) j))
        (join e q) := by
    have a1 := adm_part μ hσ.1 hσ.2 (join e q)
    have a2 := adm_part μ hτ.1 hτ.2 (join e q)
    rw [shift] at a1 a2
    exact a1.segment a2 h0 h1
  simp only [shift]
  refine integral_segment hf hC (fun j => ?_)
    (fun e s h0 h1 => hb _ _ (seg e h0 h1) fun j l => by simp [join])
    (fun e s h0 h1 => diff _ _ (seg e h0 h1) fun j => ?_) hi
  · have a1 := adm_part μ hσ.1 hσ.2 (join 0 q)
    have a2 := adm_part μ hτ.1 hτ.2 (join 0 q)
    rw [abs_le]
    constructor <;> linarith [a1.nonneg j, a1.le_half j, a2.nonneg j, a2.le_half j]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 (hq j)
    exact ⟨l, by simpa [join] using hl⟩

/-! ### The integrand with at most one insertion -/

section Norms

open scoped Matrix.Norms.Operator

private theorem electron_top {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) : ‖numE 1 (restE 1 - constPath κ a j)‖ ≤ 7 * (1 + ‖a j‖) := by
  have h : ‖restE 1 - constPath κ a j‖ ≤ 3 / 2 + ‖a j‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    refine Fin.cases ?_ (fun l => ?_) μ
    · have e : (restE 1 - constPath κ a j) 0 = -((a j 0 : ℝ) : ℂ) + ((κ j - 1 : ℝ) : ℂ) * I := by
        simp [constPath, restE]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_real, norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs (κ j - 1),
        abs_of_nonpos (by linarith)]
      have := norm_le_pi_norm (a j) 0
      linarith
    · have e : (restE 1 - constPath κ a j) l.succ = -((a j l.succ : ℝ) : ℂ) := by
        simp only [Pi.sub_apply, constPath, Fin.cons_succ]
        fin_cases l <;> simp [restE]
      rw [e, norm_neg, norm_real]
      have := norm_le_pi_norm (a j) l.succ
      linarith
  have := norm_nonneg (a j)
  linarith [numE_norm_le (restE 1 - constPath κ a j)]

/-- A lower bound of the denominator bounds the propagator. -/
private theorem electron_low {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) {H : ℝ} (hH : 0 < H) (h : (1 + ‖a j‖) ^ 2 ≤ H *
      ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖) :
    ‖electron (constPath κ a j)‖ ≤ 7 * H * (1 + ‖a j‖)⁻¹ := by
  have hp : 0 < 1 + ‖a j‖ := by positivity
  rw [electron, norm_smul, norm_inv]
  set D := ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ with hD
  have hD0 : 0 < D := by
    by_contra hn
    have : H * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le (not_lt.1 hn)
    nlinarith [pow_pos hp 2]
  have hi : D⁻¹ ≤ H * ((1 + ‖a j‖) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hD0]
    linarith
  refine (mul_le_mul hi (electron_top a h0 h1) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- The propagator at a lower bound of the momentum. -/
theorem electron_space {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} {m : ℝ} (hm : 0 < m)
    (h0 : 0 ≤ κ j) (h1 : κ j ≤ 1 / 2) (h : m ≤ ‖a j‖) :
    ‖electron (constPath κ a j)‖ ≤ 7 * (1 + m⁻¹) ^ 2 * (1 + ‖a j‖)⁻¹ := by
  refine electron_low a h0 h1 (by positivity) ?_
  have h2 := re_le_norm (sqC (constPath κ a j) + 2 * I * constPath κ a j 0)
  have h3 := sum_sq_ge (a j)
  have h4 : ‖a j‖ ^ 2 ≤ ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ := by
    have := (electronDen_shift κ a j).1
    nlinarith
  have h5 : 1 + ‖a j‖ ≤ (1 + m⁻¹) * ‖a j‖ := by
    have : 1 ≤ m⁻¹ * ‖a j‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hm]
      linarith
    linarith
  calc (1 + ‖a j‖) ^ 2 ≤ ((1 + m⁻¹) * ‖a j‖) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    _ = (1 + m⁻¹) ^ 2 * ‖a j‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

private theorem space_den {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) (h : a j ≠ 0) :
    sqC (constPath κ a j) + 2 * I * constPath κ a j 0 ≠ 0 := by
  intro e
  have := (electronDen_shift κ a j).1
  rw [e, zero_re] at this
  have h3 := sum_sq_ge (a j)
  have h4 : 0 < ‖a j‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2
  nlinarith

/-- The bound of the integrand at spatial momenta different from zero. -/
private theorem lineInt_space {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin)
    (i : Option (Fin 3)) (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ j, q j ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a → (∀ j l, a j (Fin.succ l) = q j l) →
        ‖lineInt μ Λ G (inserted (fun j => electron (constPath κ a j)) A i) (constPath κ a)‖ ≤
          C * plain a := by
  obtain ⟨C, hC, h⟩ := lineInt_bound hμ hΛ
  obtain ⟨m, hm, hmq⟩ : ∃ m > 0, ∀ j, m ≤ ‖q j‖ := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun j => ‖q j‖
    exact ⟨‖q i‖, norm_pos_iff.2 (hq i), hi⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 7 * (1 + m⁻¹) ^ 2 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have : 0 < m⁻¹ := by positivity
    rw [hB]
    nlinarith
  refine ⟨C * ‖G‖ * ∏ _j : Fin 3, (1 + ‖A‖) * B ^ 2, by positivity, fun κ a hA ha => ?_⟩
  refine h κ a hA G _ (fun _ => (1 + ‖A‖) * B ^ 2) fun j => ?_
  have hj : m ≤ ‖a j‖ := (hmq j).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
    rw [← ha j l]
    exact norm_le_pi_norm (a j) l.succ)
  have el := electron_space (κ := κ) a hm (hA.nonneg j) (hA.le_half j) hj
  rw [← hB] at el
  have y0 : 0 < (1 + ‖a j‖)⁻¹ := by positivity
  have y1 : (1 + ‖a j‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (a j)])
  have one : ‖electron (constPath κ a j)‖ ≤ (1 + ‖A‖) * B ^ 2 * (1 + ‖a j‖)⁻¹ := by
    refine el.trans (mul_le_mul_of_nonneg_right ?_ y0.le)
    nlinarith [mul_nonneg (norm_nonneg A) (sq_nonneg B)]
  match i with
  | none => exact one
  | some i =>
    rw [inserted, Function.update_apply]
    split_ifs with hij
    · subst hij
      calc _ ≤ ‖electron (constPath κ a j)‖ * ‖A‖ * ‖electron (constPath κ a j)‖ :=
            norm_mul_le_of_le (norm_mul_le _ _) le_rfl
        _ = ‖A‖ * ‖electron (constPath κ a j)‖ ^ 2 := by ring
        _ ≤ ‖A‖ * (B * (1 + ‖a j‖)⁻¹) ^ 2 := by gcongr
        _ = ‖A‖ * B ^ 2 * (1 + ‖a j‖)⁻¹ * (1 + ‖a j‖)⁻¹ := by ring
        _ ≤ ‖A‖ * B ^ 2 * (1 + ‖a j‖)⁻¹ * 1 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg B) y0.le]
    · exact one

private theorem differentiable_photon' : Differentiable ℂ photon := by
  refine differentiable_pi.2 fun j => differentiable_pi.2 fun ρ => ?_
  fin_cases j <;> simp [photon] <;> fun_prop

/-- The photon propagators are holomorphic at admissible shifts. -/
theorem differentiableAt_photonReg {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) {κ : Fin 3 → ℝ}
    {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a) (j : Fin 4) : DifferentiableAt ℂ
      (fun z => photonReg μ Λ (sqC (photon z j))) (constPath κ a) := by
  have hne {s : ℝ} (hs : μ ^ 2 ≤ s ^ 2) :
      sqC (photon (constPath κ a) j) + (s : ℂ) ^ 2 ≠ 0 := by
    intro e
    have := h.photon_re hs j
    rw [e, zero_re] at this
    nlinarith [sq_nonneg ‖realPhoton a j‖, pow_pos hμ 2]
  have hp (ρ : Fin 4) : Differentiable ℂ fun z : Fin 3 → Fin 4 → ℂ => photon z j ρ :=
    differentiable_pi.1 (differentiable_pi.1 differentiable_photon' j) ρ
  have hsq : Differentiable ℂ fun z : Fin 3 → Fin 4 → ℂ => sqC (photon z j) := by
    unfold sqC
    fun_prop
  unfold photonReg
  exact (DifferentiableAt.inv ((hsq _).add_const _) (hne le_rfl)).sub
    (DifferentiableAt.inv ((hsq _).add_const _) (hne (pow_le_pow_left₀ hμ.le hΛ 2)))

/-- **The integrand is holomorphic** at admissible shifts and momenta different from zero. -/
theorem differentiableAt_lineInt {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin)
    (i : Option (Fin 3)) {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a)
    (ha : ∀ j, a j ≠ 0) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
      lineInt μ Λ G (inserted (fun j => electron (z j)) A i) z) (constPath κ a) := by
  have hP : Differentiable ℂ photon := differentiable_photon'
  have hph := differentiableAt_photonReg hμ hΛ h
  have hS (j : Fin 3) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ => electron (z j))
      (constPath κ a) := by
    have hd : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ => sqC (z j) + 2 * I * z j 0)
        (constPath κ a) := by
      unfold sqC
      fun_prop
    unfold electron
    refine (hd.fun_inv (space_den (h.nonneg j) (h.le_half j) (ha j))).fun_smul ?_
    · unfold numE slashE
      simp only [Pi.sub_apply]
      fun_prop
  have hX (j : Fin 3) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
      inserted (fun j => electron (z j)) A i j) (constPath κ a) := by
    match i with
    | none => exact hS j
    | some i =>
      simp only [inserted, Function.update_apply]
      split_ifs
      · exact ((hS i).mul_const A).mul (hS i)
      · exact hS j
  have hT (ν : Fin 4 → Fin 4) : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
      trace (G * lineWord ν (inserted (fun j => electron (z j)) A i))) (constPath κ a) := by
    have h1 : DifferentiableAt ℂ (fun z : Fin 3 → Fin 4 → ℂ =>
        G * lineWord ν (inserted (fun j => electron (z j)) A i)) (constPath κ a) := by
      exact ((((((hX 0).const_mul (gammaE (ν 0))).mul_const (gammaE (ν 1))).mul
        (hX 1)).mul_const (gammaE (ν 2))).mul (hX 2) |>.mul_const (gammaE (ν 3))).const_mul G
    exact (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiableAt.comp _ h1
  unfold lineInt
  simp only [Fin.prod_univ_four]
  refine DifferentiableAt.fun_mul (((hph 0).fun_mul (hph 1)).fun_mul (hph 2) |>.fun_mul (hph 3))
    (DifferentiableAt.fun_sum fun ν _ => (hT ν).fun_mul ?_)
  exact DifferentiableAt.comp (constPath κ a) (g := fun k => box k ν) (f := photon)
    (differentiableAt_box h.wide ν) (hP _)

end Norms

/-- **From real momenta to the path**, with at most one insertion, at fixed photon regulators. For
`τ = 1` the path is `path`, see `partShift_one`; for `τ = 1 / 2` the shifts are
`r / (4 (1 + r))`. -/
theorem lineInt_shift {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (G A : Spin) (i : Option (Fin 3))
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    let f (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
      lineInt μ Λ G (inserted (fun j => electron (z j)) A i) z
    Integrable (fun a => f (constPath (partShift τ a) a)) ∧
      ∫ a, f (constPath (partShift τ a) a) = ∫ a : Fin 3 → Fin 4 → ℝ, f fun j => castE (a j) := by
  intro f
  have hf : Measurable f := measurable_lineInt μ Λ G (measurable_inserted
    (fun j α β => (measurable_electron α β).comp (measurable_pi_apply j)) A i) measurable_id
  have int {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
      Integrable fun a => f (constPath (partShift ρ a) a) := by
    obtain ⟨C, -, hb⟩ := lineInt_near hμ hΛ G A
    refine (integrable_nearMajorant.const_mul C).mono'
      (hf.comp (measurable_part ρ)).aestronglyMeasurable ?_
    filter_upwards [ae_component_ne] with a ha
    exact hb _ a (adm_part μ h0 h1 a) ha i
  refine ⟨int h0 h1, ?_⟩
  have h := integral_shift hf (lineInt_space hμ hΛ G A i) (fun κ a hA ha =>
    differentiableAt_lineInt hμ hΛ G A i hA fun j hj => by
      obtain ⟨l, hl⟩ := ha j
      exact hl (by rw [hj]; rfl)) ⟨h0, h1⟩ ⟨le_rfl, zero_le_one⟩ (int h0 h1)
    (int le_rfl zero_le_one)
  simpa only [partShift_zero] using h

/-! ### The whole integrand -/

section Norms

open scoped Matrix.Norms.Operator

/-- The propagator on a path with a part of the shift. -/
theorem electron_part {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3}
    (ha : a j ≠ 0) : ‖electron (constPath (partShift τ a) a j)‖ ≤
      7 * (24 / τ * (1 + ‖a j‖⁻¹)) * (1 + ‖a j‖)⁻¹ := by
  have hA := adm_part 1 h0.le h1 a
  have k0 := hA.nonneg j
  have k1 := hA.le_half j
  have hx : 0 < ‖a j‖ := norm_pos_iff.2 ha
  refine electron_low a k0 k1 (by positivity) ?_
  obtain ⟨hr, hi⟩ := electronDen_shift (partShift τ a) a j
  set κ := partShift τ a j with hκ
  set D := sqC (constPath (partShift τ a) a j) + 2 * I * constPath (partShift τ a) a j 0
  have h2 := re_le_norm D
  have h3 := sum_sq_ge (a j)
  have h4 : ‖a j‖ ^ 2 ≤ ‖D‖ := by nlinarith
  have t1 : 1 ≤ 1 / τ := by rw [le_div_iff₀ h0]; linarith
  have x0 : ‖a j‖⁻¹ * ‖a j‖ = 1 := inv_mul_cancel₀ hx.ne'
  have x1 : 0 < ‖a j‖⁻¹ := by positivity
  rcases le_or_gt 1 ‖a j‖ with h | h
  · have q1 : (1 + ‖a j‖) ^ 2 ≤ 24 * ‖D‖ := by nlinarith
    refine q1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc (24 : ℝ) ≤ 24 * (1 / τ) := by linarith
      _ = 24 / τ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h5 : |a j 0| ≤ ‖D‖ := by
      refine le_trans ?_ (abs_im_le_norm D)
      rw [hi, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - κ),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (a j 0)]
    have r0 : 0 ≤ spaceNorm (a j) := Real.sqrt_nonneg _
    have r2 : spaceNorm (a j) ≤ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have c (l : Fin 3) : a j l.succ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) ((norm_le_pi_norm (a j) l.succ).trans h.le)
      refine (Finset.sum_le_sum fun l _ => c l).trans ?_
      norm_num
    have h6 : τ * spaceNorm (a j) / 6 ≤ ‖D‖ := by
      have q1 : τ * spaceNorm (a j) / 6 ≤ κ := by
        rw [hκ, partShift, pathShift, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left r0 (by positivity) (by linarith)) h0.le
      nlinarith [sq_nonneg ‖a j‖]
    have h7 : τ * ‖a j‖ ≤ 6 * ‖D‖ := by
      have m : ‖a j‖ ≤ 6 * ‖D‖ / τ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
        rw [le_div_iff₀ h0]
        refine Fin.cases ?_ (fun l => ?_) μ
        · rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (a j 0), norm_nonneg D]
        · have : ‖a j l.succ‖ ≤ spaceNorm (a j) := by
            refine Real.abs_le_sqrt ?_
            exact Finset.single_le_sum (f := fun l : Fin 3 => a j l.succ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
          nlinarith
      rw [le_div_iff₀ h0] at m
      linarith
    have h8 : 4 ≤ 24 / τ * ‖a j‖⁻¹ * ‖D‖ := by
      have e : 24 / τ * ‖a j‖⁻¹ * ‖D‖ = 24 * ‖D‖ / (τ * ‖a j‖) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    have h9 : 0 ≤ 24 / τ * ‖D‖ := by positivity
    nlinarith

/-- **The integrand is integrable** on each path with a part of the shift. -/
theorem integrable_kernelPart {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1) :
    Integrable fun a : Fin 3 → Fin 4 → ℝ => kernelReg μ Λ M (constPath (partShift τ a) a) := by
  obtain ⟨C, hC, h⟩ := kernelReg_plain hμ hΛ hM
  refine (integrable_plainMajorant.const_mul (C * (168 / τ) ^ 9)).mono'
    ((measurable_kernelReg μ Λ M).comp (measurable_part τ)).aestronglyMeasurable ?_
  filter_upwards [ae_component_ne] with a ha
  have ha' (j : Fin 3) : a j ≠ 0 := fun h => ha j 0 (by rw [h]; rfl)
  have t1 : 1 ≤ 168 / τ := by rw [le_div_iff₀ h0]; linarith
  refine (h (partShift τ a) a (fun j => 168 / τ * (1 + ‖a j‖⁻¹)) (adm_part μ h0.le h1 a)
    (fun j => ?_) fun j => (electron_part h0 h1 a (ha' j)).trans_eq (by ring)).trans_eq ?_
  · have : 0 ≤ ‖a j‖⁻¹ := by positivity
    nlinarith
  · simp only [mul_pow, plainMajorant, Fin.prod_univ_three]
    ring

private theorem kernel_space {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M)
    (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ j, q j ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ), Adm μ κ a → (∀ j l, a j (Fin.succ l) = q j l) →
        ‖kernelReg μ Λ M (constPath κ a)‖ ≤ C * plain a := by
  obtain ⟨C, hC, h⟩ := kernelReg_plain hμ hΛ hM
  obtain ⟨m, hm, hmq⟩ : ∃ m > 0, ∀ j, m ≤ ‖q j‖ := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun j => ‖q j‖
    exact ⟨‖q i‖, norm_pos_iff.2 (hq i), hi⟩
  refine ⟨C * ∏ _j : Fin 3, (7 * (1 + m⁻¹) ^ 2) ^ 3, by positivity, fun κ a hA ha => ?_⟩
  refine h κ a (fun _ => 7 * (1 + m⁻¹) ^ 2) hA (fun j => ?_) fun j =>
    electron_space a hm (hA.nonneg j) (hA.le_half j) ((hmq j).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_))
  · have : 0 < m⁻¹ := by positivity
    nlinarith
  · rw [← ha j l]
    exact norm_le_pi_norm (a j) l.succ

/-- The integrand is holomorphic at momenta different from zero, also without a shift. -/
theorem differentiableAt_kernelPart {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M)
    {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a) (ha : ∀ j, a j ≠ 0) :
    DifferentiableAt ℂ (kernelReg μ Λ M) (constPath κ a) := by
  have hw : Wide (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) :=
    h.wide.smul (by positivity) (inv_le_one_of_one_le₀ hM)
  have hP : Differentiable ℂ photon := differentiable_photon'
  unfold kernelReg
  have hph := differentiableAt_photonReg hμ hΛ h
  simp only [Fin.prod_univ_four]
  refine DifferentiableAt.fun_mul (((hph 0).fun_mul (hph 1)).fun_mul (hph 2) |>.fun_mul (hph 3))
    (DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_mul (differentiableAt_lineProj
      (fun j => space_den (h.nonneg j) (h.le_half j) (ha j)) ν) ?_)
  exact DifferentiableAt.comp (constPath κ a) (g := fun k => box k ν)
    (f := fun z => ((M⁻¹ : ℝ) : ℂ) • photon z) (differentiableAt_box hw ν)
    ((hP _).const_smul ((M⁻¹ : ℝ) : ℂ))

end Norms

/-- **From the path `path` to a path with a part of the shift**, for the whole integrand at fixed
photon regulators. For `τ = 1 / 2` the shifts are `r / (4 (1 + r))`. -/
theorem kernelReg_shift {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1) :
    Integrable (fun a => kernelReg μ Λ M (constPath (partShift τ a) a)) ∧
      ∫ a, kernelReg μ Λ M (constPath (partShift τ a) a) =
        ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ M fun j => path (a j) := by
  have i := integrable_kernelPart hμ hΛ hM h0 h1
  refine ⟨i, ?_⟩
  have h := integral_shift (measurable_kernelReg μ Λ M) (kernel_space hμ hΛ hM)
    (fun κ a hA ha => differentiableAt_kernelPart hμ hΛ hM hA fun j hj => by
      obtain ⟨l, hl⟩ := ha j
      exact hl (by rw [hj]; rfl)) ⟨h0.le, h1⟩ ⟨zero_le_one, le_rfl⟩ i
    (integrable_kernelPart hμ hΛ hM one_pos le_rfl)
  simpa only [partShift_one] using h

end QED.FourLoop.InnerLight

end
