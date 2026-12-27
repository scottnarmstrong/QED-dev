/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerPlainIntegrable

/-!
# Group IV(d): the change of the path

At a positive photon mass the integral over the three momenta is the same for small constant
shifts of the energies and on the path `path`, where the shifts depend on the spatial momenta.

* `integrable_kernelReg`: the integrand on the path `path` is integrable;
* `integral_constPath`: the change of the path.

At fixed spatial momenta the shifts are moved along a segment. All shifts of the segment are
admissible, so the integrand is holomorphic there. The integral over the energies is a holomorphic
function of one complex parameter `w` which does not change if a real number is added to `w`. Its
derivative is therefore zero.
-/

public section

open Complex MeasureTheory Set Topology

namespace QED.FourLoop.InnerLight

/-! ### The segment of shifts -/

private theorem photonShift_segment (β c : Fin 3 → ℝ) (τ : ℝ) (j : Fin 4) :
    photonShift (fun j => β j + τ * (c j - β j)) j =
      (1 - τ) * photonShift β j + τ * photonShift c j := by
  fin_cases j <;> simp [photonShift] <;> ring

/-- The admissible shifts are a convex set. -/
theorem Adm.segment {μ : ℝ} {β c : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ β a)
    (h' : Adm μ c a) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Adm μ (fun j => β j + τ * (c j - β j)) a := by
  have s0 : 0 ≤ 1 - τ := by linarith
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · nlinarith [mul_nonneg s0 (h.nonneg j), mul_nonneg h0 (h'.nonneg j)]
  · nlinarith [mul_le_mul_of_nonneg_left (h.le_half j) s0,
      mul_le_mul_of_nonneg_left (h'.le_half j) h0]
  · rw [photonShift_segment]
    have a1 := mul_le_mul_of_nonneg_left (h.photon_sq j) s0
    have a2 := mul_le_mul_of_nonneg_left (h'.photon_sq j) h0
    nlinarith [mul_nonneg (mul_nonneg s0 h0) (sq_nonneg (photonShift β j - photonShift c j))]

/-- Admissibility depends on the spatial momenta only. -/
theorem Adm.congr {μ : ℝ} {κ : Fin 3 → ℝ} {a b : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a)
    (hab : ∀ j, ∀ l : Fin 3, a j l.succ = b j l.succ) : Adm μ κ b := by
  refine ⟨h.nonneg, h.le_half, fun j => ?_⟩
  have e (l : Fin 3) : realPhoton b j l.succ = realPhoton a j l.succ := by
    fin_cases j <;> simp [realPhoton, hab]
  simp only [e]
  exact h.photon_sq j

/-- Small constant shifts are admissible. -/
theorem adm_const {μ : ℝ} (hμ1 : μ ≤ 1) {β : Fin 3 → ℝ} (hβ : ∀ j, 0 < β j ∧ β j ≤ μ / 4)
    (a : Fin 3 → Fin 4 → ℝ) : Adm μ β a := by
  refine ⟨fun j => (hβ j).1.le, fun j => (hβ j).2.trans (by linarith), fun j => ?_⟩
  have b : |photonShift β j| ≤ μ / 4 := by
    have h0 := hβ 0
    have h1 := hβ 1
    have h2 := hβ 2
    rw [abs_le]
    fin_cases j <;> simp [photonShift] <;> constructor <;> linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at h
  have : 0 ≤ ∑ l : Fin 3, realPhoton a j l.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg μ]

/-- The shifts on the path of the integral are admissible. -/
theorem adm_path (μ : ℝ) (a : Fin 3 → Fin 4 → ℝ) : Adm μ (pathShift a) a := by
  refine ⟨pathShift_nonneg a, pathShift_le a, fun j => ?_⟩
  have h := (tame_path a).2.2.1 j
  rw [path_eq, photon_zero] at h
  simp only [photon_succ, ofReal_re] at h
  have e : ((realPhoton a j 0 : ℂ) - I * photonShift (pathShift a) j).im =
      -photonShift (pathShift a) j := by simp
  rw [e, abs_neg] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  nlinarith [sq_nonneg μ]

/-! ### Integrability -/

theorem measurable_constPath (β : Fin 3 → ℝ) : Measurable (constPath β) := by
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun μ => Fin.cases ?_ (fun l => ?_) μ
  · simp only [constPath, Fin.cons_zero]; fun_prop
  · simp only [constPath, Fin.cons_succ]; fun_prop

/-- The bound for shifts with the lower bound `m`. -/
private theorem kernelReg_far {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) {m : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ),
      Adm μ κ a → (∀ j, m ≤ κ j) → ‖kernelReg μ Λ M (constPath κ a)‖ ≤ C * plain a := by
  obtain ⟨C, hC, h⟩ := kernelReg_plain hμ hΛ hM
  refine ⟨C * ∏ _j : Fin 3, (7 * (2 / m)) ^ 3, by positivity, fun κ a hA hκ => ?_⟩
  refine h κ a (fun _ => 7 * (2 / m)) hA (fun j => ?_) fun j =>
    electron_const a hm (hκ j) (hA.le_half j)
  have : 1 ≤ 2 / m := by rw [le_div_iff₀ hm]; linarith
  linarith

/-- **The integrand on the shifted path is integrable** at a positive photon mass. -/
theorem integrable_kernelReg {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) :
    Integrable fun a : Fin 3 → Fin 4 → ℝ => kernelReg μ Λ M fun j => path (a j) := by
  obtain ⟨C, hC, h⟩ := kernelReg_plain hμ hΛ hM
  have hm : Measurable fun a : Fin 3 → Fin 4 → ℝ => kernelReg μ Λ M fun j => path (a j) :=
    (measurable_kernelReg μ Λ M).comp
      (measurable_pi_iff.2 fun j => measurable_path.comp (measurable_pi_apply j))
  refine (integrable_plainMajorant.const_mul (C * 112 ^ 9)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_form_ne] with a ha
  have ha' (j : Fin 3) : a j ≠ 0 := by
    fin_cases j
    · exact ha 0
    · exact ha 1
    · exact ha 2
  have := h (pathShift a) a (fun j => 112 * (1 + ‖a j‖⁻¹)) (adm_path μ a) (fun j => ?_)
    fun j => (electron_path a (ha' j)).trans_eq (by ring)
  · refine this.trans_eq ?_
    simp only [mul_pow, plainMajorant, Fin.prod_univ_three]
    ring
  · have : 0 ≤ ‖a j‖⁻¹ := by positivity
    linarith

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

/-! ### Fixed spatial momenta -/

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

/-- **The change of the path at fixed spatial momenta.** -/
private theorem integral_energies {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M)
    {β c : Fin 3 → ℝ} {q : Fin 3 → Fin 3 → ℝ} (hβ : ∀ e, Adm μ β (join e q))
    (hc : ∀ e, Adm μ c (join e q)) (hβ0 : ∀ j, 0 < β j) (hc0 : ∀ j, 0 < c j)
    (hi : Integrable fun e => plain (join e q)) :
    ∫ e, kernelReg μ Λ M (constPath β (join e q)) =
      ∫ e, kernelReg μ Λ M (constPath c (join e q)) := by
  set δ : Fin 3 → ℝ := fun j => c j - β j with hδ
  -- a common lower bound of the shifts
  obtain ⟨m, hm, hm1, hmβ, hmc⟩ : ∃ m > 0, m ≤ 1 ∧ (∀ j, m ≤ β j) ∧ ∀ j, m ≤ c j := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun j => min (β j) (c j)
    refine ⟨min (β i) (c i), lt_min (hβ0 i) (hc0 i), (min_le_left _ _).trans
      (((hβ 0).le_half i).trans (by norm_num)), fun j => (hi j).trans (min_le_left _ _),
      fun j => (hi j).trans (min_le_right _ _)⟩
  have seg (e : Fin 3 → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
      Adm μ (fun j => β j + τ * δ j) (join e q) := (hβ e).segment (hc e) h0 h1
  have low {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (j : Fin 3) : m ≤ β j + τ * δ j := by
    have a1 := mul_le_mul_of_nonneg_left (hmβ j) (sub_nonneg.2 h1)
    have a2 := mul_le_mul_of_nonneg_left (hmc j) h0
    simp only [hδ]
    linarith
  obtain ⟨C, hC, bound⟩ := kernelReg_far hμ hΛ hM hm hm1
  have mj : Measurable fun e : Fin 3 → ℝ => join e q := by
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun ρ => Fin.cases ?_ (fun l => ?_) ρ
    · simp only [join, Fin.cons_zero]; fun_prop
    · simp only [join, Fin.cons_succ]; fun_prop
  have mK (κ : Fin 3 → ℝ) (s : ℝ) : Measurable fun e : Fin 3 → ℝ =>
      kernelReg μ Λ M (constPath κ (join (e + s • δ) q)) :=
    (measurable_kernelReg μ Λ M).comp ((measurable_constPath κ).comp
      (mj.comp (measurable_id.add_const _)))
  have δ1 : ‖δ‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have b1 := hβ0 j
    have b2 := hc0 j
    have b3 := (hβ 0).le_half j
    have b4 := (hc 0).le_half j
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [hδ] <;> linarith
  set Φ : ℂ → ℂ := fun w => ∫ e, kernelReg μ Λ M (slide β δ q w e) with hΦ
  set J : ℝ → ℂ := fun τ => ∫ e, kernelReg μ Λ M (constPath (fun j => β j + τ * δ j) (join e q))
    with hJ
  have hJΦ (τ : ℝ) : J τ = Φ (-I * τ) := by
    simp only [hJ, hΦ, slide_eq]
    simp
  -- the integral does not see a real translation
  have trans (w : ℂ) (s : ℝ) : Φ (w + s) = Φ w := by
    simp only [hΦ, slide_add]
    exact integral_add_right_eq_self (fun e => kernelReg μ Λ M (slide β δ q w e)) (s • δ)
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
      refine (bound _ _ (seg _ (by linarith) (by linarith))
        (low (by linarith) (by linarith))).trans ?_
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
      have d := differentiableAt_kernelReg hμ hΛ hM
        (seg (e + w.re • δ) (τ := -w.im) (by linarith) (by linarith))
        fun j => hm.trans_le (low (by linarith) (by linarith) j)
      rw [← slide_eq] at d
      refine DifferentiableAt.comp w (g := kernelReg μ Λ M) (f := fun w => slide β δ q w e) d ?_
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
      (fun τ hτ => .of_forall fun e => bound _ _ (seg e hτ.1 hτ.2) (low hτ.1 hτ.2))
      (hi.const_mul C) (.of_forall fun e τ hτ => ?_)
    · simpa using (mK (fun j => β j + τ * δ j) 0).aestronglyMeasurable
    · have d := (differentiableAt_kernelReg hμ hΛ hM (seg e hτ.1 hτ.2)
        fun j => hm.trans_le (low hτ.1 hτ.2 j)).continuousAt
      refine (ContinuousAt.comp (g := kernelReg μ Λ M)
        (f := fun τ : ℝ => constPath (fun j => β j + τ * δ j) (join e q)) d
          ?_).continuousWithinAt
      refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun ρ => Fin.cases ?_ (fun l => ?_) ρ
      · simp only [constPath, Fin.cons_zero]; fun_prop
      · simp only [constPath, Fin.cons_succ]; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun τ hτ => hderiv hτ.1 hτ.2) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hF
  have e0 : J 0 = ∫ e, kernelReg μ Λ M (constPath β (join e q)) := by simp [hJ]
  have e1 : J 1 = ∫ e, kernelReg μ Λ M (constPath c (join e q)) := by simp [hJ, hδ]
  rw [← e0, ← e1]
  exact (sub_eq_zero.1 hF.symm).symm

/-! ### The theorem -/

/-- **The change of the path** at positive photon mass. -/
theorem integral_constPath {μ Λ M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hΛ : μ < Λ) (hM : 1 ≤ M)
    {β : Fin 3 → ℝ} (hβ : ∀ j, 0 < β j ∧ β j ≤ μ / 4) :
    Integrable (fun a => kernelReg μ Λ M (constPath β a)) ∧
      ∫ a, kernelReg μ Λ M (constPath β a) =
        ∫ a : Fin 3 → Fin 4 → ℝ, kernelReg μ Λ M fun j => path (a j) := by
  have hint : Integrable fun a => kernelReg μ Λ M (constPath β a) := by
    obtain ⟨i, hi⟩ := Finite.exists_min β
    obtain ⟨C, _, bound⟩ := kernelReg_far hμ hΛ.le hM (hβ i).1 (by linarith [(hβ i).2])
    exact (integrable_plain.const_mul C).mono'
      ((measurable_kernelReg μ Λ M).comp (measurable_constPath β)).aestronglyMeasurable
      (.of_forall fun a => bound β a (adm_const hμ1 hβ a) hi)
  refine ⟨hint, ?_⟩
  rw [integral_join hint, integral_join (integrable_kernelReg hμ hΛ.le hM)]
  have hq : ∀ᵐ q : Fin 3 → Fin 3 → ℝ, ∀ j, q j ≠ 0 :=
    ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure (Fin 3 → ℝ))) j 0
  refine integral_congr_ae ?_
  filter_upwards [hq, (integrable_join integrable_plain).prod_left_ae] with q hq hi
  set c : Fin 3 → ℝ := pathShift (join 0 q) with hc
  have shift (e : Fin 3 → ℝ) : pathShift (join e q) = c := by
    funext j
    simp [hc, pathShift, spaceNorm, join]
  have hc0 (j : Fin 3) : 0 < c j := by
    have : 0 < spaceNorm (join 0 q j) := by
      refine Real.sqrt_pos.2 ?_
      obtain ⟨l, hl⟩ := Function.ne_iff.1 (hq j)
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨l, Finset.mem_univ _, ?_⟩
      have : join 0 q j l.succ = q j l := by simp [join]
      rw [this]
      exact sq_pos_of_ne_zero hl
    rw [hc, pathShift]
    positivity
  simp only [path_eq, shift]
  exact integral_energies hμ hΛ.le hM (fun e => adm_const hμ1 hβ _)
    (fun e => by rw [← shift e]; exact adm_path μ _) (fun j => (hβ j).1) hc0 hi

end QED.FourLoop.InnerLight

end
