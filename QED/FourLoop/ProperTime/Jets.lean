/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.SmoothExtension
public import QED.FourLoop.ProperTime.MonomialBound
public import QED.FourLoop.ProperTime.KernelDerivative
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform derivatives of Gaussian sums in the charts

* `Layout.exists_uniform_jets`: the cleared kernel of a Wick contraction has the derivatives of
  `Chart.HasJets` on the closed cube, with one bound `M * gapTail z` for all charts and all
  dimensions of an interval from `4` on.
* `IsGaussianSum.exists_uniform_jets`: so has the cleared finite sum of the integrals over the gaps.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Filter Topology Set
open scoped ContDiff

namespace QED.FourLoop.ProperTime

noncomputable section

/-- Take chart-coordinate partial derivatives of a function defined jointly with its fibre. -/
private def fibreDiff {m : ℕ} (f : ((Fin m → ℝ) × Times) → ℂ) :
    List Photon → ((Fin m → ℝ) × Times) → ℂ
  | [], p => f p
  | i :: l, p => fderiv ℝ (fibreDiff f l) p (0, Pi.single i 1)

/-- All chart-coordinate derivatives of a jointly smooth function remain jointly smooth. -/
private theorem contDiffOn_fibreDiff {m : ℕ} {f : ((Fin m → ℝ) × Times) → ℂ}
    {s : Set ((Fin m → ℝ) × Times)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (l : List Photon) :
    ContDiffOn ℝ ∞ (fibreDiff f l) s := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp ih).2.clm_apply contDiffOn_const

/-- The partial derivative is the derivative along the corresponding coordinate slice. -/
private theorem hasDerivAt_fibreDiff {m : ℕ} {f : ((Fin m → ℝ) × Times) → ℂ}
    {s : Set ((Fin m → ℝ) × Times)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : Fin m → ℝ} {r : Times} (hr : (z, r) ∈ s) (l : List Photon) (i : Photon) :
    HasDerivAt (fun x => fibreDiff f l (z, Function.update r i x))
      (fibreDiff f (i :: l) (z, r)) (r i) := by
  have hd := ((contDiffOn_fibreDiff hs hf l).differentiableOn (by simp) _ hr).differentiableAt
    (hs.mem_nhds hr)
  have hu : HasDerivAt (fun x => (z, Function.update r i x)) (0, Pi.single i 1) (r i) :=
    (hasDerivAt_const (r i) z).prodMk (hasDerivAt_update r i (r i))
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (r i) hu (by rw [Function.update_eq_self])

/-- The smooth extension computes the derivatives of the cleared kernel on the open cube. -/
private theorem fibreDiff_eq_diff {m : ℕ} {f : ((Fin m → ℝ) × Times) → ℂ}
    {s : Set ((Fin m → ℝ) × Times)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (z : Fin m → ℝ) (g : Times → ℂ) (he : EqOn (fun r => f (z, r)) g openCube)
    (hm : ∀ r ∈ openCube, (z, r) ∈ s) (l : List Photon) :
    EqOn (fun r => fibreDiff f l (z, r)) (iteratedPartial l g) openCube := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro r hr
    have hc : Continuous (Function.update r i) := continuous_const.update i continuous_id
    have hpre : ∀ᶠ x in 𝓝 (r i), Function.update r i x ∈ openCube :=
      hc.continuousAt (isOpen_openCube.mem_nhds (by simpa only [Function.update_eq_self] using hr))
    change fibreDiff f (i :: l) (z, r) = deriv (fun x =>
        iteratedPartial l g (Function.update r i x)) (r i)
    exact (hasDerivAt_fibreDiff hs hf (hm r hr) l i).deriv.symm.trans
      (Filter.EventuallyEq.deriv_eq (hpre.mono fun _ hx => ih hx))

/-- Charts form a finite type because the remaining fields only constrain the finite group data. -/
private theorem finite_chart : Finite Chart := by
  apply Finite.of_injective (fun C : Chart => (C.hard, C.group))
  intro C D h
  cases C
  cases D
  simp_all

/-- Allowed lists have length at most the sum of the four maximal orders. -/
private theorem allowed_length_le (C : Chart) {l : List Photon} (hl : C.IsAllowed l) :
    l.length ≤ 20 := by
  have hcount : (∑ i, l.count i) = l.length := by
    simpa only [Multiset.coe_count, Multiset.coe_card] using
      (Multiset.sum_count_eq_card (m := (l : Multiset Photon)) (fun i _ => Finset.mem_univ i))
  rw [← hcount]
  calc
    (∑ i, l.count i) ≤ ∑ _ : Photon, (5 : ℕ) := Finset.sum_le_sum fun i _ =>
      (hl i).trans (by unfold Chart.maxOrder; split_ifs <;> decide)
    _ = 20 := by simp

/-- Continuous coefficients on an interval of dimensions have a positive uniform norm bound. -/
private theorem coefficient_bound {f : ℝ → ℂ} {D : ℝ} (hf : ContinuousOn f (Icc 4 D)) :
    ∃ B > 0, ∀ d ∈ Icc 4 D, ‖f d‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),
    fun d hd => (hB d hd).trans (le_max_right _ _)⟩

namespace Layout

variable {L : Layout}

/-- `Layout.abs_monomial_le` bounds each term of the expansion after cancelling the positive ratio
powers. -/
private theorem diff_bound (w : L.WickTerm)
    (C : Chart) (l : List Photon) (hl : C.IsAllowed l) (D : ℝ) :
    ∃ K > 0, ∀ d ∈ Icc 4 D, ∀ z, ∀ r ∈ openCube,
      ‖iteratedPartial l (C.cleared d (fun t => L.kernel w d t z)) r‖ ≤ K * gapTail z := by
  obtain ⟨n, a, b, hdegrees, hdiff⟩ := L.iteratedPartial_cleared_kernel w C l
  choose M hM hmono using fun k => L.abs_monomial_le (a k)
  choose B hB hb' using fun k => coefficient_bound (f := fun d => (((b k).eval d : ℝ) : ℂ)) (D := D)
    (Complex.continuous_ofReal.comp (b k).continuous).continuousOn
  let K := ∑ k, B k * M k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => mul_nonneg (hB k).le (hM k).le
  refine ⟨1 + K, add_pos_of_pos_of_nonneg zero_lt_one hK, ?_⟩
  intro d hd z r hr
  have hri (i : Photon) : r i ∈ Ioo (0 : ℝ) 1 := hr i (mem_univ i)
  let q : ℝ := ∏ i, r i ^ l.count i
  have hq : 0 < q := Finset.prod_pos fun i _ => pow_pos (hri i).1 _
  have hnorm : ‖∏ i, (r i : ℂ) ^ l.count i‖ = q := by
    simp only [q, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hri _).1]
  have he := hdiff d z r (openCube_inside hr) (fun i => (hri i).2)
  have htail : 0 ≤ gapTail z := (Real.exp_pos _).le
  apply (mul_le_mul_iff_of_pos_right hq).mp
  calc
    _ = ‖(∏ i, (r i : ℂ) ^ l.count i) * iteratedPartial l (C.cleared d (fun t =>
        L.kernel w d t z)) r‖ := by
      rw [norm_mul, hnorm, mul_comm]
    _ = ‖∑ k, (((b k).eval d * L.monomial (a k) C d z r : ℝ) : ℂ)‖ := congrArg norm he
    _ ≤ ∑ k, ‖(((b k).eval d * L.monomial (a k) C d z r : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, (B k * M k) * gapTail z * q := by
      apply Finset.sum_le_sum
      intro k _
      rw [Complex.ofReal_mul, norm_mul, Complex.norm_real (L.monomial _ _ _ _ _), Real.norm_eq_abs]
      calc
        _ ≤ B k * (M k * gapTail z * q) :=
          mul_le_mul (hb' k d hd)
            (hmono k C l hl (hdegrees k) d hd.1 z r (openCube_inside hr))
            (abs_nonneg _) (hB k).le
        _ = _ := by ring
    _ = K * gapTail z * q := by simp only [K, Finset.sum_mul]
    _ ≤ (1 + K) * gapTail z * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) htail) hq.le

/-- Finiteness of charts and allowed derivative lists gives a single bound for all derivatives. -/
private theorem uniform_diff_bound (w : L.WickTerm) (D : ℝ) :
    ∃ M > 0, ∀ (C : Chart) l, C.IsAllowed l → ∀ d ∈ Icc 4 D, ∀ z, ∀ r ∈ openCube,
      ‖iteratedPartial l (C.cleared d (fun t => L.kernel w d t z)) r‖ ≤ M * gapTail z := by
  let S := {p : Chart × List Photon // p.1.IsAllowed p.2}
  have : Finite Chart := finite_chart
  have : Finite {l : List Photon // l.length ≤ 20} := List.finite_length_le Photon 20
  have : Finite S := Finite.of_injective
    (fun p : S => (p.1.1, ⟨p.1.2, allowed_length_le p.1.1 p.2⟩) :
      S → Chart × {l : List Photon // l.length ≤ 20}) (by
    intro p q h
    apply Subtype.ext
    exact Prod.ext (congrArg (@Prod.fst Chart {l : List Photon // l.length ≤ 20}) h)
      (congrArg (fun x : Chart × {l : List Photon // l.length ≤ 20} => x.2.1) h))
  choose K hK hKb using fun p : S => diff_bound w p.1.1 p.1.2 p.2 D
  obtain ⟨B, hB⟩ := (Set.finite_range K).bddAbove
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro C l hl d hd z r hr
  let p : S := ⟨(C, l), hl⟩
  have hp : K p ≤ B := hB (Set.mem_range_self p)
  exact (hKb p d hd z r hr).trans
    (mul_le_mul_of_nonneg_right (hp.trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- **The cleared kernels have uniform derivatives in all charts**, up to the closed cube, for the
dimensions between `4` and `D`. The bound decays in the variables of the gaps. -/
theorem exists_uniform_jets (L : Layout) (w : L.WickTerm) (D : ℝ) :
    ∃ M > 0, ∀ (C : Chart) (d : ℝ), d ∈ Icc 4 D →
      ∃ U : L.GapVars → List Photon → Times → ℂ,
        (∀ l, C.IsAllowed l → ∀ r ∈ cube, Measurable (fun z => U z l r)) ∧
        ∀ z, C.HasJets (U z) (M * gapTail z) ∧
          ∀ r ∈ positiveCube, U z [] r = C.cleared d (fun t => L.kernel w d t z) r := by
  obtain ⟨M, hM, hbound⟩ := uniform_diff_bound w D
  refine ⟨M, hM, ?_⟩
  intro C d hd
  obtain ⟨n, a, b, _, he⟩ := L.iteratedPartial_cleared_kernel w C []
  let F (p : L.GapVars × Times) := ∑ k, (((b k).eval d * extendedMonomial (a k) C d p : ℝ) : ℂ)
  have hF : ContDiffOn ℝ ∞ F (chartDomain L C) := by
    apply ContDiffOn.sum
    intro k _
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_extendedMonomial (a k) C d))
  have hs := isOpen_chartDomain L C
  have hm (z : L.GapVars) (r : Times) (hr : r ∈ cube) : (z, r) ∈ chartDomain L C :=
      chartDet_pos C hr z
  have hEq (z : L.GapVars) : EqOn (fun r => F (z, r))
      (C.cleared d (fun t => L.kernel w d t z)) openCube := by
    intro r hr
    have h := openCube_inside hr
    have he' := he d z r h (fun i => (hr i (mem_univ i)).2)
    have hmon (k : Fin n) := extendedMonomial_eq (a k) C d h z
    simpa [F, hmon, iteratedPartial] using he'.symm
  have hcont (l : List Photon) (z : L.GapVars) : ContinuousOn (fun r => fibreDiff F l (z,
      r)) cube :=
    (contDiffOn_fibreDiff hs hF l).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun r hr => hm z r hr)
  refine ⟨fun z l r => fibreDiff F l (z, r), ?_, ?_⟩
  · intro l _ r hr
    have h : Continuous (fun z => fibreDiff F l (z, r)) :=
      continuousOn_univ.mp ((contDiffOn_fibreDiff hs hF l).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun z _ => hm z r hr))
    exact h.measurable
  · intro z
    refine ⟨?_, ?_⟩
    · intro l hl
      refine ⟨hcont l z, ?_⟩
      intro r hr
      refine ⟨?_, fun i _ => (hasDerivAt_fibreDiff hs hF (hm z r hr) l i).hasDerivWithinAt⟩
      have hdiff := fibreDiff_eq_diff hs hF z _ (hEq z)
        (fun q hq => hm z q (openCube_inside hq).1) l
      have hle (q : Times) (hq : q ∈ openCube) : ‖fibreDiff F l (z, q)‖ ≤ M * gapTail z := by
        rw [show fibreDiff F l (z, q) = _ from hdiff hq]
        exact hbound C l hl d hd z q hq
      have hcont' : ContinuousOn (fun q => ‖fibreDiff F l (z, q)‖) (closure openCube) := by
        rw [closure_openCube]
        exact (hcont l z).norm
      exact le_on_closure hle hcont' continuousOn_const (closure_openCube.symm ▸ hr)
    · exact (hEq z).of_subset_closure ((hcont [] z).mono inter_subset_left)
        (continuousOn_clear_kernel C d z w) (fun _ => openCube_inside)
        (closure_openCube.symm ▸ inter_subset_left)

end Layout

/-- The fibre majorant is a product of integrable one-dimensional exponentials. -/
theorem integrable_gapTail (m : ℕ) : Integrable (gapTail (m := m)) := by
  have h₀ : IntegrableOn (fun x : ℝ => Real.exp (-|x| / 9)) (Iic 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Iic).mp
      (integrableOn_exp_mul_Iic (a := 1 / 9) (by norm_num) 0)
    intro x hx
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp hx)]
    congr 1
    ring
  have h₁ : IntegrableOn (fun x : ℝ => Real.exp (-|x| / 9)) (Ioi 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp
      (integrableOn_exp_mul_Ioi (a := -(1 / 9)) (by norm_num) 0)
    intro x hx
    dsimp only
    rw [abs_of_nonneg (mem_Ioi.mp hx).le]
    congr 1
    ring
  have h : Integrable (fun x : ℝ => Real.exp (-|x| / 9)) := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using h₀.union h₁
  have he (z : Fin m → ℝ) : gapTail z = ∏ i, Real.exp (-|z i| / 9) := by
    rw [gapTail, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [funext he, volume_pi]
  exact Integrable.fintype_prod (fun _ => h)

/-- Integrate one-sided derivatives by applying dominated convergence to the slopes. -/
private theorem hasDerivWithinAt_fibre_integral {m : ℕ}
    {F F' : ℝ → (Fin m → ℝ) → ℂ} {B : (Fin m → ℝ) → ℝ} {x : ℝ}
    (hx : x ∈ Icc 0 1) (hB : Integrable B)
    (hF : ∀ y ∈ Icc 0 1, Integrable (F y))
    (hB' : ∀ y ∈ Icc 0 1, ∀ z, ‖F' y z‖ ≤ B z)
    (hD : ∀ y ∈ Icc 0 1, ∀ z,
      HasDerivWithinAt (fun t => F t z) (F' y z) (Icc 0 1) y) :
    HasDerivWithinAt (fun y => ∫ z, F y z) (∫ z, F' x z) (Icc 0 1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : ∀ᶠ y in 𝓝[Icc 0 1 \ {x}] x, y ∈ Icc 0 1 \ {x} := self_mem_nhdsWithin
  have hb (y : ℝ) (hy : y ∈ Icc 0 1 \ {x}) (z : Fin m → ℝ) :
      ‖slope (fun t => F t z) x y‖ ≤ B z := by
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.2)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => hD t ht z) (fun t ht => hB' t ht z) (convex_Icc 0 1) hx hy.1
    rw [slope_def_module, norm_smul, norm_inv]
    calc
      ‖y - x‖⁻¹ * ‖F y z - F x z‖ ≤ ‖y - x‖⁻¹ * (B z * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
      _ = B z := by rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun y z => slope (fun t => F t z) x y) (f := F' x) B
    (hs.mono fun y hy => by
      simp only [slope_def_module]
      exact (((hF y hy.1).sub (hF x hx)).smul _).aestronglyMeasurable)
    (hs.mono fun y hy => ae_of_all _ (hb y hy)) hB
    (ae_of_all _ fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hD x hx z))
  apply hlim.congr'
  filter_upwards [hs] with y hy
  simp only [slope_def_module, integral_smul, integral_sub (hF y hy.1) (hF x hx)]

/-- Fibre integration preserves the jet equations and integrates their uniform bound. -/
theorem integrate_jets (C : Chart) {m : ℕ} (U : (Fin m → ℝ) → List Photon → Times → ℂ)
    {B : (Fin m → ℝ) → ℝ} (hB : Integrable B)
    (hm : ∀ l, C.IsAllowed l → ∀ r ∈ cube, Measurable (fun z => U z l r))
    (hU : ∀ z, C.HasJets (U z) (B z)) :
    C.HasJets (fun l r => ∫ z, U z l r) (∫ z, B z) := by
  have hi (l : List Photon) (hl : C.IsAllowed l) (r : Times) (hr : r ∈ cube) :
      Integrable (fun z => U z l r) :=
    hB.mono' (hm l hl r hr).aestronglyMeasurable
      (ae_of_all _ fun z => ((hU z l hl).2 r hr).1)
  intro l hl
  refine ⟨continuousOn_of_dominated
    (fun r hr => (hi l hl r hr).aestronglyMeasurable)
    (fun r hr => ae_of_all _ fun z => ((hU z l hl).2 r hr).1) hB
    (ae_of_all _ fun z => (hU z l hl).1), ?_⟩
  intro r hr
  refine ⟨norm_integral_le_of_norm_le hB (ae_of_all _ fun z => ((hU z l hl).2 r hr).1), ?_⟩
  intro i hil
  have hself : Function.update r i (r i) = r := Function.update_eq_self i r
  have he (x : ℝ) : Function.update (Function.update r i x) i = Function.update r i := by
    funext y
    rw [Function.update_idem]
  have hj := hasDerivWithinAt_fibre_integral
    (F := fun x z => U z l (Function.update r i x))
    (F' := fun x z => U z (i :: l) (Function.update r i x)) ⟨hr.1 i, hr.2 i⟩ hB
    (fun x hx => hi l hl _ (update_mem_cube hr i hx))
    (fun x hx z => ((hU z (i :: l) hil).2 _ (update_mem_cube hr i hx)).1) (by
      intro x hx z
      have h := ((hU z l hl).2 _ (update_mem_cube hr i hx)).2 i hil
      rwa [Function.update_self, he x] at h)
  simpa only [hself] using hj

/-- Finite linear combinations preserve the jet equations and the sum of their bounds. -/
theorem sum_jets {n : ℕ} (C : Chart) (U : Fin n → List Photon → Times → ℂ)
    (a : Fin n → ℂ) (B : Fin n → ℝ) (h : ∀ k, C.HasJets (U k) (B k)) :
    C.HasJets (fun l r => ∑ k, a k * U k l r) (∑ k, ‖a k‖ * B k) := by
  intro l hl
  refine ⟨continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((h k l hl).1), ?_⟩
  intro r hr
  refine ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_), ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((h k l hl).2 r hr).1 (norm_nonneg _)
  · intro i hil
    exact HasDerivWithinAt.fun_sum fun k _ => (((h k l hl).2 r hr).2 i hil).const_mul (a k)

/-- **A Gaussian sum has uniform derivatives in all charts**: the derivatives of the kernels are
integrated over the gaps and summed. -/
theorem IsGaussianSum.exists_uniform_jets {F : ℝ → Times → ℂ} (hF : IsGaussianSum F) :
    ∃ M > 0, ∀ (C : Chart) (d : ℝ), d ∈ dimBand →
      ∃ U, C.HasJets U M ∧ ∀ r ∈ positiveCube, U [] r = C.cleared d (F d) r := by
  obtain ⟨n, L, w, a, ha, h4⟩ := hF
  choose M hM hjet using fun k => (L k).exists_uniform_jets (w k) (4 + 1 / 16)
  choose b hb hb' using fun k => coefficient_bound (ha k)
  let B (k : Fin n) := ∫ z : (L k).GapVars, M k * gapTail z
  have hB (k : Fin n) : 0 ≤ B k :=
    integral_nonneg fun z => mul_nonneg (hM k).le (Real.exp_pos _).le
  refine ⟨1 + ∑ k, b k * B k, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun k _ => mul_nonneg (hb k).le (hB k))
  intro C d hd
  choose U hm hU using fun k => hjet k C d hd
  let V (k : Fin n) (l : List Photon) (r : Times) := ∫ z, U k z l r
  have hj (k : Fin n) : C.HasJets (V k) (B k) :=
    integrate_jets C (U k) ((integrable_gapTail (L k).gapCount).const_mul (M k)) (hm k)
      (fun z => (hU k z).1)
  refine ⟨fun l r => ∑ k, a k d * V k l r, ?_, ?_⟩
  · intro l hl
    obtain ⟨hc, hh⟩ := sum_jets C V (fun k => a k d) B hj l hl
    refine ⟨hc, fun r hr => ⟨((hh r hr).1.trans (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hb' k d hd) (hB k))).trans ?_, (hh r hr).2⟩⟩
    linarith
  · intro r hr
    have ht : C.times r ∈ orth Photon := by
      apply mem_orth.mpr
      intro j
      apply pow_pos (Finset.prod_pos fun i _ => ?_)
      have hi := mem_orth.mp hr.2 i
      split_ifs <;> positivity
    unfold Chart.cleared
    rw [(h4 (C.times r) ht).2 d hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h (z : (L k).GapVars) := (hU k z).2 r hr
    simp only [V, h, Chart.cleared, integral_const_mul]
    ring

end

end QED.FourLoop.ProperTime

end
