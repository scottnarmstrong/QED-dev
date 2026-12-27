/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEpsPath
public import QED.FourLoop.SetThree.RotateLimit
public import QED.FourLoop.Statement.KsPhoton

/-!
# Group IV(d): the closed loop on the path of the rotation

The closed loop `boxAt`, as a function of the three outer momenta, belongs to the class `Tilt` with
the exponent zero (`tilt_boxAt`): at a positive prescription it is holomorphic and bounded on the
path of the energies, and after the full rotation it is bounded uniformly in the prescription and
continuous up to the prescription zero.

* `differentiableAt_integral_compact`: an integral over a compact set of a jointly holomorphic
  function is holomorphic in the parameters;
* `differentiableAt_piece`: the loop of one mass is holomorphic in the momenta and in the constant
  of the denominator, as long as the denominator is off the cut;
* `norm_boxAt_le`: the bound of the loop from the bound of its integrand.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.TotalProof.Lbl (gammaE numE slashE)
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link (tl quarter CLoops Tilt Route)

namespace QED.FourLoop.InnerLight

/-! ### Holomorphic integrals over a compact set -/

theorem differentiableAt_integral_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ProperSpace F] {K : Set (Fin 3 → ℝ)}
    (hK : IsCompact K) {f : E × F → ℂ} {φ : (Fin 3 → ℝ) → E} (hφ : Continuous φ) {w₀ : F}
    (hf : ∀ x ∈ K, ContDiffAt ℂ 1 f (φ x, w₀)) :
    IntegrableOn (fun x => f (φ x, w₀)) K ∧
      DifferentiableAt ℂ (fun w => ∫ x in K, f (φ x, w)) w₀ := by
  set U : Set (E × F) := {q | ContDiffAt ℂ 1 f q} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun q hq =>
    ContDiffAt.eventually hq (by simp)
  obtain ⟨u, v, -, hvo, hu, hv, huv⟩ := generalized_tube_lemma (hK.image hφ)
    (isCompact_singleton (x := w₀)) hUo (by
      rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, hb⟩
      have e : b = w₀ := hb
      rw [e]
      exact hf x hx)
  obtain ⟨r, hr, hrv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hvo.mem_nhds (hv (Set.mem_singleton w₀)))
  have hsub : (φ '' K) ×ˢ Metric.closedBall w₀ r ⊆ U :=
    (Set.prod_mono hu hrv).trans huv
  have hc1 : ContinuousOn (fderiv ℂ f) U := fun q hq => by
    have h1 : ContDiffAt ℂ 1 f q := hq
    exact (h1.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := ((hK.image hφ).prod (isCompact_closedBall w₀ r)).exists_bound_of_continuousOn
    (hc1.mono hsub)
  have hin (x : Fin 3 → ℝ) (hx : x ∈ K) (w : F) (hw : w ∈ Metric.closedBall w₀ r) :
      (φ x, w) ∈ U := hsub ⟨Set.mem_image_of_mem _ hx, hw⟩
  have hcont (w : F) (hw : w ∈ Metric.closedBall w₀ r) : ContinuousOn (fun x => f (φ x, w)) K :=
    fun x hx => by
      have h1 : ContDiffAt ℂ 1 f (φ x, w) := hin x hx w hw
      exact (h1.continuousAt.comp (f := fun x => (φ x, w)) (by fun_prop)).continuousWithinAt
  have h0 : w₀ ∈ Metric.closedBall w₀ r := Metric.mem_closedBall_self hr.le
  have hi := (hcont w₀ h0).integrableOn_compact (μ := volume) hK
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine ⟨hi, ?_⟩
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := volume.restrict K)
    (F := fun w x => f (φ x, w))
    (F' := fun w x => (fderiv ℂ f (φ x, w)).comp (ContinuousLinearMap.inr ℂ E F))
    (bound := fun _ => C) (Metric.ball_mem_nhds w₀ hr) ?_ hi ?_ ?_ (integrable_const C)
    ?_).differentiableAt
  · filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    exact (hcont w (Metric.ball_subset_closedBall hw)).aestronglyMeasurable hK.measurableSet
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) hK.measurableSet
    refine ContinuousAt.continuousWithinAt (ContinuousAt.clm_comp ?_ continuousAt_const)
    exact (hc1.continuousAt (hUo.mem_nhds (hin x hx w₀ h0))).comp
      (f := fun x => (φ x, w₀)) (by fun_prop)
  · refine (ae_restrict_iff' hK.measurableSet).2 (.of_forall fun x hx w hw => ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := hC (φ x, w) ⟨Set.mem_image_of_mem _ hx, Metric.ball_subset_closedBall hw⟩
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℂ E F)).trans h1
  · refine (ae_restrict_iff' hK.measurableSet).2 (.of_forall fun x hx w hw => ?_)
    have h1 : ContDiffAt ℂ 1 f (φ x, w) := hin x hx w (Metric.ball_subset_closedBall hw)
    exact (h1.differentiableAt (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right (φ x) w)

/-! ### The integrand with complex Feynman parameters -/

section Extend

/-- Complex Feynman parameters, the constant of the denominator, and the three momenta. -/
private abbrev Pt := (Fin 4 → ℂ) × (ℂ × CLoops)

private noncomputable def mom (o : Fin 4 → Fin 4) (q : Pt) (j : Fin 4) : Fin 4 → ℂ :=
  ringMom o (photon fun s => toE (q.2.2 s)) j

private noncomputable def mean (o : Fin 4 → Fin 4) (q : Pt) : Fin 4 → ℂ := ∑ j, q.1 j • mom o q j

private noncomputable def den (o : Fin 4 → Fin 4) (q : Pt) : ℂ :=
  q.2.1 - 1 + (1 + ∑ j, q.1 j * sqC (mom o q j) - sqC (mean o q))

private noncomputable def num (M : ℝ) (o : Fin 4 → Fin 4) (q : Pt) (j : Fin 4) : Spin :=
  numE M (mom o q j - mean o q)

private noncomputable def term (M : ℝ) (o ν : Fin 4 → Fin 4) (q : Pt) : ℂ :=
  let H := fun j => gammaE (ν (o j))
  ringWord H (num M o q) / den o q ^ 2 + ringWord₂ H (num M o q) / (2 * den o q) -
    Complex.log (den o q) / 4 * ringWord₄ H

private theorem term_eq (M : ℝ) (s : ℂ) (o ν : Fin 4 → Fin 4) (w : CLoops) (x : Fin 4 → ℝ) :
    ringTermAt M s o (photon fun j => toE (w j)) ν x = term M o ν (fun j => (x j : ℂ), s, w) := rfl

private theorem den_eq (s : ℂ) (o : Fin 4 → Fin 4) (w : CLoops) (x : Fin 4 → ℝ) :
    denAt s o (photon fun j => toE (w j)) x = den o (fun j => (x j : ℂ), s, w) := rfl

private theorem contDiff_mom (o : Fin 4 → Fin 4) (j μ : Fin 4) :
    ContDiff ℂ 1 fun q : Pt => mom o q j μ := by
  have h (i : Fin 4) : ContDiff ℂ 1 fun q : Pt => photon (fun s => toE (q.2.2 s)) i μ := by
    refine Fin.cases ?_ (fun l => ?_) μ
    · fin_cases i <;> simp [photon, toE] <;> fun_prop
    · fin_cases i <;> simp [photon, toE] <;> fun_prop
  simp only [mom, ringMom, Pi.neg_apply, Finset.sum_apply]
  exact (ContDiff.sum fun s _ => h (o s)).neg

private theorem contDiff_mean (o : Fin 4 → Fin 4) (μ : Fin 4) :
    ContDiff ℂ 1 fun q : Pt => mean o q μ := by
  simp only [mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun j _ => ContDiff.mul (by fun_prop) (contDiff_mom o j μ)

private theorem contDiff_den (o : Fin 4 → Fin 4) : ContDiff ℂ 1 (den o) := by
  unfold den sqC
  refine ContDiff.add (by fun_prop) (ContDiff.sub (contDiff_const.add ?_) ?_)
  · exact ContDiff.sum fun j _ => ContDiff.mul (by fun_prop)
      (ContDiff.sum fun μ _ => (contDiff_mom o j μ).pow 2)
  · exact ContDiff.sum fun μ _ => (contDiff_mean o μ).pow 2

private theorem contDiff_num (M : ℝ) (o : Fin 4 → Fin 4) (j a b : Fin 4) :
    ContDiff ℂ 1 fun q : Pt => num M o q j a b := by
  simp only [num, numE, slashE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.sub_apply]
  exact contDiff_const.sub (ContDiff.sum fun μ _ =>
    ((contDiff_mom o j μ).sub (contDiff_mean o μ)).mul contDiff_const)

private theorem contDiff_mul {A B : Pt → Spin} (hA : ∀ i j, ContDiff ℂ 1 fun q => A q i j)
    (hB : ∀ i j, ContDiff ℂ 1 fun q => B q i j) (i j : Fin 4) :
    ContDiff ℂ 1 fun q => (A q * B q) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (hA i l).mul (hB l j)

private theorem contDiff_word (H : Fin 4 → Spin) {S : Pt → Fin 4 → Spin}
    (h : ∀ l i j, ContDiff ℂ 1 fun q => S q l i j) : ContDiff ℂ 1 fun q => ringWord H (S q) := by
  have c (l i j : Fin 4) : ContDiff ℂ 1 fun _ : Pt => H l i j := contDiff_const
  have h8 := contDiff_mul (contDiff_mul (contDiff_mul (contDiff_mul (contDiff_mul (contDiff_mul
    (contDiff_mul (c 0) (h 0)) (c 1)) (h 1)) (c 2)) (h 2)) (c 3)) (h 3)
  simp only [ringWord, trace, diag_apply]
  exact ContDiff.sum fun i _ => h8 i i

private theorem contDiff_word₂ (H : Fin 4 → Spin) {S : Pt → Fin 4 → Spin}
    (h : ∀ l i j, ContDiff ℂ 1 fun q => S q l i j) : ContDiff ℂ 1 fun q => ringWord₂ H (S q) := by
  unfold ringWord₂
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun ν _ =>
    contDiff_word H fun l a b => ?_
  simp only [Function.update_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_const
  · exact h l a b

private theorem contDiffAt_term (M : ℝ) (o ν : Fin 4 → Fin 4) {q : Pt} (h : den o q ∈ slitPlane) :
    ContDiffAt ℂ 1 (term M o ν) q := by
  have h0 := slitPlane_ne_zero h
  have hD := (contDiff_den o).contDiffAt (x := q)
  have h1 := (contDiff_word (fun j => gammaE (ν (o j))) (contDiff_num M o)).contDiffAt (x := q)
  have h2 := (contDiff_word₂ (fun j => gammaE (ν (o j))) (contDiff_num M o)).contDiffAt (x := q)
  exact ((h1.div (hD.pow 2) (pow_ne_zero 2 h0)).add
    (h2.div (contDiffAt_const.mul hD) (mul_ne_zero two_ne_zero h0))).sub
      ((((contDiffAt_log h).comp q hD).div_const 4).mul contDiffAt_const)

private theorem measurable_term (M : ℝ) (o ν : Fin 4 → Fin 4) : Measurable (term M o ν) := by
  have hD := (contDiff_den o).continuous.measurable
  have h1 := (contDiff_word (fun j => gammaE (ν (o j))) (contDiff_num M o)).continuous.measurable
  have h2 := (contDiff_word₂ (fun j => gammaE (ν (o j))) (contDiff_num M o)).continuous.measurable
  exact ((h1.div (hD.pow_const 2)).add (h2.div (measurable_const.mul hD))).sub
    ((hD.clog.div_const 4).mul_const _)

end Extend

/-! ### The loop of one mass -/

theorem simplex_isCompact : IsCompact simplex := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin 3 → ℝ | ∑ i, x i ≤ 1} := isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hx.1 i)]
    exact (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ i)).trans hx.2

/-- The integrand of the loop of the mass `M`: the sum over the six orders. -/
noncomputable def pieceTerm (M : ℝ) (ν : Fin 4 → Fin 4) (s : ℂ) (w : CLoops) (x : Fin 3 → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ringTermAt M s (order σ) (photon fun j => toE (w j)) ν (weights x)

private theorem continuous_param : Continuous fun x : Fin 3 → ℝ => fun j => (weights x j : ℂ) := by
  refine continuous_pi fun j => continuous_ofReal.comp ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [weights, Fin.cons_zero]; fun_prop
  · simp only [weights, Fin.cons_succ]; fun_prop

theorem differentiableAt_piece (M : ℝ) (ν : Fin 4 → Fin 4) {s : ℂ} {w : CLoops}
    (h : ∀ σ : Equiv.Perm (Fin 3), ∀ x ∈ simplex,
      denAt s (order σ) (photon fun j => toE (w j)) (weights x) ∈ slitPlane) :
    IntegrableOn (pieceTerm M ν s w) simplex ∧
      DifferentiableAt ℂ (fun q : ℂ × CLoops => ∫ x in simplex, pieceTerm M ν q.1 q.2 x) (s, w) :=
  differentiableAt_integral_compact (E := Fin 4 → ℂ) (F := ℂ × CLoops) simplex_isCompact
    (f := fun q => ∑ σ : Equiv.Perm (Fin 3), term M (order σ) ν q)
    (φ := fun x j => (weights x j : ℂ)) continuous_param (w₀ := (s, w))
    fun x hx => ContDiffAt.sum fun σ _ => contDiffAt_term M (order σ) ν (h σ x hx)

theorem measurable_piece (M : ℝ) (ν : Fin 4 → Fin 4) (s : ℂ) :
    Measurable fun w : CLoops => ∫ x in simplex, pieceTerm M ν s w x := by
  have h : Measurable fun p : CLoops × (Fin 3 → ℝ) => pieceTerm M ν s p.1 p.2 := by
    refine Finset.measurable_fun_sum _ fun σ _ => ?_
    refine (measurable_term M (order σ) ν).comp
      (f := fun p : CLoops × (Fin 3 → ℝ) => ((fun j => (weights p.2 j : ℂ)), s, p.1)) ?_
    exact (continuous_param.measurable.comp measurable_snd).prodMk
      (measurable_const.prodMk measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict simplex)).measurable

theorem boxAt_eq_piece (X : Params) (ε : ℝ) (w : CLoops) (ν : Fin 4 → Fin 4) :
    boxAt X ε (photon fun j => toE (w j)) ν = ∑ f, ((flavors X).coeff f : ℂ) *
      ∫ x in simplex, pieceTerm ((flavors X).mass f) ν
        (((flavors X).mass f ^ 2 : ℝ) - ε * I) w x := rfl

/-! ### The masses -/

theorem sum_coeff {X : Params} (h : Physical X) : ∑ f, (flavors X).coeff f = 0 := by
  have := h.ha
  simp [flavors, Lepton.leptonFlavors, Fin.sum_univ_three, QED.WickModel.Params.loopCoeff]
  linarith

theorem mass_mem {X : Params} (h : Physical X) (f : Fields) :
    X.m ≤ (flavors X).mass f ∧ (flavors X).mass f ≤ X.m + X.M₁ + X.M₂ := by
  have h0 := h.hm
  have h1 := h.h₁
  have h2 := h.h₂
  rcases f with i | ⟨i, _⟩
  · fin_cases i <;> simp [flavors, Lepton.leptonFlavors, QED.WickModel.Params.mass] <;>
      (try constructor) <;> linarith
  · exact i.elim0

/-! ### The bound of the loop -/

/-- The loop is bounded if the sum of its integrands over the masses is bounded by the majorant. -/
theorem norm_boxAt_le {X : Params} {ε K : ℝ} {w : CLoops} {ν : Fin 4 → Fin 4}
    (hi : ∀ f, IntegrableOn (pieceTerm ((flavors X).mass f) ν
      (((flavors X).mass f ^ 2 : ℝ) - ε * I) w) simplex)
    (h : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ), (∀ j, 0 < weights x j) →
      ‖∑ f, ((flavors X).coeff f : ℂ) * ringTermAt ((flavors X).mass f)
        (((flavors X).mass f ^ 2 : ℝ) - ε * I) (order σ) (photon fun j => toE (w j)) ν
          (weights x)‖ ≤ K * edge x) :
    ‖boxAt X ε (photon fun j => toE (w j)) ν‖ ≤ 6 * K * ∫ x in simplex, edge x := by
  rw [boxAt_eq_piece]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun f _ => (hi f).const_mul _]
  refine norm_integral_le_of_norm_le (integrableOn_edge.const_mul (6 * K)) ?_
  filter_upwards [ae_weights_pos] with x hx
  simp only [pieceTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le_of_le _ fun σ _ => h σ x hx).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp [Nat.factorial]
  ring

/-! ### The class -/

open SetThree in
/-- **The closed loop on the path of the rotation.** It belongs to the class `Tilt` without decay:
holomorphic on the path, bounded at positive prescription, bounded after the rotation uniformly in
the prescription, continuous up to the prescription zero. -/
theorem tilt_boxAt {X : Params} (h : Physical X) {c : Fin 3 → ℝ} (hc : Shifts X.m X.mγ c)
    {n : ℕ} (b : Fin n → Fin 3 → ℤ) (ν : Fin 4 → Fin 4) :
    Tilt (nearRoute c (rest X.m) (radius X.m c)) b 0 fun ω w =>
      boxAt X ω.1.1 (photon fun j => toE (w j)) ν := by
  have hm := mass_mem h
  have hE : 0 ≤ ∫ x in simplex, edge x := integral_nonneg edge_nonneg
  have piece (ε : ℝ) (z : ℂ) (hz : 0 ≤ z.re ∧ 0 ≤ z.im ∧ 0 < ε ∨ z = I) (τ : Fin 3 → ℝ)
      (v : Fin 3 → Fin 3 → ℝ) (f : Fields) :=
    differentiableAt_piece ((flavors X).mass f) ν
      (s := ((flavors X).mass f ^ 2 : ℝ) - ε * I) (w := tl c 0 z τ v) fun σ x hx =>
        denAt_slit hc.pos hc.sum (hm f).1 hz σ τ v hx
  refine ⟨fun ω => ?_, fun ω hω a τ v z hz => ?_, fun ω hω a v => ?_, ?_, fun τ v => ?_⟩
  · simp only [boxAt_eq_piece]
    exact Finset.measurable_fun_sum _ fun f _ => (measurable_piece _ _ _).const_mul _
  · simp only [boxAt_eq_piece]
    refine DifferentiableAt.fun_sum fun f _ => DifferentiableAt.const_mul ?_ _
    exact (piece ω.1.1 z (.inl ⟨hz.1, hz.2.1, hω⟩) τ v f).2.comp (tl c 0 z τ v)
      (f := fun w : CLoops => ((((flavors X).mass f ^ 2 : ℝ) - ω.1.1 * I : ℂ), w))
      ((differentiableAt_const _).prodMk differentiableAt_id)
  · obtain ⟨κ, B, hκ, hB, hr⟩ := exists_rect hc.pos hc.sum (M₁ := X.m + X.M₁ + X.M₂) hω a v
    obtain ⟨K, hK, hb⟩ := exists_ringTermAt_le (flavors X).coeff (flavors X).mass (sum_coeff h)
      hB hκ
    refine ⟨6 * K * ∫ x in simplex, edge x, by positivity, fun z hz τ => ?_⟩
    rw [Link.majF_zero, mul_one]
    refine norm_boxAt_le
      (fun f => (piece ω.1.1 z (.inl ⟨hz.1, hz.2.1, hω⟩) τ v f).1) fun σ x hx => ?_
    obtain ⟨A, hA, h1, h2⟩ := hr σ x τ z hz hx
    exact hb _ _ _ _ _ A hx hA (fun f => h1 _ (hm f).1 (hm f).2) h2
  · obtain ⟨κ, B, hκ, hB, hr⟩ := exists_flat hc.pos hc.sum
    obtain ⟨K, hK, hb⟩ := exists_ringTermAt_le (flavors X).coeff (flavors X).mass (sum_coeff h)
      hB hκ
    refine ⟨6 * K * ∫ x in simplex, edge x, by positivity, fun ω τ v => ?_⟩
    rw [Link.majF_zero, mul_one]
    refine norm_boxAt_le (fun f => (piece ω.1.1 I (.inr rfl) τ v f).1) fun σ x hx => ?_
    obtain ⟨A, hA, h1, h2⟩ := hr σ x τ v hx
    exact hb _ _ _ _ _ A hx hA (fun f => h1 _ (hm f).1 _) h2
  · simp only [boxAt_eq_piece]
    refine continuous_finsetSum _ fun f _ => continuous_const.mul ?_
    refine continuous_iff_continuousAt.2 fun ω => ?_
    have h1 := (piece ω.1.1 I (.inr rfl) τ v f).2.continuousAt
    refine h1.comp (f := fun ω : Near (rest X.m) (radius X.m c) =>
      ((((flavors X).mass f ^ 2 : ℝ) - ω.1.1 * I : ℂ), tl c 0 I τ v)) (Continuous.continuousAt ?_)
    fun_prop

end QED.FourLoop.InnerLight

end
