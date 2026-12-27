/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerOrders
import QED.DimReg.LPLiftAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Group IV(d): the tensor is analytic in the momenta

`Good k`: the real part of every Feynman denominator is positive. On an open set of such momenta
the parameter integral converges absolutely (`Good.integrableOn`) and the tensor `box` is continuous
along curves (`box_continuous`) and analytic along complex lines (`box_analytic`).

`eq_zero_of_real`: an analytic function on a strip which vanishes on the real axis vanishes at `i`.
This carries identities from real momenta to complex energies.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-- The real part of every Feynman denominator is positive. -/
def Good (k : Fin 4 → Fin 4 → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), ∀ x ∈ simplex, 0 < (ringDen (order σ) k (weights x)).re

/-- The integrand of the tensor. -/
noncomputable def boxTerm (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (x : Fin 3 → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3),
    (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) 0 ν (weights x))

theorem box_eq (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) :
    box k ν = ∫ x in simplex, boxTerm k ν x := rfl

/-! ### Continuity -/

section Cont

variable {T : Type*} [TopologicalSpace T] {κ : T → Fin 4 → Fin 4 → ℂ} {ω : T → Fin 4 → ℝ}

theorem cont_word {H : Fin 4 → Spin} {S : Fin 4 → T → Spin} (h : ∀ j, Continuous (S j)) :
    Continuous fun t => ringWord H fun j => S j t := by
  unfold ringWord
  fun_prop

private theorem cont_mom (hκ : Continuous κ) (o : Fin 4 → Fin 4) (j : Fin 4) :
    Continuous fun t => ringMom o (κ t) j := by
  unfold ringMom
  fun_prop

private theorem cont_mean (hκ : Continuous κ) (hω : Continuous ω) (o : Fin 4 → Fin 4) :
    Continuous fun t => ringMean o (κ t) (ω t) := by
  have h := cont_mom hκ o
  unfold ringMean
  fun_prop

private theorem cont_den (hκ : Continuous κ) (hω : Continuous ω) (o : Fin 4 → Fin 4) :
    Continuous fun t => ringDen o (κ t) (ω t) := by
  have h := cont_mom hκ o
  have h' := cont_mean hκ hω o
  unfold ringDen sqC
  fun_prop

private theorem cont_num (hκ : Continuous κ) (hω : Continuous ω) (o : Fin 4 → Fin 4) (j : Fin 4) :
    Continuous fun t => numE 1 (ringMom o (κ t) j - ringMean o (κ t) (ω t)) := by
  have h := cont_mom hκ o
  have h' := cont_mean hκ hω o
  simp only [numE, slashE, Pi.sub_apply]
  fun_prop

theorem ringTerm_continuousOn (hκ : Continuous κ) (hω : Continuous ω) (o ν : Fin 4 → Fin 4)
    {s : Set T} (hs : ∀ t ∈ s, 0 < (ringDen o (κ t) (ω t)).re) :
    ContinuousOn (fun t => ringTerm o (κ t) ν (ω t)) s := by
  have hD := (cont_den hκ hω o).continuousOn (s := s)
  have h0 : ∀ t ∈ s, ringDen o (κ t) (ω t) ≠ 0 := fun t ht h => by
    have := hs t ht
    rw [h] at this
    simp at this
  have h1 := (cont_word (H := fun j => gammaE (ν (o j))) fun j =>
    cont_num hκ hω o j).continuousOn (s := s)
  have h2 : ContinuousOn (fun t => ringWord₂ (fun j => gammaE (ν (o j)))
      fun j => numE 1 (ringMom o (κ t) j - ringMean o (κ t) (ω t))) s := by
    refine Continuous.continuousOn ?_
    unfold ringWord₂
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun τ _ => ?_
    refine cont_word (S := fun l t => Function.update (Function.update (fun j => numE 1
      (ringMom o (κ t) j - ringMean o (κ t) (ω t))) i (gammaE τ)) j (gammaE τ) l) fun l => ?_
    by_cases hl : l = j
    · subst hl
      simpa using continuous_const
    · by_cases hi : l = i
      · subst hi
        simpa [Function.update_of_ne hl] using continuous_const
      · simpa [Function.update_of_ne hl, Function.update_of_ne hi] using cont_num hκ hω o l
  unfold ringTerm
  exact ((h1.div (hD.pow 2) fun t ht => pow_ne_zero 2 (h0 t ht)).add (h2.div
    (continuousOn_const.mul hD) fun t ht => mul_ne_zero two_ne_zero (h0 t ht))).sub
      (((hD.clog fun t ht => Or.inl (hs t ht)).div_const 4).mul continuousOn_const)

theorem ringDen_zero (o : Fin 4 → Fin 4) (x : Fin 4 → ℝ) : ringDen o 0 x = 1 := by
  simp [ringDen, ringMom, ringMean, sqC]

theorem boxTerm_continuousOn (hκ : Continuous κ) (ν : Fin 4 → Fin 4) {s : Set T}
    (hs : ∀ t ∈ s, Good (κ t)) :
    ContinuousOn (fun p : T × (Fin 3 → ℝ) => boxTerm (κ p.1) ν p.2) (s ×ˢ simplex) := by
  have hω : Continuous fun p : T × (Fin 3 → ℝ) => weights p.2 :=
    continuous_pi fun j => (continuous_weights j).comp continuous_snd
  refine continuousOn_finsetSum _ fun σ _ => ContinuousOn.sub ?_ ?_
  · exact ringTerm_continuousOn (hκ.comp continuous_fst) hω _ _ fun p hp => hs p.1 hp.1 σ p.2 hp.2
  · exact ringTerm_continuousOn (κ := fun _ => 0) continuous_const hω _ _ fun p _ => by
      rw [ringDen_zero]
      exact one_pos

/-- **The parameter integral of the tensor converges absolutely.** -/
theorem Good.integrableOn {k : Fin 4 → Fin 4 → ℂ} (h : Good k) (ν : Fin 4 → Fin 4) :
    IntegrableOn (boxTerm k ν) simplex := by
  have h1 := boxTerm_continuousOn (T := Unit) (κ := fun _ => k) continuous_const ν
    (s := Set.univ) fun _ _ => h
  exact (h1.comp (Continuous.prodMk_right ()).continuousOn fun x hx =>
    ⟨Set.mem_univ _, hx⟩).integrableOn_compact isCompact_simplex

private theorem local_bound [LocallyCompactSpace T] (hκ : Continuous κ) (ν : Fin 4 → Fin 4)
    {s : Set T} (hso : IsOpen s) (hs : ∀ t ∈ s, Good (κ t)) {t₀ : T} (h₀ : t₀ ∈ s) :
    ∃ K ∈ 𝓝 t₀, K ⊆ s ∧ ∃ C : ℝ, ∀ t ∈ K, ∀ x ∈ simplex, ‖boxTerm (κ t) ν x‖ ≤ C := by
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (hso.mem_nhds h₀)
  obtain ⟨C, hC⟩ := (hKc.prod isCompact_simplex).exists_bound_of_continuousOn
    ((boxTerm_continuousOn hκ ν hs).mono (Set.prod_mono_left hKs))
  exact ⟨K, hK, hKs, C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

private theorem finite_simplex : IsFiniteMeasure (volume.restrict simplex) :=
  isFiniteMeasure_restrict.mpr isCompact_simplex.measure_lt_top.ne

/-- The tensor is continuous along a curve of momenta. -/
theorem box_continuous {κ : ℝ → Fin 4 → Fin 4 → ℂ} (hκ : Continuous κ) (hs : ∀ t, Good (κ t))
    (ν : Fin 4 → Fin 4) : Continuous fun t => box (κ t) ν := by
  have := finite_simplex
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  obtain ⟨K, hK, -, C, hC⟩ := local_bound hκ ν isOpen_univ (fun t _ => hs t) (Set.mem_univ t₀)
  refine continuousAt_of_dominated (bound := fun _ => C) (.of_forall fun t =>
    ((hs t).integrableOn ν).aestronglyMeasurable) ?_ (integrable_const C) ?_
  · filter_upwards [hK] with t ht
    exact (ae_restrict_iff' measurableSet_simplex).mpr (.of_forall fun x hx => hC t ht x hx)
  · refine (ae_restrict_iff' measurableSet_simplex).mpr (.of_forall fun x hx => ?_)
    have h := boxTerm_continuousOn hκ ν (s := Set.univ) fun t _ => hs t
    exact (h.comp_continuous (Continuous.prodMk_left x)
      fun t => ⟨Set.mem_univ t, hx⟩).continuousAt

end Cont

/-! ### Differentiability -/

section Diff

variable {z₀ : ℂ}

private theorem diff_mul {A B : ℂ → Spin} (hA : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) z₀)
    (hB : ∀ i j, DifferentiableAt ℂ (fun z => B z i j) z₀) (i j : Fin 4) :
    DifferentiableAt ℂ (fun z => (A z * B z) i j) z₀ := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun l _ => (hA i l).mul (hB l j)

theorem diff_word {H : Fin 4 → Spin} {S : Fin 4 → ℂ → Spin}
    (h : ∀ l i j, DifferentiableAt ℂ (fun z => S l z i j) z₀) :
    DifferentiableAt ℂ (fun z => ringWord H fun j => S j z) z₀ := by
  have c (l i j : Fin 4) : DifferentiableAt ℂ (fun _ : ℂ => H l i j) z₀ :=
    differentiableAt_const _
  have h8 := diff_mul (diff_mul (diff_mul (diff_mul (diff_mul (diff_mul (diff_mul (c 0) (h 0))
    (c 1)) (h 1)) (c 2)) (h 2)) (c 3)) (h 3)
  simp only [ringWord, trace, diag_apply]
  exact DifferentiableAt.fun_sum fun i _ => h8 i i

theorem diff_num (M : ℝ) {v : ℂ → Fin 4 → ℂ}
    (h : ∀ μ, DifferentiableAt ℂ (fun z => v z μ) z₀) (i j : Fin 4) :
    DifferentiableAt ℂ (fun z => numE M (v z) i j) z₀ := by
  simp only [numE, slashE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).sub
    (DifferentiableAt.fun_sum fun μ _ => (h μ).mul (differentiableAt_const _))

theorem ringTerm_differentiableAt {κ : ℂ → Fin 4 → Fin 4 → ℂ}
    (hκ : ∀ i μ, DifferentiableAt ℂ (fun z => κ z i μ) z₀) (o ν : Fin 4 → Fin 4) (x : Fin 4 → ℝ)
    (h0 : 0 < (ringDen o (κ z₀) x).re) :
    DifferentiableAt ℂ (fun z => ringTerm o (κ z) ν x) z₀ := by
  have hm (j μ : Fin 4) : DifferentiableAt ℂ (fun z => ringMom o (κ z) j μ) z₀ := by
    simp only [ringMom, Pi.neg_apply, Finset.sum_apply]
    exact (DifferentiableAt.fun_sum fun s _ => hκ (o s) μ).fun_neg
  have hM (μ : Fin 4) : DifferentiableAt ℂ (fun z => ringMean o (κ z) x μ) z₀ := by
    simp only [ringMean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun j _ => (hm j μ).const_mul _
  have hD : DifferentiableAt ℂ (fun z => ringDen o (κ z) x) z₀ := by
    simp only [ringDen, sqC]
    exact ((DifferentiableAt.fun_sum fun j _ => (DifferentiableAt.fun_sum fun μ _ =>
      (hm j μ).fun_pow 2).const_mul _).const_add 1).fun_sub
        (DifferentiableAt.fun_sum fun μ _ => (hM μ).fun_pow 2)
  have hD0 : ringDen o (κ z₀) x ≠ 0 := fun h => by
    rw [h] at h0
    simp at h0
  have hS (l : Fin 4) := diff_num 1 (v := fun z => ringMom o (κ z) l - ringMean o (κ z) x)
    fun μ => (hm l μ).fun_sub (hM μ)
  have h1 := diff_word (H := fun j => gammaE (ν (o j)))
    (S := fun l z => numE 1 (ringMom o (κ z) l - ringMean o (κ z) x)) hS
  have h2 : DifferentiableAt ℂ (fun z => ringWord₂ (fun j => gammaE (ν (o j)))
      fun j => numE 1 (ringMom o (κ z) j - ringMean o (κ z) x)) z₀ := by
    unfold ringWord₂
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun τ _ => ?_
    refine diff_word (S := fun l z => Function.update (Function.update (fun j => numE 1
      (ringMom o (κ z) j - ringMean o (κ z) x)) i (gammaE τ)) j (gammaE τ) l) fun l a b => ?_
    by_cases hl : l = j
    · subst hl
      simp
    · by_cases hi : l = i
      · subst hi
        simp [Function.update_of_ne hl]
      · simpa [Function.update_of_ne hl, Function.update_of_ne hi] using hS l a b
  unfold ringTerm
  exact ((h1.fun_div (hD.fun_pow 2) (pow_ne_zero 2 hD0)).fun_add (h2.fun_div (hD.const_mul 2)
    (mul_ne_zero two_ne_zero hD0))).fun_sub
      (((hD.clog (Or.inl h0)).div_const 4).mul_const _)

/-- **The tensor is analytic along a complex line of momenta.** -/
theorem box_analytic (A B : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ z ∈ U, Good (A + z • B)) : AnalyticOnNhd ℂ (fun z => box (A + z • B) ν) U := by
  have := finite_simplex
  have hκ : Continuous fun z : ℂ => A + z • B := by fun_prop
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated (f := fun z x =>
    boxTerm (A + z • B) ν x) hU (fun z hz => ((h z hz).integrableOn ν).aestronglyMeasurable) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_simplex).mpr (.of_forall fun x hx => ?_)
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold boxTerm
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.sub_const ?_ _
    refine ringTerm_differentiableAt (κ := fun z => A + z • B) (fun i μ => ?_) _ _ _ (h z hz σ x hx)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · intro z₀ hz₀
    obtain ⟨K, hK, -, C, hC⟩ := local_bound hκ ν hU h hz₀
    obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hK
    exact ⟨r, hr, fun _ => C, integrable_const C, fun z hz =>
      (ae_restrict_iff' measurableSet_simplex).mpr (.of_forall fun x hx => hC z (hrK hz) x hx)⟩

/-- **Continuation from the real axis.** -/
theorem eq_zero_of_real {f : ℂ → ℂ} {r : ℝ} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < r}) (h : ∀ t : ℝ, f t = 0) : f I = 0 := by
  have hconv : IsPreconnected {z : ℂ | |z.im| < r} := by
    have e : {z : ℂ | |z.im| < r} = imLm ⁻¹' Ioo (-r) r := by
      ext z
      simp [abs_lt]
    rw [e]
    exact ((convex_Ioo (-r) r).linear_preimage imLm).isPreconnected
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
    exact ht.frequently (Frequently.of_forall fun t => h t)
  exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv
    (by simpa using zero_lt_one.trans hr) hfr (by simpa using hr)

end Diff

end QED.FourLoop.InnerLight

end
