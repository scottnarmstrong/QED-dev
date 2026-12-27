/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.LimitSystemResult
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The limit theorem on an open set, and removable points

* `Observable A i₀ s₀`: the solutions of `F' = A F` near `s₀` are determined by the derivatives of
  the component `i₀` at `s₀`.
* `open_limit_local`: the limit theorem on an open set of the line, which may have several
  components, if each component contains a point where the system is observable.
* `exists_tendsto_of_observable`: a solution near `r`, but not at `r`, has a limit at `r` if the
  observed component is analytic at `r` and the system is regular and observable at `r`.
* `exists_extension`: so a solution outside a finite set extends to the points of this kind.
-/

@[expose] public section

open Set Filter Topology
namespace QED.Quadrature.LimitSystem

variable {n : ℕ}

/-- **The system `F' = A F` is observable at `s₀` through the component `i₀`**: there are rows `c k`
near `s₀` with `c k · F = (d/ds)ᵏ F i₀` for all solutions `F`, and the first `n` of them are
linearly independent at `s₀`. -/
def Observable (A : ℝ → Fin n → Fin n → ℝ) (i₀ : Fin n) (s₀ : ℝ) : Prop :=
  ∃ c : ℕ → ℝ → Fin n → ℝ, (∀ᶠ s in 𝓝 s₀, c 0 s = Pi.single i₀ 1) ∧
    (∀ k, k + 1 < n → ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s) ∧
    (∀ k < n, ∀ᶠ s in 𝓝 s₀, ContinuousAt (c k) s) ∧ LinearIndependent ℝ (fun k : Fin n => c k s₀)

/-- **The limit theorem on an open set.** The equation holds only near each point `s₁`, for `x` far
enough in the filter. Each point is joined in the set to a point where the system is observable. -/
theorem open_limit_local {X : Type*} {l : Filter X} [l.NeBot]
    {f r : X → ℝ → Fin n → ℝ} {B : X → ℝ → Fin n → Fin n → ℝ} {A : ℝ → Fin n → Fin n → ℝ}
    {i₀ : Fin n} {U : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hf : ∀ s₁ ∈ O, ∀ᶠ p : X × ℝ in l ×ˢ 𝓝 s₁,
      HasDerivAt (f p.1) (fun i => ∑ j, B p.1 p.2 i j * f p.1 p.2 j + r p.1 p.2 i) p.2)
    (hB : TendstoLocallyUniformlyOn B A l O) (hA : ContinuousOn A O)
    (hr : TendstoLocallyUniformlyOn r 0 l O)
    (hU : TendstoLocallyUniformlyOn (fun x s => f x s i₀) U l O)
    (hp : ∀ s ∈ O, ∃ s₀, uIcc s s₀ ⊆ O ∧ Observable A i₀ s₀) :
    ∃ F : ℝ → Fin n → ℝ, (∀ s ∈ O, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) ∧
      (∀ s ∈ O, F s i₀ = U s) ∧ TendstoLocallyUniformlyOn f F l O := by
  have hpt (s : ℝ) (hs : s ∈ O) : ∃ (I : Set ℝ) (G : ℝ → Fin n → ℝ), IsOpen I ∧ s ∈ I ∧
      (∀ s ∈ I, HasDerivAt G (fun i => ∑ j, A s i j * G s j) s) ∧ (∀ s ∈ I, G s i₀ = U s) ∧
      TendstoLocallyUniformlyOn f G l I := by
    obtain ⟨s₀, hsub, c, h₀, hc, -, hi⟩ := hp s hs
    have R : MatrixRows s₀ A i₀ c (fun k s j => c (k + 1) s j - ∑ i, c k s i * A s i j)
        (fun _ _ => 1) := ⟨h₀, hc, fun k _ => Eventually.of_forall fun s j => by ring⟩
    have hdet : (Matrix.of fun (k : Fin n) j => c k s₀ j).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hi)).ne_zero
    -- a larger compact interval in the set
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO _ (hsub ⟨le_rfl, inf_le_sup⟩ : s ⊓ s₀ ∈ O)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hO _ (hsub ⟨inf_le_sup, le_rfl⟩ : s ⊔ s₀ ∈ O)
    obtain ⟨a, ha⟩ : ∃ a, a = s ⊓ s₀ - ε / 2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = s ⊔ s₀ + δ / 2 := ⟨_, rfl⟩
    have h3 : Icc a b ⊆ O := fun x hx => by
      rcases lt_or_ge x (s ⊓ s₀) with h | h
      · refine h1 ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hx.1]
      · rcases le_or_gt x (s ⊔ s₀) with h' | h'
        · exact hsub ⟨h, h'⟩
        · refine h2 ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hx.2]
    have h4 : Ioo a b ⊆ O := Ioo_subset_Icc_self.trans h3
    have h5 : ∀ᶠ x in l, ∀ s ∈ Icc a b,
        HasDerivAt (f x) (fun i => ∑ j, B x s i j * f x s j + r x s i) s := by
      refine (isCompact_Icc (a := a) (b := b)).induction_on (p := fun t => ∀ᶠ x in l, ∀ s ∈ t,
        HasDerivAt (f x) (fun i => ∑ j, B x s i j * f x s j + r x s i) s) (by simp)
        (fun t t' ht h => h.mono fun x hx s hs => hx s (ht hs))
        (fun t t' h h' => (h.and h').mono fun x hx s hs => hs.elim (hx.1 s) (hx.2 s))
        fun s hs => ?_
      obtain ⟨P, hP, T, hT, e⟩ := Filter.eventually_prod_iff.1 (hf s (h3 hs))
      exact ⟨{y | T y}, mem_nhdsWithin_of_mem_nhds hT, hP.mono fun x hx y hy => e hx hy⟩
    have m1 : s ⊓ s₀ ≤ s ∧ s ⊓ s₀ ≤ s₀ := ⟨inf_le_left, inf_le_right⟩
    have m2 : s ≤ s ⊔ s₀ ∧ s₀ ≤ s ⊔ s₀ := ⟨le_sup_left, le_sup_right⟩
    obtain ⟨G, h⟩ := matrix_exists_limit (p := l) isOpen_Ioo ordConnected_Ioo
      (s₀ := s₀) ⟨by linarith [m1.2], by linarith [m2.2]⟩ (hA.mono h4) R hdet
      (h5.mono fun x hx t ht => hx t (Ioo_subset_Icc_self ht)) (hB.mono h4) (hr.mono h4)
      (hU.mono h4)
    exact ⟨_, G, isOpen_Ioo, ⟨by linarith [m1.1], by linarith [m2.1]⟩, h⟩
  have hlim {I : Set ℝ} {G : ℝ → Fin n → ℝ} (h : TendstoLocallyUniformlyOn f G l I) :
      EqOn G (fun s => limUnder l fun x => f x s) I :=
    fun s hs => (h.tendsto_at hs).limUnder_eq.symm
  refine ⟨fun s => limUnder l fun x => f x s, fun s hs => ?_, fun s hs => ?_, fun u hu s hs => ?_⟩
  · obtain ⟨I, G, hI, hsI, g1, -, g3⟩ := hpt s hs
    have h1 := g1 s hsI
    simp only [hlim g3 hsI] at h1
    exact h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hsI) (hlim g3).symm)
  · obtain ⟨I, G, -, hsI, -, g2, g3⟩ := hpt s hs
    exact (congrFun (hlim g3 hsI) i₀).symm.trans (g2 s hsI)
  · obtain ⟨I, G, hI, hsI, -, -, g3⟩ := hpt s hs
    obtain ⟨t, ht, h⟩ := (g3.congr_right (hlim g3)) u hu s hsI
    exact ⟨t, mem_nhdsWithin_of_mem_nhds (by rwa [hI.nhdsWithin_eq hsI] at ht), h⟩

/-- The rows give the derivatives of the observed component. -/
theorem rows_apply {A : ℝ → Fin n → Fin n → ℝ} {i₀ : Fin n} {r : ℝ}
    {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ} {c : ℕ → ℝ → Fin n → ℝ}
    (hF : ∀ᶠ s in 𝓝[≠] r, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ᶠ s in 𝓝[≠] r, F s i₀ = g s) (h0 : ∀ᶠ s in 𝓝 r, c 0 s = Pi.single i₀ 1)
    (hc : ∀ k, k + 1 < n → ∀ᶠ s in 𝓝 r,
      HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s) :
    ∀ k < n, ∀ᶠ s in 𝓝[≠] r, ∑ j, c k s j * F s j = iteratedDeriv k g s := by
  intro k
  induction k with
  | zero =>
    intro _
    filter_upwards [hg, nhdsWithin_le_nhds h0] with s h1 h2
    rw [h2, iteratedDeriv_zero, ← h1]
    simp [Pi.single_apply]
  | succ k ih =>
    intro hk
    filter_upwards [eventually_eventually_nhdsWithin.2 (ih (by omega)), hF,
      nhdsWithin_le_nhds (hc k hk), self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h5 : ∀ᶠ t in 𝓝 s, ∑ j, c k t j * F t j = iteratedDeriv k g t := by
      rwa [isOpen_compl_singleton.nhdsWithin_eq h4] at h1
    have h6 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_pi.1 h3 j).mul (hasDerivAt_pi.1 h2 j)
    rw [iteratedDeriv_succ, ← Filter.EventuallyEq.deriv_eq h5]
    refine Eq.trans ?_ (h6.deriv.symm : _ = deriv (fun x => ∑ j, c k x j * F x j) s)
    simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => c k s i * A s i j * F s j)]
    simp only [mul_assoc]
    ring

/-- **A removable point.** A solution near `r`, but not at `r`, has a limit at `r` if the observed
component is analytic at `r` and the system is observable at `r`. -/
theorem exists_tendsto_of_observable {A : ℝ → Fin n → Fin n → ℝ} {i₀ : Fin n} {r : ℝ}
    {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ}
    (hF : ∀ᶠ s in 𝓝[≠] r, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ᶠ s in 𝓝[≠] r, F s i₀ = g s) (ha : AnalyticAt ℝ g r) (ho : Observable A i₀ r) :
    ∃ v, Tendsto F (𝓝[≠] r) (𝓝 v) := by
  obtain ⟨c, h0, hc, hcont, hi⟩ := ho
  have key := rows_apply hF hg h0 hc
  -- the rows are a continuous matrix, invertible at `r`
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => Matrix.of fun k j => c k s j
  have hM : ContinuousAt M r := continuousAt_pi.2 fun k => (hcont k k.2).self_of_nhds
  have hdet : (M r).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hi)).ne_zero
  have hD : ContinuousAt (fun s => (M s).det) r :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hM
  let γ : ℝ → Fin n → ℝ := fun s k => iteratedDeriv k g s
  have hγ : ContinuousAt γ r := continuousAt_pi.2 fun k => by
    simp only [γ, iteratedDeriv_eq_iterate]
    exact (AnalyticAt.iterated_deriv ha k).continuousAt
  have hI : ContinuousAt (fun s => (M s)⁻¹.mulVec (γ s)) r := by
    have h1 : ContinuousAt (fun s => (M s)⁻¹) r := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hD.inv₀ hdet).smul
        ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hM)
    exact Continuous.continuousAt (f := fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      p.1.mulVec p.2) (by fun_prop) |>.comp (h1.prodMk hγ)
  refine ⟨_, (hI.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [(eventually_all (ι := Fin n)).2 fun k => key k k.2,
    nhdsWithin_le_nhds (hD.eventually_ne hdet)] with s h1 h2
  have h3 : γ s = (M s).mulVec (F s) := funext fun k => (h1 k).symm
  rw [h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h2),
    Matrix.one_mulVec]

/-- Near a point of an open set, the points of a finite set are left out by leaving out the point
itself. -/
theorem eventually_sdiff {O : Set ℝ} (hO : IsOpen O) (S : Finset ℝ) {r : ℝ} (hr : r ∈ O) :
    ∀ᶠ s in 𝓝[≠] r, s ∈ O \ (S : Set ℝ) := by
  have h1 : ((S : Set ℝ) \ {r})ᶜ ∈ 𝓝 r :=
    (S.finite_toSet.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hr), nhdsWithin_le_nhds h1,
    self_mem_nhdsWithin] with s h2 h3 h4
  exact ⟨h2, fun h5 => h3 ⟨h5, h4⟩⟩

/-- **The extension to removable points.** Let `F` solve the system on the open set `O` without the
finite set `S`, with the observed component `g`, which is analytic on `O`. If the matrix is
continuous on `O` without `S'` and `F` has a limit at each point of `S` that is not in `S'`, there
is a solution on `O` without `S'` which agrees with `F` outside `S`. -/
theorem exists_extension_of_tendsto {A : ℝ → Fin n → Fin n → ℝ} {i₀ : Fin n} {O : Set ℝ}
    (hO : IsOpen O) {S S' : Finset ℝ} (hA : ContinuousOn A (O \ S')) {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ}
    (hF : ∀ s ∈ O \ (S : Set ℝ), HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ s ∈ O \ (S : Set ℝ), F s i₀ = g s) (ha : AnalyticOnNhd ℝ g O)
    (hv : ∀ r, r ∈ S ∧ r ∈ O ∧ r ∉ S' → ∃ v, Tendsto F (𝓝[≠] r) (𝓝 v)) :
    ∃ G : ℝ → Fin n → ℝ, (∀ s ∈ O \ (S' : Set ℝ),
      HasDerivAt G (fun i => ∑ j, A s i j * G s j) s ∧ G s i₀ = g s) ∧
      ∀ s ∈ O \ (S : Set ℝ), G s = F s := by
  classical
  have near (r : ℝ) (hr : r ∈ O) := eventually_sdiff hO S hr
  let G : ℝ → Fin n → ℝ := fun s => if h : s ∈ S ∧ s ∈ O ∧ s ∉ S' then (hv s h).choose else F s
  have hGF : ∀ s ∈ O \ (S : Set ℝ), G s = F s := fun s hs => dite_eq_right fun h => hs.2 h.1
  refine ⟨G, fun s hs => ?_, hGF⟩
  have e1 : G =ᶠ[𝓝[≠] s] F := (near s hs.1).mono hGF
  by_cases h : s ∈ S
  · have h1 : Tendsto G (𝓝[≠] s) (𝓝 (G s)) := by
      have h2 : G s = (hv s ⟨h, hs.1, hs.2⟩).choose := dite_eq_left ⟨h, hs.1, hs.2⟩
      rw [h2]
      exact (hv s ⟨h, hs.1, hs.2⟩).choose_spec.congr' e1.symm
    have h3 : ContinuousAt G s := continuousAt_iff_punctured_nhds.2 h1
    have hAs : ContinuousAt A s :=
      hA.continuousAt ((hO.sdiff S'.finite_toSet.isClosed).mem_nhds hs)
    refine ⟨?_, ?_⟩
    · -- the derivative has a limit at the point
      obtain ⟨u, hu, hu'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (near s hs.1)
      have h4 : ∀ t ∈ u, t ≠ s → HasDerivAt G (fun i => ∑ j, A t i j * G t j) t := by
        intro t ht ht'
        have h5 := hu' ⟨ht, ht'⟩
        rw [hGF t h5]
        exact (hF t h5).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          ((hO.sdiff S.finite_toSet.isClosed).mem_nhds h5) hGF)
      have h6 : ContinuousAt (fun t i => ∑ j, A t i j * G t j) s :=
        continuousAt_pi.2 fun i => tendsto_finsetSum _ fun j _ =>
          (continuousAt_pi.1 (continuousAt_pi.1 hAs i) j).mul (continuousAt_pi.1 h3 j)
      have h7 : Tendsto (deriv G) (𝓝[≠] s) (𝓝 fun i => ∑ j, A s i j * G s j) := by
        refine (h6.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds hu, self_mem_nhdsWithin] with t h7 h8
        exact (h4 t h7 h8).deriv.symm
      have h8 : DifferentiableOn ℝ G (u \ {s}) := fun t ht =>
        (h4 t ht.1 ht.2).differentiableAt.differentiableWithinAt
      have h9 : u \ {s} ∈ 𝓝[≠] s := sdiff_mem_nhdsWithin_compl hu _
      have hr := hasDerivWithinAt_Ici_of_tendsto_deriv h8 h3.continuousWithinAt
        (nhdsWithin_mono _ (fun t (ht : s < t) => ht.ne') h9)
        (h7.mono_left (nhdsWithin_mono _ fun t (ht : s < t) => ht.ne'))
      have hl := hasDerivWithinAt_Iic_of_tendsto_deriv h8 h3.continuousWithinAt
        (nhdsWithin_mono _ (fun t (ht : t < s) => ht.ne) h9)
        (h7.mono_left (nhdsWithin_mono _ fun t (ht : t < s) => ht.ne))
      simpa using hl.union hr
    · exact tendsto_nhds_unique ((continuousAt_pi.1 h3 i₀).tendsto.mono_left nhdsWithin_le_nhds)
        (((ha s hs.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (((near s hs.1).mono fun t ht => by
            simp only [hGF t ht, hg t ht])))
  · have h1 : s ∈ O \ (S : Set ℝ) := ⟨hs.1, h⟩
    have h2 : G =ᶠ[𝓝 s] F := Filter.eventuallyEq_of_mem
      ((hO.sdiff S.finite_toSet.isClosed).mem_nhds h1) hGF
    refine ⟨?_, by rw [hGF s h1, hg s h1]⟩
    rw [hGF s h1]
    exact (hF s h1).congr_of_eventuallyEq h2

/-- **The extension to removable points**, if the system is observable at these points. -/
theorem exists_extension {A : ℝ → Fin n → Fin n → ℝ} {i₀ : Fin n} {O : Set ℝ} (hO : IsOpen O)
    {S S' : Finset ℝ} (hA : ContinuousOn A (O \ S')) {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ}
    (hF : ∀ s ∈ O \ (S : Set ℝ), HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ s ∈ O \ (S : Set ℝ), F s i₀ = g s) (ha : AnalyticOnNhd ℝ g O)
    (ho : ∀ s ∈ S, s ∈ O → s ∉ S' → Observable A i₀ s) :
    ∃ G : ℝ → Fin n → ℝ, (∀ s ∈ O \ (S' : Set ℝ),
      HasDerivAt G (fun i => ∑ j, A s i j * G s j) s ∧ G s i₀ = g s) ∧
      ∀ s ∈ O \ (S : Set ℝ), G s = F s :=
  exists_extension_of_tendsto hO hA hF hg ha fun r h =>
    exists_tendsto_of_observable ((eventually_sdiff hO S h.2.1).mono hF)
      ((eventually_sdiff hO S h.2.1).mono hg) (ha r h.2.1) (ho r h.1 h.2.1 h.2.2)

end QED.Quadrature.LimitSystem
end
