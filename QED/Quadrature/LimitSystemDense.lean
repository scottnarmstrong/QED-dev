/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.LimitSystemOpen
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Systems with an analytic matrix: one observable point in each interval

Let the matrix `A` of the system `F' = A F` be analytic on an open set `O` of the line.

* `eventually_observable`: if a point `s` is joined in `O` to a point where the system is
  observable, the system is observable at all points near `s`, except possibly at `s` itself. The
  reason is that the determinant of the rows is analytic.
* `exists_tendsto_of_analytic`: a solution near `r`, but not at `r`, whose observed component is
  analytic at `r` has a limit at `r`. The system need not be observable at `r`: the solution is
  meromorphic at `r`, and it is bounded because it solves a regular system on both sides.
* `exists_extension_of_analytic`: so a solution outside a finite set extends to all points where the
  matrix is analytic.
-/

@[expose] public section

open Set Filter Topology
namespace QED.Quadrature.LimitSystem

variable {n : ℕ} {A : ℝ → Fin n → Fin n → ℝ} {i₀ : Fin n}

/-- The rows of the derivatives of the component `i₀`. -/
noncomputable def obsRow (A : ℝ → Fin n → Fin n → ℝ) (i₀ : Fin n) : ℕ → ℝ → Fin n → ℝ
  | 0 => fun _ => Pi.single i₀ 1
  | k + 1 => fun s j => deriv (fun t => obsRow A i₀ k t j) s + ∑ i, obsRow A i₀ k s i * A s i j

/-- The determinant of the first `n` rows. -/
noncomputable def obsDet (A : ℝ → Fin n → Fin n → ℝ) (i₀ : Fin n) (s : ℝ) : ℝ :=
  (Matrix.of fun (k : Fin n) j => obsRow A i₀ k s j).det

theorem obsRow_analytic {s : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) s) (k : ℕ)
    (j : Fin n) : AnalyticAt ℝ (fun t => obsRow A i₀ k t j) s := by
  induction k generalizing j with
  | zero => exact analyticAt_const
  | succ k ih =>
    exact (ih j).deriv.add (Finset.analyticAt_fun_sum _ fun i _ => (ih i).mul (hA i j))

theorem obsDet_analytic {s : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) s) :
    AnalyticAt ℝ (obsDet A i₀) s := by
  have h : obsDet A i₀ = fun t => ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) * ∏ i, obsRow A i₀ (σ i : ℕ) t i := by
    funext t
    rw [obsDet, Matrix.det_apply']
    rfl
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => obsRow_analytic hA _ _)

theorem eventually_analytic {s : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) s) :
    ∀ᶠ t in 𝓝 s, ∀ i j, AnalyticAt ℝ (fun t => A t i j) t :=
  eventually_all.2 fun i => eventually_all.2 fun j => (hA i j).eventually_analyticAt

theorem obsRow_hasDerivAt {s : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) s) (k : ℕ) :
    HasDerivAt (obsRow A i₀ k)
      (fun j => obsRow A i₀ (k + 1) s j - ∑ i, obsRow A i₀ k s i * A s i j) s :=
  hasDerivAt_pi.2 fun j => by
    have h := (obsRow_analytic (i₀ := i₀) hA k j).differentiableAt.hasDerivAt
    simpa [obsRow] using h

/-- The system is observable where the determinant is not zero. -/
theorem observable_of_det {s : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) s)
    (h : obsDet A i₀ s ≠ 0) : Observable A i₀ s :=
  ⟨obsRow A i₀, Eventually.of_forall fun _ => rfl,
    fun k _ => (eventually_analytic hA).mono fun _ ht => obsRow_hasDerivAt ht k,
    fun k _ => (eventually_analytic hA).mono fun _ ht =>
      continuousAt_pi.2 fun j => (obsRow_analytic ht k j).continuousAt,
    Matrix.linearIndependent_rows_of_det_ne_zero h⟩

theorem Observable.det_ne_zero {s : ℝ} (h : Observable A i₀ s) : obsDet A i₀ s ≠ 0 := by
  obtain ⟨c, h0, hc, -, hi⟩ := h
  have key : ∀ k < n, ∀ᶠ t in 𝓝 s, c k t = obsRow A i₀ k t := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hk
      filter_upwards [eventually_eventually_nhds.2 (ih (by omega)), hc k hk] with t h1 h2
      funext j
      have h3 := (hasDerivAt_pi.1 h2 j).deriv
      have h4 : (fun u => c k u j) =ᶠ[𝓝 t] fun u => obsRow A i₀ k u j :=
        h1.mono fun u hu => congrFun hu j
      rw [h4.deriv_eq] at h3
      change _ = deriv (fun u => obsRow A i₀ k u j) t + ∑ i, obsRow A i₀ k t i * A t i j
      rw [h3, ← h1.self_of_nhds]
      ring
  have h1 : (fun k : Fin n => c k s) = fun k : Fin n => obsRow A i₀ k s :=
    funext fun k => (key k k.2).self_of_nhds
  rw [h1] at hi
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hi)).ne_zero

/-- **One observable point is enough**: the system is observable at all points near `s` other than
`s`, if `s` is joined in the domain of the matrix to a point where it is observable. -/
theorem eventually_observable {O : Set ℝ} (hA : ∀ i j, AnalyticOnNhd ℝ (fun t => A t i j) O)
    {s s₀ : ℝ} (hs : uIcc s s₀ ⊆ O) (h : Observable A i₀ s₀) :
    ∀ᶠ t in 𝓝[≠] s, obsDet A i₀ t ≠ 0 := by
  by_contra hcon
  have h1 : ∃ᶠ t in 𝓝[≠] s, obsDet A i₀ t = 0 := hcon
  have h2 : AnalyticOnNhd ℝ (obsDet A i₀) (uIcc s s₀) := fun t ht =>
    obsDet_analytic fun i j => hA i j t (hs ht)
  exact h.det_ne_zero (h2.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_uIcc
    left_mem_uIcc h1 right_mem_uIcc)

/-- A solution of a regular system is bounded on both sides of a point. -/
theorem exists_bound_punctured {r : ℝ} {F : ℝ → Fin n → ℝ} (hA : ContinuousAt A r)
    (hF : ∀ᶠ s in 𝓝[≠] r, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) :
    ∃ C, ∀ᶠ s in 𝓝[≠] r, ‖F s‖ ≤ C := by
  have h1 : ∀ᶠ s in 𝓝 r, ‖A s‖ < ‖A r‖ + 1 := hA.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (eventually_nhdsWithin_iff.1 hF))
  obtain ⟨K, hK⟩ : ∃ K, K = n * (‖A r‖ + 1) + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; have := norm_nonneg (A r); nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ∀ s ∈ Metric.ball r ε, ‖(fun i => ∑ j, A s i j * F s j)‖ ≤ K * ‖F s‖ + 0 := by
    intro s hs
    have h2 := (h s hs).1.le
    rw [add_zero]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖∑ j, A s i j * F s j‖ ≤ ∑ _j : Fin n, (‖A r‖ + 1) * ‖F s‖ := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (((norm_le_pi_norm (A s i) j).trans (norm_le_pi_norm (A s) i)).trans h2)
            (norm_le_pi_norm _ j) (norm_nonneg _) (by positivity)
      _ = n * (‖A r‖ + 1) * ‖F s‖ := by simp [mul_assoc]
      _ ≤ K * ‖F s‖ := by
          rw [hK]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hstep (u s : ℝ) (hu : ∀ t ∈ uIcc u s, t ∈ Metric.ball r ε ∧ t ≠ r) (hus : |s - u| ≤ ε) :
      ‖F s‖ ≤ ‖F u‖ * Real.exp (K * ε) := by
    have h3 := gronwall_both (a := min u s) (b := max u s) (s₀ := u) (g := F)
      (g' := fun s i => ∑ j, A s i j * F s j) hK1 le_rfl ⟨min_le_left _ _, le_max_left _ _⟩
      (fun t ht => ((h t (hu t ht).1).2 (hu t ht).2).hasDerivWithinAt)
      (fun t ht => hb t (hu t ht).1) s ⟨min_le_right _ _, le_max_right _ _⟩
    rw [add_zero] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rwa [max_sub_min_eq_abs]
  refine ⟨max (‖F (r - ε / 2)‖) (‖F (r + ε / 2)‖) * Real.exp (K * ε), ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show r - ε / 2 < r by linarith)
    (show r < r + ε / 2 by linarith)), self_mem_nhdsWithin] with s hs hne
  rcases lt_or_gt_of_ne (show s ≠ r from hne) with hlt | hlt
  · refine (hstep (r - ε / 2) s (fun t ht => ?_) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [uIcc_of_le hs.1.le] at ht
      refine ⟨?_, by linarith [ht.2] |> fun h : t < r => h.ne⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  · refine (hstep (r + ε / 2) s (fun t ht => ?_) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · rw [uIcc_of_ge hs.2.le] at ht
      refine ⟨?_, by linarith [ht.1] |> fun h : r < t => h.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]

/-- **A removable point of an analytic system.** A solution near `r`, but not at `r`, has a limit at
`r` if the observed component and the matrix are analytic at `r`, and the system is observable near
`r`; it need not be observable at `r`. -/
theorem exists_tendsto_of_analytic {r : ℝ} {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) r)
    (hF : ∀ᶠ s in 𝓝[≠] r, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ᶠ s in 𝓝[≠] r, F s i₀ = g s) (ha : AnalyticAt ℝ g r)
    (hd : ∀ᶠ s in 𝓝[≠] r, obsDet A i₀ s ≠ 0) : ∃ v, Tendsto F (𝓝[≠] r) (𝓝 v) := by
  obtain ⟨C, hC⟩ := exists_bound_punctured
    (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hA i j).continuousAt) hF
  have key := rows_apply (c := obsRow A i₀) hF hg (Eventually.of_forall fun _ => rfl)
    fun k _ => (eventually_analytic hA).mono fun _ ht => obsRow_hasDerivAt ht k
  -- each component is a quotient of analytic functions
  let N : Fin n → ℝ → ℝ := fun i s => (Matrix.of fun (k : Fin n) j =>
    if j = i then iteratedDeriv k g s else obsRow A i₀ k s j).det
  have hN (i : Fin n) : AnalyticAt ℝ (N i) r := by
    have h : N i = fun t => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ j,
        (if j = i then iteratedDeriv (σ j : ℕ) g t else obsRow A i₀ (σ j : ℕ) t j) := by
      funext t
      simp only [N]
      rw [Matrix.det_apply']
      rfl
    rw [h]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun j _ => ?_)
    by_cases hj : j = i
    · simp only [ite_eq_left hj, iteratedDeriv_eq_iterate]
      exact ha.iterated_deriv _
    · simp only [ite_eq_right hj]
      exact obsRow_analytic hA _ _
  have hq (i : Fin n) : ∀ᶠ s in 𝓝[≠] r, N i s / obsDet A i₀ s = F s i := by
    filter_upwards [(eventually_all (ι := Fin n)).2 fun k => key k k.2, hd] with s h1 h2
    have h3 : N i s = F s i * obsDet A i₀ s := by
      have h4 : Matrix.cramer (Matrix.of fun (k : Fin n) j => obsRow A i₀ k s j)
          ((Matrix.of fun (k : Fin n) j => obsRow A i₀ k s j).mulVec (F s)) =
          (Matrix.of fun (k : Fin n) j => obsRow A i₀ k s j).det • F s := by
        rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      have h5 := congrFun h4 i
      rw [Matrix.cramer_apply] at h5
      rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h5
      rw [obsDet, ← h5]
      simp only [N]
      congr 1
      ext k j
      rw [Matrix.updateCol_apply]
      simp only [Matrix.of_apply]
      split_ifs with hj
      · rw [← h1 k]; rfl
      · rfl
    rw [h3, mul_div_cancel_right₀ _ h2]
  have hlim (i : Fin n) : ∃ v, Tendsto (fun s => F s i) (𝓝[≠] r) (𝓝 v) := by
    have hm : MeromorphicAt (fun s => N i s / obsDet A i₀ s) r :=
      (hN i).meromorphicAt.div (obsDet_analytic hA).meromorphicAt
    have ho : 0 ≤ meromorphicOrderAt (fun s => N i s / obsDet A i₀ s) r := by
      by_contra hneg
      have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 hneg)
      have h2 := (tendsto_norm_atTop_iff_cobounded.2 h1).eventually_gt_atTop C
      obtain ⟨s, h3, h4, h5⟩ := (h2.and ((hq i).and hC)).exists
      rw [h4] at h3
      exact absurd ((norm_le_pi_norm (F s) i).trans h5) (not_le.2 h3)
    obtain ⟨v, hv⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho
    exact ⟨v, hv.congr' (hq i)⟩
  choose v hv using hlim
  exact ⟨v, tendsto_pi_nhds.2 hv⟩

/-- **The extension for an analytic matrix.** Let `F` solve the system on the open set `O` without
the finite set `S`, with the observed component `g`, which is analytic on `O`. If the matrix is
analytic on `O` without `S'`, and each point of this set is joined in it to a point where the system
is observable, there is a solution on `O` without `S'` which agrees with `F` outside `S`. -/
theorem exists_extension_of_analytic {O : Set ℝ} (hO : IsOpen O) {S S' : Finset ℝ}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun t => A t i j) (O \ S')) {F : ℝ → Fin n → ℝ} {g : ℝ → ℝ}
    (hF : ∀ s ∈ O \ (S : Set ℝ), HasDerivAt F (fun i => ∑ j, A s i j * F s j) s)
    (hg : ∀ s ∈ O \ (S : Set ℝ), F s i₀ = g s) (ha : AnalyticOnNhd ℝ g O)
    (ho : ∀ s ∈ O \ (S' : Set ℝ), ∃ s₀, uIcc s s₀ ⊆ O \ (S' : Set ℝ) ∧ Observable A i₀ s₀) :
    ∃ G : ℝ → Fin n → ℝ, (∀ s ∈ O \ (S' : Set ℝ),
      HasDerivAt G (fun i => ∑ j, A s i j * G s j) s ∧ G s i₀ = g s) ∧
      ∀ s ∈ O \ (S : Set ℝ), G s = F s := by
  have hAc : ContinuousOn A (O \ S') := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (hA i j).continuousOn
  refine exists_extension_of_tendsto hO hAc hF hg ha fun r h => ?_
  obtain ⟨s₀, h1, h2⟩ := ho r h.2
  exact exists_tendsto_of_analytic (fun i j => hA i j r h.2)
    ((eventually_sdiff hO S h.2.1).mono hF) ((eventually_sdiff hO S h.2.1).mono hg) (ha r h.2.1)
    (eventually_observable hA h1 h2)

/-- **Observable points in smaller intervals.** If each point of `O` is joined in `O` to a point
where the system is observable, the same holds for `O` without a finite set. -/
theorem exists_observable_sdiff {O : Set ℝ} (hO : IsOpen O) (S : Finset ℝ)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun t => A t i j) O)
    (ho : ∀ s ∈ O, ∃ s₀, uIcc s s₀ ⊆ O ∧ Observable A i₀ s₀) {s : ℝ}
    (hs : s ∈ O \ (S : Set ℝ)) :
    ∃ s₀, uIcc s s₀ ⊆ O \ (S : Set ℝ) ∧ Observable A i₀ s₀ := by
  obtain ⟨s₁, h1, h2⟩ := ho s hs.1
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (hO.sdiff S.finite_toSet.isClosed) s hs
  obtain ⟨t, h4, h5⟩ := ((eventually_observable hA h1 h2).and
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds s hε))).exists
  refine ⟨t, fun u hu => h3 ?_, observable_of_det (fun i j => hA i j t (h3 h5).1) h4⟩
  exact (convex_ball s ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) h5 hu

end QED.Quadrature.LimitSystem
end
