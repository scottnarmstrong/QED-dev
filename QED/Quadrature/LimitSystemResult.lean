/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.LimitSystem
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The limit theorem for linear systems

* `exists_limit`: the family `F n` of `LimitSystem` converges locally uniformly to a solution of
  the limit system.
* `solution_unique`: a solution of the limit system is determined by its observation.
* `matrix_exists_limit`, `matrix_solution_unique`: the same in coordinates. The observation is one
  component, and the condition at the point `s₀` is that one determinant is not zero.
* `halfline_limit`: the limit theorem on `(0, ∞)` with linearly independent rows.
* `halfline_limit_local`: the same if the equation holds only locally uniformly in `s > 0`.
* `remainder_tendsto`: a finite sum of products `ρ i * J i` tends to zero locally uniformly if
  `ρ i = O(ε ^ (e i + 1))` and `J i = O(ε ^ (-e i))` with a parameter `ε → 0`.
* `tendsto_of_continuousAt`: a jointly continuous function of a parameter and of `s` converges
  locally uniformly in `s`.
-/

@[expose] public section

open Set Filter Topology
namespace QED.Quadrature.LimitSystem

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  {p : Filter ι} {a b s₀ : ℝ} {I : Set ℝ} {A : ℝ → E →L[ℝ] E} {m : ℕ}
  {o : ℝ → E →L[ℝ] ℝ}
  {c d : ℕ → ℝ → E →L[ℝ] ℝ} {q : ℕ → ℝ → ℝ} {An : ι → ℝ → E →L[ℝ] E} {r F : ι → ℝ → E}
  {U : ℝ → ℝ}

/-- A compact interval in `I` around two points. -/
theorem exists_interval (hI : IsOpen I) (hIc : I.OrdConnected) {x : ℝ} (hx : x ∈ I)
    (hs₀ : s₀ ∈ I) : ∃ a b, a < b ∧ s₀ ∈ Ioo a b ∧ Icc a b ⊆ I ∧ Icc a b ∈ 𝓝 x := by
  have h₁ : min x s₀ ∈ I := by rcases min_choice x s₀ with h | h <;> rw [h] <;> assumption
  have h₂ : max x s₀ ∈ I := by rcases max_choice x s₀ with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI _ h₁
  obtain ⟨δ, hδ, hb'⟩ := Metric.isOpen_iff.1 hI _ h₂
  have ha : min x s₀ - ε / 2 ∈ I := hb (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith)
  have hb : max x s₀ + δ / 2 ∈ I := hb' (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have l₁ := min_le_left x s₀
  have l₂ := min_le_right x s₀
  have l₃ := le_max_left x s₀
  have l₄ := le_max_right x s₀
  exact ⟨_, _, by linarith, ⟨by linarith, by linarith⟩, hIc.out ha hb,
    Icc_mem_nhds (by linarith) (by linarith)⟩

theorem locally_of_small (hI : IsOpen I) (hIc : I.OrdConnected) (hs₀ : s₀ ∈ I) {h : ι → ℝ → G}
    {h₀ : ℝ → G} (H : ∀ a b, a < b → s₀ ∈ Ioo a b → Icc a b ⊆ I →
      Small p (Icc a b) fun n s => h n s - h₀ s) : TendstoLocallyUniformlyOn h h₀ p I := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨a, b, hab, hs, hJ, hn⟩ := exists_interval hI hIc hx hs₀
  refine ⟨Icc a b, mem_nhdsWithin_of_mem_nhds hn, ?_⟩
  filter_upwards [H a b hab hs hJ (ε / 2) (by positivity)] with n hn y hy
  rw [dist_comm, dist_eq_norm]
  linarith [hn y hy]

/-- **The limit theorem.** Approximate solutions of linear systems converge locally uniformly to a
solution of the limit system, if the observation converges and the rows separate points at `s₀`. -/
theorem exists_limit [FiniteDimensional ℝ E] [NeBot p] (hI : IsOpen I) (hIc : I.OrdConnected)
    (hs₀ : s₀ ∈ I) (hA : ContinuousOn A I) (ho : ContinuousOn o I)
    (R : Rows s₀ A m o c d q)
    (hsep : ∀ x : E, (∀ k < m, c k s₀ x = 0) → x = 0) (H : Approximates p I A o An r F U) :
    ∃ f : ℝ → E, TendstoLocallyUniformlyOn F f p I ∧
      (∀ s ∈ I, HasDerivAt f (A s (f s)) s) ∧ ∀ s ∈ I, o s (f s) = U s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hFc : ∀ᶠ n in p, ContinuousOn (F n) I := H.solves.mono fun n hn s hs =>
    (hn s hs).continuousAt.continuousWithinAt
  have hU : ContinuousOn U I := H.observed.continuousOn
    (hFc.mono fun n hn => ho.clm_apply hn).frequently
  have hlim : ∀ s ∈ I, ∃ y, Tendsto (fun n => F n s) p (𝓝 y) := by
    intro s hs
    obtain ⟨a, b, hab, h₀, hJ, hn⟩ := exists_interval hI hIc hs hs₀
    exact cauchy_map_iff_exists_tendsto.1
      ((uniformCauchy h₀ hJ hA R hsep hU H).cauchy_map (mem_of_mem_nhds hn))
  classical
  let f : ℝ → E := fun s => if h : s ∈ I then (hlim s h).choose else 0
  have hf : ∀ s ∈ I, Tendsto (fun n => F n s) p (𝓝 (f s)) := by
    intro s hs
    simp only [f, dite_eq_left hs]
    exact (hlim s hs).choose_spec
  have hsmall : ∀ a b, a < b → s₀ ∈ Ioo a b → Icc a b ⊆ I →
      Small p (Icc a b) fun n s => F n s - f s := by
    intro a b hab h₀ hJ ε hε
    have h₁ := (uniformCauchy h₀ hJ hA R hsep hU H).tendstoUniformlyOn_of_tendsto
      fun s hs => hf s (hJ hs)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h₁ ε hε] with n hn s hs
    rw [← dist_eq_norm, dist_comm]
    exact (hn s hs).le
  have hFf : TendstoLocallyUniformlyOn F f p I := locally_of_small hI hIc hs₀ hsmall
  have hfc : ContinuousOn f I := hFf.continuousOn hFc.frequently
  refine ⟨f, hFf, fun s hs => ?_, fun s hs => ?_⟩
  · refine hasDerivAt_of_tendstoLocallyUniformlyOn (f' := fun n s => An n s (F n s) + r n s)
      (g' := fun s => A s (f s)) hI ?_ H.solves hf hs
    refine locally_of_small hI hIc hs₀ fun a b hab h₀ hJ => ?_
    have h₁ := hsmall a b hab h₀ hJ
    have h₂ := small_of_locally hJ H.system
    have h₃ : Small p (Icc a b) r := by simpa using small_of_locally hJ H.error
    obtain ⟨CA, hCA₁, hCA⟩ := exists_bound (hA.mono hJ)
    obtain ⟨Cf, hCf₁, hCf⟩ := exists_bound (hfc.mono hJ)
    have h₄ : Small p (Icc a b) fun n s => (An n s - A s) (F n s) := by
      refine h₂.of_le (C := Cf + 1) ?_
      filter_upwards [h₁ 1 one_pos] with n hn s hs
      rw [mul_comm]
      refine (An n s - A s).le_opNorm_of_le ?_
      have := norm_add_le (F n s - f s) (f s)
      rw [sub_add_cancel] at this
      linarith [hn s hs, hCf s hs]
    have h₅ : Small p (Icc a b) fun n s => A s (F n s - f s) :=
      h₁.of_le (C := CA) (Eventually.of_forall fun n s hs => (A s).le_of_opNorm_le (hCA s hs) _)
    have h₆ := (h₄.add h₅).add h₃
    convert h₆ using 3 with n s
    simp only [sub_apply, map_sub]
    abel
  · have h₁ : Tendsto (fun n => o s (F n s)) p (𝓝 (o s (f s))) :=
      ((o s).continuous.tendsto _).comp (hf s hs)
    exact tendsto_nhds_unique h₁ (H.observed.tendsto_at hs)

/-- **Uniqueness**: two solutions of the limit system with the same observation are equal. -/
theorem solution_unique [FiniteDimensional ℝ E] (hI : IsOpen I) (hIc : I.OrdConnected)
    (hs₀ : s₀ ∈ I) (hA : ContinuousOn A I) (R : Rows s₀ A m o c d q)
    (hsep : ∀ x : E, (∀ k < m, c k s₀ x = 0) → x = 0) {f g : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f (A s (f s)) s) (hg : ∀ s ∈ I, HasDerivAt g (A s (g s)) s)
    (h : ∀ s ∈ I, o s (f s) = o s (g s)) : EqOn f g I := by
  intro x hx
  obtain ⟨a, b, hab, h₀, hJ, hn⟩ := exists_interval hI hIc hx hs₀
  have hd : ∀ s ∈ I, HasDerivAt (fun s => f s - g s) (A s (f s - g s) + 0) s := fun s hs => by
    refine ((hf s hs).sub (hg s hs)).congr_deriv ?_
    rw [map_sub, add_zero]
  obtain ⟨B, _, hB⟩ := exists_bound (h := fun s => f s - g s) (a := a) (b := b) fun s hs =>
    (hd s (hJ hs)).continuousAt.continuousWithinAt
  have key := small_solution (p := (⊤ : Filter Unit)) (g := fun _ s => f s - g s)
    (ρ := fun _ _ => 0) h₀ hJ hA R hsep
    (Eventually.of_forall fun _ s hs => (hd s (hJ hs)).hasDerivWithinAt)
    (fun ε hε => Eventually.of_forall fun _ s _ => by rw [norm_zero]; exact hε.le)
    (Eventually.of_forall fun _ => hB)
    (fun ε hε => Eventually.of_forall fun _ s hs => by
      simp only [map_sub, h s (hJ hs), sub_self, norm_zero]
      exact hε.le)
  have h₁ : ‖f x - g x‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨_, h₂⟩ := (key ε hε).exists
    rw [zero_add]
    exact h₂ x (mem_of_mem_nhds hn)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h₁)

/-! ### Small remainders -/

/-- **The remainder of the system**: `ρ i` compensates the growth of `J i` with one power of the
parameter to spare. -/
theorem remainder_tendsto {κ : Type*} {S : Finset κ} {e : κ → ℕ} {η : ι → ℝ}
    (hη : Tendsto η p (𝓝 0)) (hη₀ : ∀ᶠ n in p, η n ≠ 0) {ρ J : κ → ι → ℝ → ℝ}
    (hρ : ∀ i ∈ S, ∀ x ∈ I, ∃ C, ∃ t ∈ 𝓝[I] x, ∀ᶠ n in p, ∀ s ∈ t,
      |ρ i n s| ≤ C * |η n| ^ (e i + 1))
    (hJ : ∀ i ∈ S, ∀ x ∈ I, ∃ C, ∃ t ∈ 𝓝[I] x, ∀ᶠ n in p, ∀ s ∈ t,
      |J i n s| ≤ C * (|η n| ^ e i)⁻¹) :
    TendstoLocallyUniformlyOn (fun n s => ∑ i ∈ S, ρ i n s * J i n s) 0 p I := by
  classical
  have one : ∀ i ∈ S, ∀ x ∈ I, ∃ C, ∃ t ∈ 𝓝[I] x, ∀ᶠ n in p, ∀ s ∈ t,
      |ρ i n s * J i n s| ≤ C * |η n| := by
    intro i hi x hx
    obtain ⟨C, t, ht, h₁⟩ := hρ i hi x hx
    obtain ⟨D, u, hu, h₂⟩ := hJ i hi x hx
    refine ⟨C * D, t ∩ u, inter_mem ht hu, ?_⟩
    filter_upwards [h₁, h₂, hη₀] with n h₁ h₂ h₃ s hs
    have h₄ : 0 < |η n| := abs_pos.2 h₃
    rw [abs_mul]
    calc _ ≤ (C * |η n| ^ (e i + 1)) * (D * (|η n| ^ e i)⁻¹) :=
          mul_le_mul (h₁ s hs.1) (h₂ s hs.2) (abs_nonneg _) ((abs_nonneg _).trans (h₁ s hs.1))
      _ = C * D * |η n| := by
        rw [pow_succ]
        field_simp
  have all : ∀ x ∈ I, ∃ C, ∃ t ∈ 𝓝[I] x, ∀ᶠ n in p, ∀ s ∈ t,
      |∑ i ∈ S, ρ i n s * J i n s| ≤ C * |η n| := by
    intro x hx
    clear hρ hJ
    induction S using Finset.induction_on with
    | empty => exact ⟨0, univ, univ_mem, Eventually.of_forall fun n s _ => by simp⟩
    | insert i S hi ih =>
      obtain ⟨C, t, ht, h₁⟩ := one i (Finset.mem_insert_self i S) x hx
      obtain ⟨D, u, hu, h₂⟩ := ih fun j hj => one j (Finset.mem_insert_of_mem hj)
      refine ⟨C + D, t ∩ u, inter_mem ht hu, ?_⟩
      filter_upwards [h₁, h₂] with n h₁ h₂ s hs
      rw [Finset.sum_insert hi, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h₁ s hs.1) (h₂ s hs.2))
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨C, t, ht, h₁⟩ := all x hx
  refine ⟨t, ht, ?_⟩
  have h₂ : Tendsto (fun n => C * |η n|) p (𝓝 0) := by
    simpa using (hη.abs).const_mul C
  filter_upwards [h₁, h₂.eventually_lt_const hε] with n h₁ h₂ s hs
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  exact (h₁ s hs).trans_lt h₂

/-- A function of a parameter and of `s`, continuous at the points `(z₀, s)` with `s ∈ I`,
converges locally uniformly in `s` if the parameter tends to `z₀`. -/
theorem tendsto_of_continuousAt {Z : Type*} [TopologicalSpace Z] {z : ι → Z} {z₀ : Z}
    (hz : Tendsto z p (𝓝 z₀)) {h : Z → ℝ → G}
    (hc : ∀ s ∈ I, ContinuousAt (fun y : Z × ℝ => h y.1 y.2) (z₀, s)) :
    TendstoLocallyUniformlyOn (fun n => h (z n)) (h z₀) p I := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have h₁ := Metric.continuousAt_iff'.1 (hc x hx) (ε / 2) (by positivity)
  rw [nhds_prod_eq, eventually_prod_iff] at h₁
  obtain ⟨P, hP, Q, hQ, h₂⟩ := h₁
  refine ⟨{s | Q s}, mem_nhdsWithin_of_mem_nhds hQ, ?_⟩
  filter_upwards [hz.eventually hP] with n hn s hs
  have h₃ := h₂ hn hs
  have h₄ := h₂ hP.self_of_nhds hs
  calc _ ≤ dist (h z₀ s) (h z₀ x) + dist (h (z n) s) (h z₀ x) := dist_triangle_right _ _ _
    _ < ε := by simp only at h₃ h₄; linarith

/-! ### Coordinates -/

section Coordinates
variable {N : ℕ}

/-- A row vector as a functional. -/
noncomputable def rowMap (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun v x : Fin N → ℝ => ∑ j, v j * x j)
      (fun v v' x => by simp [add_mul, Finset.sum_add_distrib])
      (fun t v x => by simp [Finset.mul_sum, mul_assoc])
      (fun v x x' => by simp [mul_add, Finset.sum_add_distrib])
      (fun t v x => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                       exact Finset.sum_congr rfl fun j _ => by ring))

theorem rowMap_apply (v x : Fin N → ℝ) : rowMap N v x = ∑ j, v j * x j := rfl

/-- A matrix as a map. -/
noncomputable def matrixMap (N : ℕ) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ContinuousLinearMap.pi fun i => rowMap N (M i)
      map_add' := fun M M' => by ext; simp
      map_smul' := fun t M => by ext; simp }

theorem matrixMap_apply (M : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    matrixMap N M x i = ∑ j, M i j * x j := rfl

theorem locally_pi {κ : Type*} [Fintype κ] {h : ι → ℝ → κ → G} {h₀ : ℝ → κ → G}
    (H : ∀ i, TendstoLocallyUniformlyOn (fun n s => h n s i) (fun s => h₀ s i) p I) :
    TendstoLocallyUniformlyOn h h₀ p I := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  choose t ht h₁ using fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (H i) ε hε x hx
  refine ⟨⋂ i, t i, iInter_mem.2 ht, ?_⟩
  filter_upwards [eventually_all.2 h₁] with n hn s hs
  exact (dist_pi_lt_iff hε).2 fun i => hn i s (mem_iInter.1 hs i)

/-- The rows of the condition in coordinates, near `s₀`: `w 0` is the unit vector of the observed
component `i₀`, and `w (k + 1) = q k (w k' + w k M)`, where `v k` is the derivative of `w k`. -/
structure MatrixRows (s₀ : ℝ) (M : ℝ → Fin N → Fin N → ℝ) (i₀ : Fin N)
    (w v : ℕ → ℝ → Fin N → ℝ) (q : ℕ → ℝ → ℝ) : Prop where
  first : ∀ᶠ s in 𝓝 s₀, w 0 s = Pi.single i₀ 1
  deriv : ∀ k, k + 1 < N → ∀ᶠ s in 𝓝 s₀, HasDerivAt (w k) (v k s) s
  next : ∀ k, k + 1 < N → ∀ᶠ s in 𝓝 s₀, ∀ j,
    w (k + 1) s j = q k s * (v k s j + ∑ i, w k s i * M s i j)

variable {M : ℝ → Fin N → Fin N → ℝ} {i₀ : Fin N} {w v : ℕ → ℝ → Fin N → ℝ}

theorem MatrixRows.rows (R : MatrixRows s₀ M i₀ w v q) :
    Rows s₀ (fun s => matrixMap N (M s)) N (fun _ => rowMap N (Pi.single i₀ 1))
      (fun k s => rowMap N (w k s)) (fun k s => rowMap N (v k s)) q := by
  refine ⟨R.first.mono fun s hs => by rw [hs], fun k hk => (R.deriv k hk).mono fun s hs =>
    (rowMap N).hasFDerivAt.comp_hasDerivAt s hs, fun k hk => (R.next k hk).mono fun s hs => ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, rowMap_apply,
    matrixMap_apply, hs, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If the determinant of the rows is not zero, the rows separate points. -/
theorem separates (h : (Matrix.of fun (k : Fin N) j => w k s₀ j).det ≠ 0) (x : Fin N → ℝ)
    (hx : ∀ k < N, rowMap N (w k s₀) x = 0) : x = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero h (funext fun k => hx k k.2)

/-- **The limit theorem in coordinates.** The functions `F n` solve systems of `N` equations with
the matrices `Mn n → M` and errors `r n → 0`, locally uniformly, and the component `i₀` converges
to `U`. If the determinant of the rows `w 0, …, w (N - 1)` is not zero at one point, all components
converge locally uniformly, and the limit solves the system with the matrix `M`. -/
theorem matrix_exists_limit [NeBot p] (hI : IsOpen I) (hIc : I.OrdConnected) (hs₀ : s₀ ∈ I)
    (hM : ContinuousOn M I) (R : MatrixRows s₀ M i₀ w v q)
    (hdet : (Matrix.of fun (k : Fin N) j => w k s₀ j).det ≠ 0)
    {Mn : ι → ℝ → Fin N → Fin N → ℝ} {r F : ι → ℝ → Fin N → ℝ}
    (hF : ∀ᶠ n in p, ∀ s ∈ I,
      HasDerivAt (F n) (fun i => ∑ j, Mn n s i j * F n s j + r n s i) s)
    (hMn : TendstoLocallyUniformlyOn Mn M p I) (hr : TendstoLocallyUniformlyOn r 0 p I)
    (hU : TendstoLocallyUniformlyOn (fun n s => F n s i₀) U p I) :
    ∃ f : ℝ → Fin N → ℝ, (∀ s ∈ I, HasDerivAt f (fun i => ∑ j, M s i j * f s j) s) ∧
      (∀ s ∈ I, f s i₀ = U s) ∧ TendstoLocallyUniformlyOn F f p I := by
  have e₀ : ∀ x : Fin N → ℝ, rowMap N (Pi.single i₀ 1) x = x i₀ := fun x => by
    simp [rowMap_apply, Pi.single_apply]
  have H : Approximates p I (fun s => matrixMap N (M s)) (fun _ => rowMap N (Pi.single i₀ 1))
      (fun n s => matrixMap N (Mn n s)) r F U := by
    refine ⟨hF, ?_, hr, ?_⟩
    · exact (matrixMap N).uniformContinuous.comp_tendstoLocallyUniformlyOn hMn
    · simpa only [e₀] using hU
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_limit hI hIc hs₀
    ((matrixMap N).continuous.comp_continuousOn hM) continuousOn_const R.rows (separates hdet) H
  exact ⟨f, h₂, fun s hs => by rw [← h₃ s hs, e₀], h₁⟩

/-- **Uniqueness in coordinates.** -/
theorem matrix_solution_unique (hI : IsOpen I) (hIc : I.OrdConnected) (hs₀ : s₀ ∈ I)
    (hM : ContinuousOn M I) (R : MatrixRows s₀ M i₀ w v q)
    (hdet : (Matrix.of fun (k : Fin N) j => w k s₀ j).det ≠ 0) {f g : ℝ → Fin N → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f (fun i => ∑ j, M s i j * f s j) s)
    (hg : ∀ s ∈ I, HasDerivAt g (fun i => ∑ j, M s i j * g s j) s)
    (h : ∀ s ∈ I, f s i₀ = g s i₀) : EqOn f g I := by
  refine solution_unique hI hIc hs₀ ((matrixMap N).continuous.comp_continuousOn hM) R.rows
    (separates hdet) hf hg fun s hs => ?_
  simpa [rowMap_apply, Pi.single_apply] using h s hs

/-- **The limit theorem on `(0, ∞)`**, with rows without factors and with linear independence in
place of the determinant. -/
theorem halfline_limit (n : ℕ) (X : Type) (l : Filter X) [l.NeBot]
    (f r : X → ℝ → Fin n → ℝ) (B : X → ℝ → Fin n → Fin n → ℝ) (A : ℝ → Fin n → Fin n → ℝ)
    (i₀ : Fin n) (U : ℝ → ℝ) (c : ℕ → ℝ → Fin n → ℝ) (s₀ : ℝ)
    (hf : ∀ᶠ x in l, ∀ s, 0 < s →
      HasDerivAt (f x) (fun i => ∑ j, B x s i j * f x s j + r x s i) s)
    (hB : TendstoLocallyUniformlyOn B A l (Ioi 0)) (hA : ContinuousOn A (Ioi 0))
    (hr : TendstoLocallyUniformlyOn r 0 l (Ioi 0))
    (hU : TendstoLocallyUniformlyOn (fun x s => f x s i₀) U l (Ioi 0))
    (hs₀ : 0 < s₀) (h₀ : ∀ᶠ s in 𝓝 s₀, c 0 s = Pi.single i₀ 1)
    (hc : ∀ k, k + 1 < n → ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s)
    (hi : LinearIndependent ℝ (fun k : Fin n => c k s₀)) :
    ∃ F : ℝ → Fin n → ℝ, (∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) ∧
      (∀ s, 0 < s → F s i₀ = U s) ∧ TendstoLocallyUniformlyOn f F l (Ioi 0) := by
  have R : MatrixRows s₀ A i₀ c (fun k s j => c (k + 1) s j - ∑ i, c k s i * A s i j)
      (fun _ _ => 1) := ⟨h₀, hc, fun k _ => Eventually.of_forall fun s j => by ring⟩
  have hdet : (Matrix.of fun (k : Fin n) j => c k s₀ j).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hi)).ne_zero
  exact matrix_exists_limit isOpen_Ioi ordConnected_Ioi hs₀ hA R hdet hf hB hr hU

/-- **The limit theorem on `(0, ∞)`, local form**: the equation holds only near each point `s₁ > 0`,
for `x` far enough in the filter, where the bound on `x` may depend on `s₁`. -/
theorem halfline_limit_local (n : ℕ) (X : Type) (l : Filter X) [l.NeBot]
    (f r : X → ℝ → Fin n → ℝ) (B : X → ℝ → Fin n → Fin n → ℝ) (A : ℝ → Fin n → Fin n → ℝ)
    (i₀ : Fin n) (U : ℝ → ℝ) (c : ℕ → ℝ → Fin n → ℝ) (s₀ : ℝ)
    (hf : ∀ s₁, 0 < s₁ → ∀ᶠ p : X × ℝ in l ×ˢ 𝓝 s₁,
      HasDerivAt (f p.1) (fun i => ∑ j, B p.1 p.2 i j * f p.1 p.2 j + r p.1 p.2 i) p.2)
    (hB : TendstoLocallyUniformlyOn B A l (Ioi 0)) (hA : ContinuousOn A (Ioi 0))
    (hr : TendstoLocallyUniformlyOn r 0 l (Ioi 0))
    (hU : TendstoLocallyUniformlyOn (fun x s => f x s i₀) U l (Ioi 0))
    (hs₀ : 0 < s₀) (h₀ : ∀ᶠ s in 𝓝 s₀, c 0 s = Pi.single i₀ 1)
    (hc : ∀ k, k + 1 < n → ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s)
    (hi : LinearIndependent ℝ (fun k : Fin n => c k s₀)) :
    ∃ F : ℝ → Fin n → ℝ, (∀ s, 0 < s → HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) ∧
      (∀ s, 0 < s → F s i₀ = U s) ∧ TendstoLocallyUniformlyOn f F l (Ioi 0) := by
  have R : MatrixRows s₀ A i₀ c (fun k s j => c (k + 1) s j - ∑ i, c k s i * A s i j)
      (fun _ _ => 1) := ⟨h₀, hc, fun k _ => Eventually.of_forall fun s j => by ring⟩
  have hdet : (Matrix.of fun (k : Fin n) j => c k s₀ j).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hi)).ne_zero
  -- on a bounded interval the equation holds for all points at once
  have key {a b : ℝ} (ha : 0 < a) (h : s₀ ∈ Ioo a b) : ∃ F : ℝ → Fin n → ℝ,
      (∀ s ∈ Ioo a b, HasDerivAt F (fun i => ∑ j, A s i j * F s j) s) ∧
      (∀ s ∈ Ioo a b, F s i₀ = U s) ∧ TendstoLocallyUniformlyOn f F l (Ioo a b) := by
    have hsub : Ioo a b ⊆ Ioi 0 := fun s hs => ha.trans hs.1
    have h1 : ∀ᶠ x in l, ∀ s ∈ Icc a b,
        HasDerivAt (f x) (fun i => ∑ j, B x s i j * f x s j + r x s i) s := by
      refine isCompact_Icc.induction_on (p := fun t => ∀ᶠ x in l, ∀ s ∈ t,
        HasDerivAt (f x) (fun i => ∑ j, B x s i j * f x s j + r x s i) s) (by simp)
        (fun t t' ht h => h.mono fun x hx s hs => hx s (ht hs))
        (fun t t' h h' => (h.and h').mono fun x hx s hs => hs.elim (hx.1 s) (hx.2 s))
        fun s hs => ?_
      obtain ⟨P, hP, T, hT, e⟩ := Filter.eventually_prod_iff.1 (hf s (ha.trans_le hs.1))
      exact ⟨{y | T y}, mem_nhdsWithin_of_mem_nhds hT, hP.mono fun x hx y hy => e hx hy⟩
    exact matrix_exists_limit isOpen_Ioo ordConnected_Ioo h (hA.mono hsub) R hdet
      (h1.mono fun x hx s hs => hx s (Ioo_subset_Icc_self hs)) (hB.mono hsub) (hr.mono hsub)
      (hU.mono hsub)
  -- every point lies in such an interval, and the limits there are the pointwise limits
  have hpt (s : ℝ) (hs : 0 < s) : ∃ (I : Set ℝ) (G : ℝ → Fin n → ℝ), IsOpen I ∧ s ∈ I ∧
      (∀ s ∈ I, HasDerivAt G (fun i => ∑ j, A s i j * G s j) s) ∧ (∀ s ∈ I, G s i₀ = U s) ∧
      TendstoLocallyUniformlyOn f G l I := by
    have h1 : 0 < min s s₀ := lt_min hs hs₀
    have h2 : min s s₀ / 2 < min s s₀ := half_lt_self h1
    have h3 : max s s₀ < max s s₀ + 1 := lt_add_one _
    obtain ⟨G, h⟩ := key (a := min s s₀ / 2) (b := max s s₀ + 1) (half_pos h1)
      ⟨h2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt h3⟩
    exact ⟨_, G, isOpen_Ioo, ⟨h2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt h3⟩, h⟩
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

end Coordinates

end QED.Quadrature.LimitSystem
