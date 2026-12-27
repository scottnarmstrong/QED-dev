/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.WeightLine
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The derivative of a continued integral in a mass parameter

Let the coefficients of a facet family depend on a real parameter `s`, with derivatives `b_α` that
are constant near `s₀`. At positive labels and irrational dimensions the continued integral is
differentiable, and
`∂_s J(n, d) = -(d/2) Σ_α b_α J(n + α, d + 2)` (`WeightFamily.hasDerivAt_Jline_zero`).

In the region of convergence this is the derivative under the integral (`hasDerivAt_lpIntegral`).
The continuation is a finite combination of convergent integrals, so it is differentiable; its
derivative `dcont` is meromorphic along the line of labels, and the formula is carried over from
`re λ` large to `λ = 0`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane Irr eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.LineCont.WeightFamily

open LineFamily (natZ natShift_lineNu lineD_add_two)
open FacetFamily (slack_add_count_pos eventually_slack_pos lineNu_at_zero lineD_at_zero)

variable {N : ℕ} {F : FacetFamily N}

theorem norm_list_sum_le {β : Type*} (L : List β) (f : β → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map fun t => ‖f t‖).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The sum `-(d/2) Σ_α b_α J(ν + α, d + 2)`. -/
noncomputable def massSum (F : FacetFamily N) (b : List ℕ → ℝ) (J : (Fin N → ℂ) → ℂ → ℂ)
    (ν : Fin N → ℂ) (d : ℂ) : ℂ :=
  -(d / 2) * (F.G.map fun t => (b t.1 : ℂ) * J (natShift ν (expFn N t.1)) (d + 2)).sum

section Param

variable {c : ℝ → List ℕ → ℝ} (pos : ∀ s, ∀ t ∈ F.G, 0 < c s t.1) {b : List ℕ → ℝ} {s₀ : ℝ}

/-- The family at the value `s` of the parameter. -/
def fam (s : ℝ) : WeightFamily N := ⟨F, c s, pos s⟩

theorem hasDerivAt_g {s : ℝ} (h : ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s)
    (x : Fin N → ℝ) : HasDerivAt (fun s => (fam pos s).g x)
      (F.G.map fun t => b t.1 * mono t.1 x).sum s := by
  simp only [g, fam]
  revert h
  induction F.G with
  | nil => exact fun _ => by simpa using hasDerivAt_const s (0 : ℝ)
  | cons t P ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact ((h t List.mem_cons_self).mul_const _).fun_add
      (ih fun u hu => h u (List.mem_cons_of_mem t hu))

/-- The derivative of the integrand. -/
theorem hasDerivAt_lpIntegrand {s : ℝ}
    (h : ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s) (ν : Fin N → ℂ) (d : ℂ)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    HasDerivAt (fun s => lpIntegrand (fam pos s).g ν d x)
      (massSum F b (fun ν d => lpIntegrand (fam pos s).g ν d x) ν d) s := by
  have hg : ((fam pos s).g x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ((fam pos s).g_pos hx)
  have h0 : HasDerivAt (fun s => ((fam pos s).g x : ℂ)) _ s := (hasDerivAt_g pos h x).ofReal_comp
  have h1 := (((hasDerivAt_id' _).cpow_const (c := -(d / 2)) hg).comp s h0).const_mul
    (∏ i, (x i : ℂ) ^ (ν i - 1))
  refine h1.congr_deriv ?_
  have h2 : ∀ P : NPoly, ((P.map fun t => b t.1 * mono t.1 x).sum : ℂ) *
      ((∏ i, (x i : ℂ) ^ (ν i - 1)) * ((fam pos s).g x : ℂ) ^ (-((d + 2) / 2))) =
      (P.map fun t => (b t.1 : ℂ) *
        lpIntegrand (fam pos s).g (natShift ν (expFn N t.1)) (d + 2) x).sum := fun P => by
    induction P with
    | nil => simp
    | cons t P ih =>
      have hm : (monoEval (expFn N t.1) x : ℂ) = ((mono t.1 x : ℝ) : ℂ) := rfl
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih,
        lpIntegrand_natShift _ _ _ _ hx, hm, lpIntegrand]
      push_cast
      ring
  rw [massSum, ← h2, show -(d / 2) - 1 = -((d + 2) / 2) by ring]
  ring

include pos in
/-- Uniform bounds for the coefficients near a point. -/
theorem eventually_bounds (h : ∀ t ∈ F.G, ContinuousAt (fun s => c s t.1) s₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ s in 𝓝 s₀,
      (∀ t ∈ F.G, δ * t.2 ≤ c s t.1) ∧ ∀ t ∈ F.G, c s t.1 ≤ C * t.2 := by
  obtain ⟨δ, C, hδ, hC, h1, h2⟩ := (fam pos s₀).exists_bounds
  refine ⟨δ / 2, 2 * C, by positivity, by positivity, ?_⟩
  have h3 : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ F.G, δ / 2 * t.2 < c s t.1 ∧ c s t.1 < 2 * C * t.2 := by
    refine (eventually_all_finite F.G.finite_toSet).2 fun t ht => ?_
    have ht' : (0 : ℝ) < t.2 := by exact_mod_cast F.coeff_pos t ht
    have h4 : δ * t.2 ≤ c s₀ t.1 := h1 t ht
    have h5 : c s₀ t.1 ≤ C * t.2 := h2 t ht
    exact ((h t ht).eventually (lt_mem_nhds (by nlinarith))).and
      ((h t ht).eventually (gt_mem_nhds (by nlinarith)))
  exact h3.mono fun s hs => ⟨fun t ht => (hs t ht).1.le, fun t ht => (hs t ht).2.le⟩

/-- **The derivative under the integral**, where the integral converges. -/
theorem hasDerivAt_lpIntegral
    (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s) {ν : Fin N → ℂ}
    {d : ℂ} (hν : LPConvergent F.g ν d) :
    HasDerivAt (fun s => lpIntegral (fam pos s).g ν d)
      (massSum F b (lpIntegral (fam pos s₀).g) ν d) s₀ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := eventually_bounds pos fun t ht =>
    (h.self_of_nhds t ht).continuousAt
  have hsh : ∀ t ∈ F.G, LPConvergent F.g (natShift ν (expFn N t.1)) (d + 2) :=
    fun t ht => F.convergent_shift hν ht
  set A : ℝ := δ ^ (-((d + 2).re / 2)) + C ^ (-((d + 2).re / 2))
  have hint : ∀ (φ : (Fin N → ℝ) → (Fin N → ℂ) → ℂ → ℝ), (∀ t ∈ F.G, Integrable
      (fun x => φ x (natShift ν (expFn N t.1)) (d + 2)) (volume.restrict (posOrthant N))) →
      ∀ r : List ℕ × ℕ → ℝ, Integrable (fun x => (F.G.map fun t =>
        r t * φ x (natShift ν (expFn N t.1)) (d + 2)).sum) (volume.restrict (posOrthant N)) := by
    intro φ hφ r
    revert hφ
    induction F.G with
    | nil => simp
    | cons t P ih =>
      intro hφ
      simp only [List.map_cons, List.sum_cons]
      exact ((hφ t List.mem_cons_self).const_mul _).add
        (ih fun u hu => hφ u (List.mem_cons_of_mem t hu))
  have hmeas : AEStronglyMeasurable
      (fun x => massSum F b (fun ν d => lpIntegrand (fam pos s₀).g ν d x) ν d)
      (volume.restrict (posOrthant N)) := by
    refine Measurable.aestronglyMeasurable (Measurable.const_mul ?_ _)
    induction F.G with
    | nil => simp
    | cons t P ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((measurable_lpIntegrand (fam pos s₀).measurable_g _ _).const_mul _).add ih
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := s₀)
    (μ := volume.restrict (posOrthant N)) (F := fun s x => lpIntegrand (fam pos s).g ν d x)
    (F' := fun s x => massSum F b (fun ν d => lpIntegrand (fam pos s).g ν d x) ν d)
    (bound := fun x => ‖d / 2‖ * (F.G.map fun t => |b t.1| * A *
      ‖lpIntegrand F.g (natShift ν (expFn N t.1)) (d + 2) x‖).sum)
    (h.and hb)
    (Eventually.of_forall fun s =>
      (measurable_lpIntegrand (fam pos s).measurable_g ν d).aestronglyMeasurable)
    ((fam pos s₀).lpConvergent hν) hmeas ?_ ?_ ?_
  · refine H.2.congr_deriv ?_
    simp only [massSum]
    rw [integral_const_mul]
    congr 1
    have hc : ∀ t ∈ F.G, LPConvergent (fam pos s₀).g (natShift ν (expFn N t.1)) (d + 2) :=
      fun t ht => (fam pos s₀).lpConvergent (hsh t ht)
    have key : ∀ P : NPoly, (∀ t ∈ P, LPConvergent (fam pos s₀).g
        (natShift ν (expFn N t.1)) (d + 2)) →
        Integrable (fun x => (P.map fun t => (b t.1 : ℂ) *
          lpIntegrand (fam pos s₀).g (natShift ν (expFn N t.1)) (d + 2) x).sum)
          (volume.restrict (posOrthant N)) ∧
        ∫ x in posOrthant N, (P.map fun t => (b t.1 : ℂ) *
          lpIntegrand (fam pos s₀).g (natShift ν (expFn N t.1)) (d + 2) x).sum =
        (P.map fun t => (b t.1 : ℂ) *
          lpIntegral (fam pos s₀).g (natShift ν (expFn N t.1)) (d + 2)).sum := fun P => by
      induction P with
      | nil => simp
      | cons t P ih =>
        intro hP
        have h1 := (hP t List.mem_cons_self).const_mul (b t.1 : ℂ)
        have h2 := ih fun u hu => hP u (List.mem_cons_of_mem t hu)
        simp only [List.map_cons, List.sum_cons]
        refine ⟨h1.add h2.1, ?_⟩
        rw [integral_add h1 h2.1, h2.2, integral_const_mul]
        rfl
    exact (key F.G hc).2
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx s hs
    rw [massSum, norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_list_sum_le _ _).trans ?_
    refine List.sum_le_sum fun t ht => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((fam pos s).norm_lpIntegrand_le hδ hs.2.1 hs.2.2 _ _ hx) (abs_nonneg _)
  · simp only [mul_assoc]
    refine Integrable.const_mul ?_ _
    simpa only [mul_assoc] using hint (fun x ν d => ‖lpIntegrand F.g ν d x‖)
      (fun t ht => (hsh t ht).norm) fun t => |b t.1| * A
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant N)] with x hx s hs
    exact hasDerivAt_lpIntegrand pos hs.1 ν d hx

/-! ### The derivative of the continuation -/

/-- The derivative of the continuation along a word of rows. -/
noncomputable def dcont (W : WeightFamily N) (b : List ℕ → ℝ) :
    List (List ℤ) → (Fin N → ℂ) → ℂ → ℂ
  | [], ν, d => -(d / 2) * (W.F.G.map fun t =>
      (b t.1 : ℂ) * lpIntegral W.g (natShift ν (expFn N t.1)) (d + 2)).sum
  | u :: L, ν, d => d / 2 / slack u ν d * (W.F.G.map fun t => (rowNat N u t.1 : ℂ) *
      (b t.1 * W.cont L (natShift ν (expFn N t.1)) (d + 2) +
        W.c t.1 * dcont W b L (natShift ν (expFn N t.1)) (d + 2))).sum

/-- The shift by an exponent of the polynomial removes one letter from the bounds. -/
theorem slack_shift_pos {u : List ℤ} {L : List (List ℤ)} {ν : Fin N → ℂ} {d : ℂ}
    (h : ∀ u' ∈ F.U, 0 < (slack u' ν d).re + (u :: L).count u') {t : List ℕ × ℕ}
    (ht : t ∈ F.G) (h0 : rowNat N u t.1 ≠ 0) :
    ∀ u' ∈ F.U, 0 < (slack u' (natShift ν (expFn N t.1)) (d + 2)).re + L.count u' := by
  intro u' hu'
  have h1 := h u' hu'
  have h2 := F.valid u' hu' t ht
  rw [slack_shift, add_re, intCast_re]
  rw [List.count_cons] at h1
  push_cast at h1
  split_ifs at h1 with he
  · obtain rfl : u = u' := by simpa using he
    have h3 : (1 : ℝ) ≤ rowNat N u t.1 := by
      exact_mod_cast (show 1 ≤ rowNat N u t.1 by omega)
    linarith
  · have h3 : (0 : ℝ) ≤ rowNat N u' t.1 := by exact_mod_cast h2
    linarith

theorem hasDerivAt_cont
    (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s)
    (L : List (List ℤ)) {ν : Fin N → ℂ} {d : ℂ}
    (hs : ∀ u ∈ F.U, 0 < (slack u ν d).re + L.count u) :
    HasDerivAt (fun s => (fam pos s).cont L ν d) (dcont (fam pos s₀) b L ν d) s₀ := by
  induction L generalizing ν d with
  | nil => exact hasDerivAt_lpIntegral pos h (F.lpConvergent_of_slack (by simpa using hs))
  | cons u L ih =>
    refine HasDerivAt.const_mul (d / 2 / slack u ν d) (hasDerivAt_list_sum F.G
      (f := fun t s => (rowNat N u t.1 : ℂ) * (c s t.1 : ℂ) *
        (fam pos s).cont L (natShift ν (expFn N t.1)) (d + 2)) fun t ht => ?_)
    by_cases h0 : rowNat N u t.1 = 0
    · simpa [h0] using hasDerivAt_const s₀ (0 : ℂ)
    · have h1 : HasDerivAt (fun s => ((c s t.1 : ℝ) : ℂ)) (b t.1 : ℂ) s₀ :=
        (h.self_of_nhds t ht).ofReal_comp
      have h2 := (h1.fun_mul (ih (slack_shift_pos hs ht h0))).const_mul (rowNat N u t.1 : ℂ)
      simp only [mul_assoc]
      exact h2

end Param

variable (W : WeightFamily N)

/-- The derivative of the continuation is meromorphic along a line; off the resonances it is
analytic. -/
theorem meromorphicAt_dcont (b : List ℕ → ℝ) {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ W.F.U)
    (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d : ℂ) {l₀ : ℂ}
    (h : ∀ u ∈ W.F.U, 0 < (slack u (lineNu v n l₀) (lineD k d l₀)).re + L.count u) :
    MeromorphicAt (fun l => dcont W b L (lineNu v n l) (lineD k d l)) l₀ ∧
      (W.F.NonRes (lineNu v n l₀) (lineD k d l₀) →
        AnalyticAt ℂ (fun l => dcont W b L (lineNu v n l) (lineD k d l)) l₀) := by
  have hd (d : ℂ) : AnalyticAt ℂ (fun l => lineD k d l / 2) l₀ := by unfold lineD; fun_prop
  induction L generalizing n d with
  | nil =>
    have : AnalyticAt ℂ (fun l => dcont W b [] (lineNu v n l) (lineD k d l)) l₀ := by
      simp only [dcont, natShift_lineNu, lineD_add_two]
      refine (hd d).neg.mul (LPSectorData.analyticAt_list_sum _ fun t ht =>
        analyticAt_const.mul (W.analyticAt_line v k _ _ fun u hu => ?_))
      have h1 := h u hu
      have h2 : (0 : ℝ) ≤ rowNat N u t.1 := by exact_mod_cast W.F.valid u hu t ht
      rw [← natShift_lineNu, ← lineD_add_two, slack_shift, add_re, intCast_re]
      simp only [List.count_nil, Nat.cast_zero, add_zero] at h1
      linarith
    exact ⟨this.meromorphicAt, fun _ => this⟩
  | cons u L ih =>
    have hL' : ∀ u ∈ L, u ∈ W.F.U := fun v hv => hL v (List.mem_cons_of_mem u hv)
    have hsh : ∀ t ∈ W.F.G, rowNat N u t.1 ≠ 0 → ∀ u' ∈ W.F.U,
        0 < (slack u' (lineNu v (n + natZ (expFn N t.1)) l₀) (lineD k (d + 2) l₀)).re +
          L.count u' := fun t ht h0 => by
      rw [← natShift_lineNu, ← lineD_add_two]
      exact slack_shift_pos h ht h0
    have hs : AnalyticAt ℂ (fun l => slack u (lineNu v n l) (lineD k d l)) l₀ := by
      simp only [slack_line]; fun_prop
    simp only [dcont, natShift_lineNu, lineD_add_two]
    constructor
    · refine ((hd d).meromorphicAt.div hs.meromorphicAt).mul
        (LPSectorData.meromorphicAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact MeromorphicAt.const _ _
      · exact (MeromorphicAt.const _ _).mul (((MeromorphicAt.const _ _).mul
          (W.meromorphicAt_cont hL' v k _ _ (hsh t ht h0)).1).add
            ((MeromorphicAt.const _ _).mul (ih hL' _ _ (hsh t ht h0)).1))
    · intro hn
      have hs0 : slack u (lineNu v n l₀) (lineD k d l₀) ≠ 0 := by
        simpa using hn u (hL u List.mem_cons_self) 0
      refine ((hd d).div hs hs0).mul (LPSectorData.analyticAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact analyticAt_const
      · have hn' : W.F.NonRes (lineNu v (n + natZ (expFn N t.1)) l₀) (lineD k (d + 2) l₀) := by
          rw [← natShift_lineNu, ← lineD_add_two]
          exact hn.shift ht
        exact analyticAt_const.mul ((analyticAt_const.mul
          ((W.meromorphicAt_cont hL' v k _ _ (hsh t ht h0)).2 hn')).add
            (analyticAt_const.mul ((ih hL' _ _ (hsh t ht h0)).2 hn')))

section Param

variable {c : ℝ → List ℕ → ℝ} (pos : ∀ s, ∀ t ∈ F.G, 0 < c s t.1) {b : List ℕ → ℝ} {s₀ : ℝ}

/-- Where the integral converges, off the resonances, the derivative of the continuation is given
by the formula. -/
theorem dcont_eq_of_convergent
    (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s)
    {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ F.U) {ν : Fin N → ℂ} {d : ℂ}
    (hs : ∀ u ∈ F.U, 0 < (slack u ν d).re) :
    dcont (fam pos s₀) b L ν d = massSum F b ((fam pos s₀).cont L) ν d := by
  have hc := F.lpConvergent_of_slack hs
  have hn := F.nonRes_of_re_pos hs
  have h1 := hasDerivAt_cont pos h L (ν := ν) (d := d) fun u hu =>
    add_pos_of_pos_of_nonneg (hs u hu) (Nat.cast_nonneg _)
  have h2 := hasDerivAt_lpIntegral pos h hc
  have h3 : (fun s => (fam pos s).cont L ν d) = fun s => lpIntegral (fam pos s).g ν d :=
    funext fun s => (fam pos s).cont_eq hL ((fam pos s).lpConvergent hc) hn
  rw [h3] at h1
  rw [h1.unique h2, massSum, massSum]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
  rw [(fam pos s₀).cont_eq hL ((fam pos s₀).lpConvergent (F.convergent_shift hc ht))
    (hn.shift ht)]

/-- **The derivative of the continued integral** at positive labels and irrational dimensions. -/
theorem hasDerivAt_Jline_zero
    (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ F.G, HasDerivAt (fun s => c s t.1) (b t.1) s)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) :
    HasDerivAt (fun s => (fam pos s).Jline n d 0)
      (-(d / 2) * (F.G.map fun t => (b t.1 : ℂ) *
        (fam pos s₀).Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum) s₀ := by
  set W := fam pos s₀
  let n' (t : List ℕ × ℕ) : Fin N → ℤ := n + natZ (expFn N t.1)
  have hn' (t : List ℕ × ℕ) (i : Fin N) : 1 ≤ n' t i := by
    have := hn i
    simp only [n', Pi.add_apply, natZ]
    omega
  obtain ⟨K, hK, hK'⟩ : ∃ K, F.lineK F.w F.h n d ≤ K ∧
      ∀ t ∈ F.G, F.lineK F.w F.h (n' t) (d + 2) ≤ K := by
    refine ⟨F.lineK F.w F.h n d + (F.G.map fun t => F.lineK F.w F.h (n' t) (d + 2)).sum,
      Nat.le_add_right _ _, fun t ht => ?_⟩
    exact (List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun t => F.lineK F.w F.h (n' t) (d + 2)) ht)).trans (Nat.le_add_left _ _)
  have hslope : ∀ u ∈ F.U, 0 ≤ rowSlope u F.w F.h := fun _ => F.rowSlope_nonneg
  have hw : ∀ u ∈ F.word K, u ∈ F.U := fun _ => F.mem_of_mem_word
  -- the derivative of the word at `λ = 0`
  have h1 : HasDerivAt (fun s => (fam pos s).Jline n d 0)
      (dcont W b (F.word K) (fun i => (n i : ℂ)) d) s₀ := by
    have he : (fun s => (fam pos s).Jline n d 0) =
        fun s => (fam pos s).cont (F.word K) (fun i => (n i : ℂ)) d :=
      funext fun s => (fam pos s).Jline_pos_eq_cont hn hd hK
    rw [he]
    refine hasDerivAt_cont pos h _ fun u hu => ?_
    simpa only [lineNu_at_zero, lineD_at_zero] using
      slack_add_count_pos hslope hK zero_mem_halfPlane hu
  refine h1.congr_deriv ?_
  -- the formula along the line
  let f (l : ℂ) : ℂ := dcont W b (F.word K) (lineNu F.w n l) (lineD F.h d l)
  let g (l : ℂ) : ℂ := -(lineD F.h d l / 2) * (F.G.map fun t => (b t.1 : ℂ) *
    W.cont (F.word K) (lineNu F.w (n' t) l) (lineD F.h (d + 2) l)).sum
  have hD : Differentiable ℂ fun l => -(lineD F.h d l / 2) := by unfold lineD; fun_prop
  have hfm : MeromorphicOn f halfPlane := fun l hl =>
    (W.meromorphicAt_dcont b hw F.w F.h n d fun u hu =>
      slack_add_count_pos hslope hK hl hu).1
  have hgm : MeromorphicOn g halfPlane := fun l hl =>
    (hD.analyticAt l).meromorphicAt.fun_mul (TwoLoopSESector.meromorphicOn_list_sum F.G
      (fun t ht l hl => (MeromorphicAt.const _ _).fun_mul
        (meromorphicOn_word (W := W) hslope (hK' t ht) l hl)) l hl)
  have hfar : ∀ᶠ l in atRe, f l = g l := by
    have h2 : ∀ᶠ l in atRe, ∀ u ∈ F.U, 0 < (slack u (lineNu F.w n l) (lineD F.h d l)).re :=
      (eventually_all_finite F.U.finite_toSet).2 fun u hu =>
        eventually_slack_pos (F.one_le_rowSlope hu)
    filter_upwards [h2] with l hl
    have h3 := dcont_eq_of_convergent pos h hw hl
    simpa only [f, g, massSum, natShift_lineNu, lineD_add_two] using h3
  have hF : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := by
    refine ((W.meromorphicAt_dcont b hw F.w F.h n d fun u hu =>
      slack_add_count_pos hslope hK zero_mem_halfPlane hu).2 ?_).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [lineNu_at_zero, lineD_at_zero]
    exact F.nonRes_of_pos hn hd
  have hG : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hD.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (TwoLoopSESector.tendsto_list_sum F.G fun t ht => tendsto_const_nhds.mul
        ((continuousAt_word (W := W) hslope (hK' t ht) (hn' t)
          hd.add_two).tendsto.mono_left nhdsWithin_le_nhds))
  have h2 := tendsto_nhds_unique
    (hF.congr' (eventuallyEq_nhdsNE_of_atRe hfm hgm hfar zero_mem_halfPlane)) hG
  simp only [f, g, lineNu_at_zero, lineD_at_zero] at h2
  rw [h2]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
  exact congrArg _ (W.Jline_pos_eq_cont (hn' t) hd.add_two (hK' t ht)).symm

end Param

end QED.DimReg.LineCont.WeightFamily
