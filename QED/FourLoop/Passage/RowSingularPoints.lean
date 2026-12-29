/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJumpTest
public import QED.FourLoop.Passage.RowEndLimitLeg

/-!
# Rows whose system has singular points inside the legs

The row and the functions are analytic at these points. The equations and the bounds of the
residual are
asked only outside a finite set.
-/

open Finset Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

/-- An upper bound of a derivative outside a finite set holds everywhere, if the bound is
continuous. -/
theorem le_of_hasDerivAt_off_finite {g v b : ℝ → ℝ} {U B : Set ℝ} (hU : IsOpen U) (hB : B.Finite)
    (hd : ∀ x ∈ U, HasDerivAt g (v x) x) (hb : ContinuousOn b U)
    (h : ∀ x ∈ U, x ∉ B → v x ≤ b x) {x : ℝ} (hx : x ∈ U) : v x ≤ b x := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 : ∀ᶠ y in 𝓝[>] x, y ∈ U ∧ y ∉ B ∧ b y ≤ b x + η := by
    have e1 : ∀ᶠ y in 𝓝[>] x, y ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hx)
    have e2 : ∀ᶠ y in 𝓝[>] x, y ∉ B := by
      have h5 : ∀ᶠ y in 𝓝 x, y ∉ B \ {x} :=
        (hB.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with y h6 h7 h8
      exact h6 ⟨h8, fun h => (ne_of_gt h7) h⟩
    have e3 : ∀ᶠ y in 𝓝[>] x, b y ≤ b x + η := nhdsWithin_le_nhds
      ((hb.continuousAt (hU.mem_nhds hx)).eventually
          (eventually_le_nhds (lt_add_of_pos_right _ hη)))
    filter_upwards [e1, e2, e3] with y a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have h3 : Tendsto (slope g x) (𝓝[>] x) (𝓝 (v x)) :=
    (hasDerivAt_iff_tendsto_slope.1 (hd x hx)).mono_left
      (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  refine le_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  have hU' : ∀ z ∈ Set.Icc x y, z ∈ U := fun z hz => by
    rcases eq_or_lt_of_le hz.1 with rfl | h4
    · exact hx
    · exact (h2 ⟨h4, hz.2.trans_lt hy.2⟩).1
  obtain ⟨z, hz, h4⟩ := exists_hasDerivAt_eq_slope g v hy.1
    (fun z hz => (hd z (hU' z hz)).continuousAt.continuousWithinAt)
    fun z hz => hd z (hU' z ⟨hz.1.le, hz.2.le⟩)
  rw [slope_def_field, ← h4]
  have h5 := h2 ⟨hz.1, hz.2.trans hy.2⟩
  exact (h z h5.1 h5.2.1).trans h5.2.2

/-- **A bound of a derivative outside a finite set holds everywhere** in an open set where the
function is differentiable, if the bound is continuous. The derivative itself need not be
continuous. -/
theorem abs_le_of_hasDerivAt_off_finite {g v b : ℝ → ℝ} {U B : Set ℝ} (hU : IsOpen U)
    (hB : B.Finite)
    (hd : ∀ x ∈ U, HasDerivAt g (v x) x) (hb : ContinuousOn b U)
    (h : ∀ x ∈ U, x ∉ B → |v x| ≤ b x) {x : ℝ} (hx : x ∈ U) : |v x| ≤ b x :=
  abs_le'.2 ⟨le_of_hasDerivAt_off_finite hU hB hd hb (fun y h1 h2 => (abs_le'.1 (h y h1 h2)).1) hx,
    le_of_hasDerivAt_off_finite (g := fun y => -g y)
        (v := fun y => -v y) hU hB (fun y hy => (hd y hy).fun_neg) hb
      (fun y h1 h2 => (abs_le'.1 (h y h1 h2)).2) hx⟩

section

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ}

/-- The product of a differentiable row and a solution is differentiable, also where the system is
singular. -/
theorem hasDerivAt_dot_solution (hG : Solution e m G) {l : ℝ → ι → ℝ} {l' : ι → ℝ} {x : ℝ}
    (hx : 0 < x)
    (h : HasDerivAt l l' x) :
    HasDerivAt (fun x => l x ⬝ᵥ G x) (deriv (fun x => l x ⬝ᵥ G x) x) x := by
  have h1 : DifferentiableAt ℝ (fun x => ∑ i, l x i * G x i) x :=
    DifferentiableAt.fun_sum fun i _ => ((hasDerivAt_pi.1 h i).differentiableAt).mul
      (analyticAt_pi_iff.1 (hG.smooth x hx) i).differentiableAt
  exact h1.hasDerivAt

/-- Where the system is regular, its derivative is the residual times the functions. -/
theorem deriv_dot_solution (hG : Solution e m G) {l : ℝ → ι → ℝ} {l' : ι → ℝ} {x : ℝ} (hx : 0 < x)
    (he : ∀ i, e i x ≠ 0) (h : HasDerivAt l l' x) :
    deriv (fun x => l x ⬝ᵥ G x) x = (l' + l x ᵥ* mat e m x) ⬝ᵥ G x :=
  (hG.hasDerivAt_row hx he h).deriv

/-- **All finite checks of a row without a target**, with the equations and the residuals only
outside a finite set. -/
structure CheckedOffFinite (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) : Prop where
  pos : 0 ≤ D.p 0
  last : 0 < D.p D.K
  mono : ∀ k < D.K, D.p k < D.p (k + 1)
  deriv : ∀ k ≤ D.K, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  off : ∃ bad : Finset ℝ, (∀ k ≤ D.K, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, e i x ≠ 0) ∧
    (∀ k < D.K, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i) ∧
    ∀ x ∈ D.leg D.K, x ∉ bad → ∀ i,
      |(D.lam' D.K x + D.lam D.K x ᵥ* mat e m x) i| ≤ D.ε D.K i / x ^ D.a i / x ^ 2
  joint : ∀ k < D.K, D.JointOk e m k

namespace CheckedOffFinite

variable {D : RowData ι}

/-- The points between the legs are not negative. -/
theorem p_nonneg (h : CheckedOffFinite D e m) : ∀ k ≤ D.K, 0 ≤ D.p k
  | 0, _ => h.pos
  | k + 1, hk => (h.p_nonneg k (by omega)).trans (h.mono k (by omega)).le

/-- On each leg the product of the row and a solution is differentiable. -/
theorem hasDerivAt (h : CheckedOffFinite D e m) (hG : Solution e m G) {k : ℕ} (hk : k ≤ D.K) {x : ℝ}
    (hx : x ∈ D.leg k) : HasDerivAt (fun x => D.lam k x ⬝ᵥ G x)
      (_root_.deriv (fun x => D.lam k x ⬝ᵥ G x) x) x :=
  hasDerivAt_dot_solution hG ((h.p_nonneg k hk).trans_lt
    (by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx])) (h.deriv k hk x hx)

/-- The bound of the derivative on a finite leg. -/
theorem le_fin (h : CheckedOffFinite D e m) (hG : Solution e m G) (hB : D.Bounded G) {k : ℕ}
    (hk : k < D.K)
    {x : ℝ} (hx : x ∈ Set.Ioo (D.p k) (D.p (k + 1))) :
    |_root_.deriv (fun x => D.lam k x ⬝ᵥ G x) x| ≤ D.ε k ⬝ᵥ D.B k := by
  obtain ⟨bad, h1, h2, -⟩ := h.off
  have hleg : D.leg k = Set.Ioo (D.p k) (D.p (k + 1)) := ite_eq_left hk
  refine abs_le_of_hasDerivAt_off_finite (b := fun _ => D.ε k ⬝ᵥ D.B k) isOpen_Ioo bad.finite_toSet
    (fun y hy => h.hasDerivAt hG hk.le (hleg ▸ hy)) continuousOn_const (fun y hy hb => ?_) hx
  have hy' : y ∈ D.leg k := hleg ▸ hy
  rw [deriv_dot_solution hG ((h.p_nonneg k hk.le).trans_lt hy.1) (h1 k hk.le y hy' hb)
      (h.deriv k hk.le y hy')]
  exact abs_dot_le (h2 k hk y hy' hb) fun i => (hB k hk.le y hy' i).trans_eq (by
    rw [RowData.bound, ite_eq_left hk, mul_one])

/-- The bound of the derivative on the last leg, which goes to infinity. -/
theorem le_far (h : CheckedOffFinite D e m) (hG : Solution e m G) (hB : D.Bounded G) {x : ℝ}
    (hx : x ∈ Set.Ioi (D.p D.K)) :
    |_root_.deriv (fun x => D.lam D.K x ⬝ᵥ G x) x| ≤ (D.ε D.K ⬝ᵥ D.B D.K) / x ^ 2 := by
  obtain ⟨bad, h1, -, h2⟩ := h.off
  have hleg : D.leg D.K = Set.Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
  refine abs_le_of_hasDerivAt_off_finite (b := fun x =>
      (D.ε D.K ⬝ᵥ D.B D.K) / x ^ 2) isOpen_Ioi bad.finite_toSet
    (fun y hy => h.hasDerivAt hG le_rfl (hleg ▸ hy))
        (continuousOn_const.div (continuousOn_pow 2) fun y hy =>
      pow_ne_zero 2 (h.last.trans hy).ne') (fun y hy hb => ?_) hx
  have hy' : y ∈ D.leg D.K := hleg ▸ hy
  have hy0 : 0 < y := h.last.trans hy
  rw [deriv_dot_solution hG hy0 (h1 D.K le_rfl y hy' hb) (h.deriv D.K le_rfl y hy')]
  refine (abs_dot_le (h2 y hy' hb) (hB D.K le_rfl y hy')).trans_eq ?_
  simp only [dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : y ^ D.a i ≠ 0 := zpow_ne_zero _ hy0.ne'
  rw [RowData.bound, ite_eq_right (lt_irrefl _)]
  field_simp

/-- **The two ends of the row.** Both limits exist and differ at most by the errors. -/
theorem ends (h : CheckedOffFinite D e m) (hG : Solution e m G) (hB : D.Bounded G) : ∃ a c,
    Tendsto (fun x => D.lam 0 x ⬝ᵥ G x) (𝓝[>] D.p 0) (𝓝 a) ∧
    Tendsto (fun x => D.lam D.K x ⬝ᵥ G x) atTop (𝓝 c) ∧ |a - c| ≤ totalLegs D := by
  have hfar : D.leg D.K = Set.Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
  have hfin (k : ℕ) (hk : k < D.K) : D.leg k = Set.Ioo (D.p k) (D.p (k + 1)) := ite_eq_left hk
  obtain ⟨c, hc⟩ := exists_tendsto_atTop h.last (fun x hx => h.hasDerivAt hG le_rfl (hfar ▸ hx))
    fun x hx => h.le_far hG hB hx
  obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun x => D.lam 0 x ⬝ᵥ G x) (𝓝[>] D.p 0) (𝓝 a) := by
    rcases Nat.eq_zero_or_pos D.K with h0 | h0
    · have hl := h.last
      have key := fun x (hx : x ∈ Set.Ioi (D.p D.K)) => h.le_far hG hB hx
      have key' := fun x (hx : x ∈ Set.Ioi (D.p D.K)) => h.hasDerivAt hG le_rfl (hfar ▸ hx)
      rw [h0] at hl key key'
      refine exists_tendsto_right (b := D.p 0 + 1) (K := |D.ε 0 ⬝ᵥ D.B 0| / D.p 0 ^ 2)
        (lt_add_one _) (fun x hx => key' x hx.1) fun x hx => (key x hx.1).trans ?_
      have h2 : D.p 0 ≤ x := hx.1.le
      gcongr
      exact le_abs_self _
    · exact exists_tendsto_right (h.mono 0 h0)
        (fun x hx => h.hasDerivAt hG (Nat.zero_le _) (hfin 0 h0 ▸ hx))
        fun x hx => h.le_fin hG hB h0 hx
  refine ⟨a, c, ha, hc, ?_⟩
  have key : ∀ k ≤ D.K, ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) ∧
      |a - L| ≤ ∑ k ∈ Finset.range k, (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨a, ha, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      obtain ⟨R, L', h3, h4, h5⟩ := h.joint k (by omega) G hG hB
      have h6 := abs_sub_le_of_limits (h.mono k (by omega))
        (fun x hx => h.hasDerivAt hG (k := k) (by omega) (hfin k (by omega) ▸ hx))
        (fun x hx => h.le_fin hG hB (by omega) hx) h1 h3
      refine ⟨L', h4, ?_⟩
      rw [Finset.sum_range_succ]
      have e1 := abs_sub_le a L L'
      have e2 := abs_sub_le L R L'
      rw [abs_sub_comm] at h6
      linarith
  obtain ⟨L, h1, h2⟩ := key D.K le_rfl
  have h3 := abs_sub_le_far (K := D.ε D.K ⬝ᵥ D.B D.K) h.last
    (fun x hx => h.hasDerivAt hG le_rfl (hfar ▸ hx)) (fun x hx => h.le_far hG hB hx) h1 hc
  have e1 := abs_sub_le a L c
  rw [totalLegs]
  linarith

end CheckedOffFinite

/-- A row whose legs contain no singular point. -/
theorem checkedOffFinite_of_checked {D : RowData ι} (h : Checked D e m) : CheckedOffFinite D e m :=
  ⟨h.pos, h.last, h.mono, h.deriv, ⟨∅, fun k hk x hx _ => h.reg k hk x hx,
    fun k hk x hx _ => h.residual k hk x hx, fun x hx _ => h.far x hx⟩, h.joint⟩

end

/-- **All finite checks of a stored row without a target.** The points `p` of `endsTest` may be any
list, for example the point `1` only; the singular points `bad` of the system may lie inside the
legs. -/
theorem checkedOffFinite_of_stored {D : Stored} {N : ℕ} {p : List (ℕ × ℕ)} (h : D.endsTest p = true)
    (hS : incrs D.sys = true) {bad : Finset ℝ}
    (hc : ∀ i : Fin N, ∀ y : ℝ, 0 < y → y ∉ bad → evp (eqLead D.sys i) y ≠ 0)
    (hF : ∀ k < D.K, Stored.FinChecks N D.cs (D.leg k)) (hL : ∀ k < D.K, D.legTest k = true)
    (hF' : Stored.FarChecks N D.cs D.far) (hL' : D.farTests N = true)
    (hJ : ∀ k < D.K, (D.row N).JointOk (eqE D.sys) (eqM D.sys) k) :
    CheckedOffFinite (D.row N) (eqE D.sys) (eqM D.sys) := by
  have hpos (k : ℕ) (y : ℝ) (hy : y ∈ (D.row N).leg k) : 0 < y := by
    unfold RowData.leg at hy
    split_ifs at hy with h1
    · exact (Stored.x_nonneg k).trans_lt hy.1
    · exact (Stored.x_nonneg k).trans_lt hy
  have h1 := Stored.one_le_last h
  refine ⟨Stored.x_nonneg 0, one_pos.trans_le (by exact_mod_cast h1 : (1 : ℝ) ≤ D.x D.K),
      Stored.ends_mono h,
    fun k hk y hy => ?_, ⟨bad, fun k _ y hy hb s => hc s.1 y (hpos k y hy) hb, fun k hk y hy hb =>
      Stored.residual hk (hF k hk) (hL k hk) hy (leadMat_mul_eq hS fun i =>
          hc i y (hpos k y hy) hb),
    fun y hy hb => Stored.residual_far hF' h1 hL' hy
      (leadMat_mul_eq hS fun i => hc i y (hpos D.K y hy) hb)⟩, hJ⟩
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact Stored.deriv hk (hF k hk) (hL k hk) hy
  · exact Stored.deriv_far hF' h1 hy

end QED.FourLoop.Passage
