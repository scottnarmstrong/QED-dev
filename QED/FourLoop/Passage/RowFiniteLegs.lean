/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowSingularPoints
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Rows whose last leg is not used, and joints of rows with different functions
-/

open Finset Filter Topology Matrix Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.Passage.Packed (Head terms rowQ)

@[expose] public section

namespace QED.FourLoop.Passage

section

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {e : ι → ℝ → ℝ}
  {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ} {p ρ ρ' : ℝ}

/-- **The jump of a row at a point `p`**, for one solution `G` and any two rows `f`, `f'` that have
limits. This is `Legs.jointOk_jump` without legs and bounds, and with any remainder `w` in the
identity of the finite parts: `L - L'` is the coefficient of the order `N` of `w · G`. The rows `f`
and `f'` may come from two different systems, if both are written for the same functions `G`. -/
theorem jump_eq_tcoef (hG : Solution e m G) (hp : 0 < p) {Q : κ → Term ι} {Q' : κ' → Term ι}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (he : ∀ i, AnalyticAt ℝ (e i) p)
    {f f' rho rho' : ℝ → ι → ℝ} (hrho : Tendsto rho (𝓝[<] p) (𝓝 0))
    (hrho' : Tendsto rho' (𝓝[>] p) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝[<] p, f x = rho x + ∑ t, (Q t).val ρ p x)
    (hf' : ∀ᶠ x in 𝓝[>] p, f' x = rho' x + ∑ t, (Q' t).val ρ' p x)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hQ' : ∀ t, AnalyticAt ℝ (Q' t).q p)
    (hs : ∀ t, (Q t).s ≤ 1) (hs' : ∀ t, (Q' t).s ≤ 1) {N : ℕ}
    (hN : ∀ t, (Q t).s = 0 → (Q t).b = 0 → (Q t).a ≤ N)
    (hN' : ∀ t, (Q' t).s = 0 → (Q' t).b = 0 → (Q' t).a ≤ N) {y w : ℝ → ι → ℝ}
    (hy : AnalyticAt ℝ y p) (hw : AnalyticAt ℝ w p)
    (hD : ∀ᶠ x in 𝓝 p, ∀ i, finPart Q p N x i - finPart Q' p N x i =
      adjRow e m p N y x i + w x i) {L L' : ℝ}
    (hL : Tendsto (fun x => f x ⬝ᵥ G x) (𝓝[<] p) (𝓝 L))
    (hL' : Tendsto (fun x => f' x ⬝ᵥ G x) (𝓝[>] p) (𝓝 L')) : L - L' =
        tcoef p N (fun x => w x ⬝ᵥ G x) := by
  have hG' := hG.smooth _ hp
  have e1 := limit_side (σ := -1) (by simp) hρ hG' hQ hs (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ).mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ * y := mul_pos hρ hy
      simpa using this⟩) nhdsWithin_le_nhds hf hrho hL
  have e2 := limit_side (σ := 1) (by simp) hρ' hG' hQ' hs' (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ').mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ' * y := mul_pos hρ' hy
      simpa using this⟩) nhdsWithin_le_nhds hf' hrho' hL'
  obtain ⟨a1, f1⟩ := coef_eq_tcoef hG' hQ hN
  obtain ⟨a2, f2⟩ := coef_eq_tcoef hG' hQ' hN'
  have hA := analyticAt_dot hw hG'
  rw [e1, e2, f1, f2, ← tcoef_sub a1 a2, ← sub_eq_zero, ← tcoef_sub (a1.fun_sub a2) hA,
    ← tcoef_adjRow hG hp he (N := N) hy]
  refine tcoef_congr ?_
  filter_upwards [hD] with x h4
  rw [← sub_dotProduct, sub_eq_iff_eq_add]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, h4 i]
  ring

/-- The same with a remainder that is small at `p`: `L - L' = w p · G p`. -/
theorem jump_eq_dot (hG : Solution e m G) (hp : 0 < p) {Q : κ → Term ι} {Q' : κ' → Term ι}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (he : ∀ i, AnalyticAt ℝ (e i) p)
    {f f' rho rho' : ℝ → ι → ℝ} (hrho : Tendsto rho (𝓝[<] p) (𝓝 0))
    (hrho' : Tendsto rho' (𝓝[>] p) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝[<] p, f x = rho x + ∑ t, (Q t).val ρ p x)
    (hf' : ∀ᶠ x in 𝓝[>] p, f' x = rho' x + ∑ t, (Q' t).val ρ' p x)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hQ' : ∀ t, AnalyticAt ℝ (Q' t).q p)
    (hs : ∀ t, (Q t).s ≤ 1) (hs' : ∀ t, (Q' t).s ≤ 1) {N : ℕ}
    (hN : ∀ t, (Q t).s = 0 → (Q t).b = 0 → (Q t).a ≤ N)
    (hN' : ∀ t, (Q' t).s = 0 → (Q' t).b = 0 → (Q' t).a ≤ N) {y w : ℝ → ι → ℝ}
    (hy : AnalyticAt ℝ y p) (hw : AnalyticAt ℝ w p)
    (hD : ∀ᶠ x in 𝓝 p, ∀ i, finPart Q p N x i - finPart Q' p N x i =
      adjRow e m p N y x i + (x - p) ^ N * w x i) {L L' : ℝ}
    (hL : Tendsto (fun x => f x ⬝ᵥ G x) (𝓝[<] p) (𝓝 L))
    (hL' : Tendsto (fun x => f' x ⬝ᵥ G x) (𝓝[>] p) (𝓝 L')) : L - L' = w p ⬝ᵥ G p := by
  have hG' := hG.smooth _ hp
  rw [jump_eq_tcoef hG hp hρ hρ' he hrho hrho' hf hf' hQ hQ' hs hs' hN hN' hy
    (w := fun x i => (x - p) ^ N * w x i)
    (analyticAt_pi_iff.2 fun i => by have := analyticAt_pi_iff.1 hw i; fun_prop) hD hL hL']
  have h4 := tcoef_add_pow_mul (n := 0) (analyticAt_dot hw hG') N
  rw [zero_add, tcoef_zero] at h4
  rw [← h4]
  refine congrArg _ (funext fun x => ?_)
  simp only [dotProduct, mul_sum, mul_assoc]

/-- The coefficient for a remainder with the coefficients `r i k`. -/
theorem tcoef_remainder_dot (hG : AnalyticAt ℝ G p) {N : ℕ} {r : ι → ℕ → ℝ} {w : ℝ → ι → ℝ}
    (hw : AnalyticAt ℝ w p) : tcoef p N (fun x => (fun i => ∑ k ∈ range (N + 1),
      r i k * (x - p) ^ k + (x - p) ^ (N + 1) * w x i) ⬝ᵥ G x) =
    ∑ i, ∑ k ∈ range (N + 1), r i k * tcoef p (N - k) fun x => G x i := by
  have hG' := analyticAt_pi_iff.1 hG
  have hw' := analyticAt_pi_iff.1 hw
  have h1 : (fun x => (fun i => ∑ k ∈ range (N + 1),
      r i k * (x - p) ^ k + (x - p) ^ (N + 1) * w x i) ⬝ᵥ G x) = fun x => ∑ i,
      (∑ k ∈ range (N + 1), r i k * ((x - p) ^ k * G x i) +
        (x - p) ^ (N + 1) * (w x i * G x i)) := by
    funext x
    refine sum_congr rfl fun i _ => ?_
    change (_ + _) * _ = _
    rw [add_mul, sum_mul]
    exact congrArg₂ _ (sum_congr rfl fun k _ => mul_assoc _ _ _) (mul_assoc _ _ _)
  have h2 (i : ι) (k : ℕ) : AnalyticAt ℝ (fun x => r i k * ((x - p) ^ k * G x i)) p := by
    have := hG' i; fun_prop
  have h3 (i : ι) : AnalyticAt ℝ (fun x => (x - p) ^ (N + 1) * (w x i * G x i)) p := by
    have := hG' i; have := hw' i; fun_prop
  have h4 (i : ι) : AnalyticAt ℝ (fun x => ∑ k ∈ range (N + 1),
      r i k * ((x - p) ^ k * G x i)) p := Finset.analyticAt_fun_sum _ fun k _ => h2 i k
  rw [h1, tcoef_sum fun i _ => (h4 i).fun_add (h3 i)]
  refine sum_congr rfl fun i _ => ?_
  rw [tcoef_add (h4 i) (h3 i), tcoef_sum fun k _ => h2 i k]
  have h5 : tcoef p N (fun x => (x - p) ^ (N + 1) * (w x i * G x i)) = 0 := by
    have h6 : AnalyticAt ℝ (fun x => (x - p) * (w x i * G x i)) p := by
      have := hG' i; have := hw' i; fun_prop
    have h7 := tcoef_add_pow_mul (n := 0) h6 N
    rw [zero_add, tcoef_zero, sub_self, zero_mul] at h7
    rw [← h7]
    exact congrArg _ (funext fun x => by ring)
  rw [h5, add_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [tcoef_const_mul]
  have h8 := tcoef_add_pow_mul (n := N - k) (hG' i) k
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hk))] at h8
  rw [h8]

/-- The bounds of a function on the legs `0, …, n`. -/
def BoundedUpTo (D : RowData ι) (n : ℕ) (G : ℝ → ι → ℝ) : Prop :=
  ∀ k ≤ n, ∀ x ∈ D.leg k, ∀ i, |G x i| ≤ D.B k i

/-- **A joint inside a row that ends with the leg `n`**: `RowData.JointOk` with the bounds of the
legs `0, …, n` only. -/
def JointUpTo (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (n k : ℕ) : Prop :=
  ∀ G, Solution e m G → BoundedUpTo D n G → ∃ L L',
    Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[<] D.p (k + 1)) (𝓝 L) ∧
    Tendsto (fun x => D.lam (k + 1) x ⬝ᵥ G x) (𝓝[>] D.p (k + 1)) (𝓝 L') ∧ |L - L'| ≤ D.δ (k + 1)

/-- The finite checks on the legs `0, …, n`, without the joints. The equations and the residuals
are asked only outside a finite set: the systems of the rows have singular points inside the legs.
-/
structure LegsUpTo (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (n : ℕ) : Prop where
  le : n < D.K
  pos : 0 ≤ D.p 0
  mono : ∀ k ≤ n, D.p k < D.p (k + 1)
  deriv : ∀ k ≤ n, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  off : ∃ bad : Finset ℝ, (∀ k ≤ n, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, e i x ≠ 0) ∧
    ∀ k ≤ n, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i

namespace LegsUpTo

variable {D : RowData ι} {n : ℕ}

/-- Each of the legs `0, …, n` is finite. -/
theorem leg_eq (h : LegsUpTo D e m n) {k : ℕ} (hk : k ≤ n) :
    D.leg k = Set.Ioo (D.p k) (D.p (k + 1)) := ite_eq_left (hk.trans_lt h.le)

/-- The points between the legs are not negative. -/
theorem p_nonneg (h : LegsUpTo D e m n) : ∀ k ≤ n, 0 ≤ D.p k := by
  intro k
  induction k with
  | zero => exact fun _ => h.pos
  | succ k ih => exact fun hk => (ih (by omega)).trans (h.mono k (by omega)).le

/-- The end of each leg is positive. -/
theorem p_pos (h : LegsUpTo D e m n) {k : ℕ} (hk : k ≤ n) : 0 < D.p (k + 1) :=
  (h.p_nonneg k hk).trans_lt (h.mono k hk)

/-- On each leg the product of the row and a solution is differentiable. -/
theorem hasDerivAt (h : LegsUpTo D e m n) (hG : Solution e m G) {k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (D.p k) (D.p (k + 1))) : HasDerivAt (fun x => D.lam k x ⬝ᵥ G x)
      (_root_.deriv (fun x => D.lam k x ⬝ᵥ G x) x) x :=
  hasDerivAt_dot_solution hG ((h.p_nonneg k hk).trans_lt hx.1) (h.deriv k hk x (h.leg_eq hk ▸ hx))

/-- The bound of the derivative on a leg. -/
theorem residual_le (h : LegsUpTo D e m n) (hG : Solution e m G) (hB : BoundedUpTo D n G) {k : ℕ}
    (hk : k ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (D.p k) (D.p (k + 1))) :
    |_root_.deriv (fun x => D.lam k x ⬝ᵥ G x) x| ≤ D.ε k ⬝ᵥ D.B k := by
  obtain ⟨bad, h1, h2⟩ := h.off
  refine abs_le_of_hasDerivAt_off_finite (b := fun _ => D.ε k ⬝ᵥ D.B k) isOpen_Ioo bad.finite_toSet
    (fun y hy => h.hasDerivAt hG hk hy) continuousOn_const (fun y hy hb => ?_) hx
  have hy' : y ∈ D.leg k := h.leg_eq hk ▸ hy
  rw [deriv_dot_solution hG ((h.p_nonneg k hk).trans_lt hy.1) (h1 k hk y hy' hb)
      (h.deriv k hk y hy')]
  exact abs_dot_le (h2 k hk y hy' hb) (hB k hk y hy')

/-- The product of the row and a solution has a limit at the end of each leg. -/
theorem exists_left (h : LegsUpTo D e m n) (hG : Solution e m G) (hB : BoundedUpTo D n G) {k : ℕ}
    (hk : k ≤ n) : ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[<] D.p (k + 1)) (𝓝 L) :=
  exists_tendsto_left (h.mono k hk) (fun _ hx => h.hasDerivAt hG hk hx)
    fun _ hx => h.residual_le hG hB hk hx

/-- The product of the row and a solution has a limit at the beginning of each leg. -/
theorem exists_right (h : LegsUpTo D e m n) (hG : Solution e m G) (hB : BoundedUpTo D n G) {k : ℕ}
    (hk : k ≤ n) : ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) :=
  exists_tendsto_right (h.mono k hk) (fun _ hx => h.hasDerivAt hG hk hx)
    fun _ hx => h.residual_le hG hB hk hx

/-- The bounds hold at the first point of a leg. -/
theorem bound_left (h : LegsUpTo D e m n) (hG : Solution e m G) (hB : BoundedUpTo D n G) {k : ℕ}
    (hk : k ≤ n) (hp : 0 < D.p k) (i : ι) : |G (D.p k) i| ≤ D.B k i := by
  have h4 : Tendsto (fun x => |G x i|) (𝓝[>] D.p k) (𝓝 |G (D.p k) i|) :=
    ((tendsto_pi_nhds.1 (hG.smooth _ hp).continuousAt.tendsto i).mono_left nhdsWithin_le_nhds).abs
  refine le_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsGT (h.mono k hk)] with x hx
  exact hB k hk x (h.leg_eq hk ▸ hx) i

/-- The bounds hold at the last point of a leg. -/
theorem bound_right (h : LegsUpTo D e m n) (hG : Solution e m G) (hB : BoundedUpTo D n G) {k : ℕ}
    (hk : k ≤ n) (i : ι) : |G (D.p (k + 1)) i| ≤ D.B k i := by
  have h4 : Tendsto (fun x => |G x i|) (𝓝[<] D.p (k + 1)) (𝓝 |G (D.p (k + 1)) i|) :=
    ((tendsto_pi_nhds.1 (hG.smooth _ (h.p_pos hk)).continuousAt.tendsto i).mono_left
      nhdsWithin_le_nhds).abs
  refine le_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsLT (h.mono k hk)] with x hx
  exact hB k hk x (h.leg_eq hk ▸ hx) i

end LegsUpTo

end

/-! ### Stored rows -/

section Stored

variable {D : Stored} {N n : ℕ}

/-- The test of the error at a joint bounds the sum over the functions. -/
theorem dot_bound_le_of_errTest (h1 : n < D.K) {k : ℕ} (hk : k ≤ n) {η : ℕ → ℚ}
    (he : D.errTest N k η = true) :
    (fun s : Ord fun _ : Fin N => 0 => (η s.1 : ℝ)) ⬝ᵥ (D.row N).B k ≤ (D.row N).δ k := by
  refine le_trans (le_of_eq (congrArg _ (funext fun s => ?_))) (Stored.err_le he)
  rw [RowData.bound, ite_eq_left (show k < (D.row N).K from hk.trans_lt h1), mul_one]

/-- **An ordinary joint**, `RowJoint.jointTest`. -/
theorem jointUpTo_of_continuous (hl : LegsUpTo (D.row N) (eqE D.sys) (eqM D.sys) n) {k D' P m : ℕ}
    {hs : List (ℕ × ℕ)} (hk : k < n)
    (h : jointTest 1 D.cs D' P (D.pt (k + 1)).1 (D.pt (k + 1)).2 m
      (finEnds (D.leg k) (D.leg (k + 1))) hs = true)
    (ht : D.jointTests N (k + 1) P hs = true) : JointUpTo (D.row N) (eqE D.sys) (eqM D.sys) n k :=
        by
  intro G hG hB
  obtain ⟨h1, h2, -⟩ := Stored.jointTests_sound ht
  obtain ⟨-, -, h3, h4, h5⟩ := jointTest_fin (o := fun _ : Fin N => 0) h h1 h2
  have hK := hl.le
  have hk' : k < D.K := hk.trans hK
  have hk'' : k + 1 < D.K := lt_of_le_of_lt hk hK
  have hp := hl.p_pos hk.le
  have hG' := (hG.smooth _ hp).continuousAt.tendsto
  have key {l : Filter ℝ} (hl' : l ≤ 𝓝 ((D.row N).p (k + 1))) {u : ℝ → Ord (fun _ : Fin N => 0) → ℝ}
      (hu : ContinuousAt u ((D.row N).p (k + 1))) :
      Tendsto (fun x => u x ⬝ᵥ G x) l (𝓝 (u ((D.row N).p (k + 1)) ⬝ᵥ G ((D.row N).p (k + 1)))) :=
    hG.tendsto_row hp hl' (hu.tendsto.mono_left hl')
  have hpt := Stored.p_eq (D := D) (N := N) (k + 1)
  rw [← hpt] at h3 h4 h5
  refine ⟨_, _, by rw [Stored.lam_fin hk']; exact key nhdsWithin_le_nhds h3,
    by rw [Stored.lam_fin hk'']; exact key nhdsWithin_le_nhds h4, ?_⟩
  rw [← sub_dotProduct]
  refine (abs_dot_le h5 (hl.bound_left hG hB hk hp)).trans ?_
  have h6 := Stored.jointTests_sound ht
  refine le_trans (le_of_eq (congrArg _ (funext fun s => ?_))) h6.2.2
  rw [RowData.bound, ite_eq_left (show k + 1 < (D.row N).K from hk''), mul_one]

/-- **A joint at a singular point where the row jumps**: `Stored.joint_jump` with the same tests,
for the legs `0, …, n` only. -/
theorem jointUpTo_of_jump {C₀ Q R R' n' d K m₁ m₂ : ℕ} {T : Tab}
    (hl : LegsUpTo (D.row N) (eqE D.sys) (eqM D.sys) n) {k : ℕ} (hS : incrs D.sys = true)
    (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true) (hk : k < n)
    (hp : D.pt (k + 1) = (C₀, Q)) (hQ : 0 < Q) (hn : 0 < n')
    (hB : Stored.centred C₀ Q R (D.leg k) = true)
        (hB' : Stored.centred C₀ Q R' (D.leg (k + 1)) = true)
    (hF : Stored.FinChecks N D.cs (D.leg k)) (hF' : Stored.FinChecks N D.cs (D.leg (k + 1)))
    (hP : polesOk K (heads (D.leg k)) = true) (hP' : polesOk K (heads (D.leg (k + 1))) = true)
    (ht : headTests N D.sys m₁ T n' (D.leg k) 1 = true)
    (ht' : headTests N D.sys m₁ T n' (D.leg (k + 1)) (1 + (heads (D.leg k)).length) = true)
    (hj : ∀ i < N, jumpTest D.sys T C₀ Q d K (heads (D.leg k)) (heads (D.leg (k + 1))) N i = true)
    (he : D.errTest N (k + 1) (jumpEta D.sys T C₀ Q d K (heads (D.leg k))
      (heads (D.leg (k + 1))) n') = true) : JointUpTo (D.row N) (eqE D.sys) (eqM D.sys) n k := by
  intro G hG hB₀
  obtain ⟨L, hL⟩ := hl.exists_left hG hB₀ hk.le
  obtain ⟨L', hL'⟩ := hl.exists_right hG hB₀ hk
  refine ⟨L, L', hL, hL', ?_⟩
  have hk1 : k < D.K := hk.trans hl.le
  have hk2 : k + 1 < D.K := lt_of_le_of_lt hk hl.le
  obtain ⟨b1, b2, b3⟩ := Stored.centred_sound hB
  obtain ⟨_, b4, b5⟩ := Stored.centred_sound hB'
  rw [withCols_eq] at h1
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR : (0 : ℝ) < R := by exact_mod_cast b2
  have hR' : (0 : ℝ) < R' := by exact_mod_cast b4
  have hpt : (D.row N).p (k + 1) = C₀ / Q := by rw [Stored.p_eq, hp]
  have hr := tendsto_rest (o := fun _ : Fin N => 0) h1 hn
    (fun B hB => ⟨(hF.sound B hB).1, b3 B hB⟩) ht
  have hr' := tendsto_rest (o := fun _ : Fin N => 0) h1 hn
    (fun B hB => ⟨(hF'.sound B hB).1, b5 B hB⟩) ht'
  rw [← hpt] at hr hr'
  have hw : ∀ s : Ord (fun _ : Fin N => 0), |aeval (Q * (D.row N).p (k + 1) - C₀ : ℝ)
      (divX^[K] (jumpDiff D.sys T C₀ Q d K (heads (D.leg k)) (heads (D.leg (k + 1))) s.1)) /
        (n' * Q ^ (d + 1))| ≤ (jumpEta D.sys T C₀ Q d K (heads (D.leg k))
          (heads (D.leg (k + 1))) n' s.1 : ℝ) := fun s => by
    refine le_of_eq ?_
    rw [hpt, mul_div_cancel₀ _ hQ'.ne', sub_self, jumpEta, jumpCf_eq, ← coeff_iterate_divX K,
      abs_div, abs_of_pos (show (0 : ℝ) < n' * Q ^ (d + 1) by positivity)]
    push_cast
    congr 2
    rw [← coeff_zero_eq_aeval_zero']
    simp
  have key := jump_eq_dot hG (hl.p_pos hk.le) (N := K)
    (Q := terms T C₀ Q n' 1 (heads (D.leg k)))
    (Q' := terms T C₀ Q n' (1 + (heads (D.leg k)).length) (heads (D.leg (k + 1))))
    (y := jumpRow T C₀ Q n') (w := fun x s => aeval (Q * x - C₀ : ℝ) (divX^[K] (jumpDiff D.sys T C₀
      Q d K (heads (D.leg k)) (heads (D.leg (k + 1))) s.1)) / (n' * Q ^ (d + 1)))
    (div_pos hR hQ') (div_pos hR' hQ')
    (fun s => Packed.analyticAt_evp' _) (hr.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
    (hr'.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx))
    (f := (D.row N).lam k) (f' := (D.row N).lam (k + 1)) (.of_forall fun x => by
      rw [Stored.lam_fin hk1]; exact (sub_add_cancel _ _).symm)
    (.of_forall fun x => by rw [Stored.lam_fin hk2]; exact (sub_add_cancel _ _).symm)
    (fun t => Packed.analyticAt_terms _ _ _)
    (fun t => Packed.analyticAt_terms _ _ _) (fun t => (polesOk_sound hP t).1)
    (fun t => (polesOk_sound hP' t).1) (fun t => (polesOk_sound hP t).2)
    (fun t => (polesOk_sound hP' t).2) (analyticAt_jumpRow _)
    (analyticAt_pi_iff.2 fun s => AnalyticAt.div_const
      (AnalyticAt.aeval_polynomial (by fun_prop) _))
    (.of_forall fun x s => by rw [hpt]; exact jump_eq hS hQ hn hP hP' hj x s) hL hL'
  rw [key]
  exact (abs_dot_le hw (hl.bound_left hG hB₀ hk (hl.p_pos hk.le))).trans
    (dot_bound_le_of_errTest hl.le hk he)

/-- The bounds of a row without a target contain those of its finite legs. -/
theorem boundedUpTo_of_bounded {ι : Type*} [Fintype ι] {D : RowData ι} {G : ℝ → ι → ℝ}
    (h : D.Bounded G) (hn : n < D.K) :
    BoundedUpTo D n G := fun k hk x hx i => (h k (by omega) x hx i).trans_eq (by
  rw [RowData.bound, ite_eq_left (by omega : k < D.K), mul_one])

/-- **A joint inside the finite legs of a row that goes to infinity**, from
`jointUpTo_of_continuous` or `jointUpTo_of_jump`. The joint with the last leg is
`Stored.joint_far`; it needs no regular legs. -/
theorem JointUpTo.jointOk {ι : Type*} [Fintype ι] {D : RowData ι} {e : ι → ℝ → ℝ}
    {m : ι → ι → ℝ → ℝ} {k : ℕ}
    (h : JointUpTo D e m n k) (hn : n < D.K) : D.JointOk e m k :=
  fun G hG hB => h G hG (boundedUpTo_of_bounded hB hn)

end Stored

end QED.FourLoop.Passage
