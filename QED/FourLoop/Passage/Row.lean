/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.System
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One value of a solution from one row

`G` is a solution of a linear system for `x > 0` that is analytic there, also at the singular points
of the system. The number `t₀ ⬝ᵥ G p₀` is wanted. A row `lam` that nearly solves the adjoint system
has a product `lam ⬝ᵥ G` that is nearly constant. The path from `p₀` to infinity is divided into
legs, with a row on each of them (`RowData`). At the points between two legs, for example at the
singular points, the rows on both sides need to agree only on analytic solutions.

`RowData.Passed.near`: if the row on the last leg, applied to `G`, tends to `c` at infinity, then
the number differs from `c` at most by the sum `RowData.total` of the errors.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix Asymptotics

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ}

/-- The mean value theorem with one-sided limits at both ends. -/
theorem abs_sub_le_of_limits {φ φ' : ℝ → ℝ} {a b K L L' : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioo a b, |φ' x| ≤ K)
    (hl : Tendsto φ (𝓝[>] a) (𝓝 L)) (hr : Tendsto φ (𝓝[<] b) (𝓝 L')) :
    |L' - L| ≤ K * (b - a) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => |φ p.2 - φ p.1|) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 |L' - L|) :=
    ((hr.comp tendsto_snd).sub (hl.comp tendsto_fst)).abs
  have h2 : Tendsto (fun p : ℝ × ℝ => K * |p.2 - p.1|) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 (K * |b - a|)) := by
    have h3 : Tendsto (fun p : ℝ × ℝ => p.2 - p.1) (𝓝[>] a ×ˢ 𝓝[<] b) (𝓝 (b - a)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd).sub
        ((tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst)
    exact h3.abs.const_mul K
  rw [abs_of_pos (sub_pos.2 hab)] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hab) (Ioo_mem_nhdsLT hab)] with p hp
  have := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h x hx).hasDerivWithinAt) hK hp.1 hp.2
  simpa [Real.norm_eq_abs] using this

/-- The derivative of the row applied to the solution is the residual applied to it. -/
theorem Solution.hasDerivAt_row (hG : Solution e m G) {lam : ℝ → ι → ℝ} {lam' : ι → ℝ}
    {x : ℝ} (hx : 0 < x) (he : ∀ i, e i x ≠ 0) (hl : HasDerivAt lam lam' x) :
    HasDerivAt (fun y => lam y ⬝ᵥ G y) ((lam' + lam x ᵥ* mat e m x) ⬝ᵥ G x) x := by
  have h1 : HasDerivAt G (mat e m x *ᵥ G x) x := by
    refine (hG.smooth x hx).differentiableAt.hasDerivAt.congr_deriv (funext fun i => ?_)
    simp only [mulVec, dotProduct, mat, of_apply, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hG.eqn x hx i, mul_div_cancel_left₀ _ (he i)]
  refine (HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.1 hl i).mul
    (hasDerivAt_pi.1 h1 i))).congr_deriv ?_
  rw [Finset.sum_add_distrib, add_dotProduct, ← dotProduct_mulVec]
  rfl

theorem abs_dot_le {u v ε B : ι → ℝ} (hu : ∀ i, |u i| ≤ ε i) (hv : ∀ i, |v i| ≤ B i) :
    |u ⬝ᵥ v| ≤ ε ⬝ᵥ B :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i)))

/-- **The data of the row.** The points `p 0 < p 1 < ... < p K` start at the target `x₁ = p 0`; the
leg `k < K` is the interval from `p k` to `p (k + 1)`, and the last leg `K` goes from `p K` to
infinity. `lam k` is the row on the leg `k`, and `lam' k` its derivative. `ε k` bounds the residual
of the row and `B k` the functions on the leg; on the last leg the function `i` may grow like
`x ^ a i`, and its residual decays like `x ^ (-a i - 2)`. `δ k` is the error at the point `p k`. -/
structure RowData (ι : Type*) where
  K : ℕ
  p : ℕ → ℝ
  lam : ℕ → ℝ → ι → ℝ
  lam' : ℕ → ℝ → ι → ℝ
  ε : ℕ → ι → ℝ
  B : ℕ → ι → ℝ
  a : ι → ℤ
  δ : ℕ → ℝ

namespace RowData

variable (D : RowData ι)

/-- The points of the leg `k`. -/
def leg (k : ℕ) : Set ℝ := if k < D.K then Ioo (D.p k) (D.p (k + 1)) else Ioi (D.p k)

/-- The bound of the function `i` at the point `x` of the leg `k`: a constant, and on the last leg a
constant times the power `a i` of `x`. -/
noncomputable def bound (k : ℕ) (x : ℝ) (i : ι) : ℝ :=
  D.B k i * if k < D.K then 1 else x ^ D.a i

/-- **The bounds of the functions on the legs.** -/
def Bounded (G : ℝ → ι → ℝ) : Prop := ∀ k ≤ D.K, ∀ x ∈ D.leg k, ∀ i, |G x i| ≤ D.bound k x i

/-- **The end at the target**: the row on the first leg tends to `t₀`, up to rows that vanish on all
smooth solutions with the bounds. `Φ` is a further condition on the values of the solution at the
target, for example linear relations that hold only there. -/
def EndOk (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (t₀ : ι → ℝ) (Φ : (ι → ℝ) → Prop) : Prop :=
  ∀ G, Solution e m G → D.Bounded G → Φ (G (D.p 0)) → ∃ L,
    Tendsto (fun x => D.lam 0 x ⬝ᵥ G x) (𝓝[>] D.p 0) (𝓝 L) ∧
    |t₀ ⬝ᵥ G (D.p 0) - L| ≤ D.δ 0

/-- **The joint at the point `p (k + 1)`**, ordinary or singular: the rows on both sides have limits
on every smooth solution with the bounds, which differ by at most `δ (k + 1)`. -/
def JointOk (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ G, Solution e m G → D.Bounded G → ∃ L L',
    Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[<] D.p (k + 1)) (𝓝 L) ∧
    Tendsto (fun x => D.lam (k + 1) x ⬝ᵥ G x) (𝓝[>] D.p (k + 1)) (𝓝 L') ∧ |L - L'| ≤ D.δ (k + 1)

/-- **All finite checks of the row.** They do not contain the functions. -/
structure Passed (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (t₀ : ι → ℝ) (Φ : (ι → ℝ) → Prop) :
    Prop where
  pos : 0 < D.p 0
  mono : ∀ k < D.K, D.p k < D.p (k + 1)
  reg : ∀ k ≤ D.K, ∀ x ∈ D.leg k, ∀ i, e i x ≠ 0
  deriv : ∀ k ≤ D.K, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  residual : ∀ k < D.K, ∀ x ∈ D.leg k, ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i
  far : ∀ x ∈ D.leg D.K, ∀ i,
    |(D.lam' D.K x + D.lam D.K x ᵥ* mat e m x) i| ≤ D.ε D.K i / x ^ D.a i / x ^ 2
  endOk : D.EndOk e m t₀ Φ
  joint : ∀ k < D.K, D.JointOk e m k

/-- The sum of all errors. -/
noncomputable def total : ℝ := D.δ 0 + ∑ k ∈ Finset.range D.K,
  (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) + D.ε D.K ⬝ᵥ D.B D.K / D.p D.K

end RowData

variable {D : RowData ι} {t₀ : ι → ℝ}

theorem RowData.Passed.p_pos {Φ : (ι → ℝ) → Prop} (h : D.Passed e m t₀ Φ) : ∀ k ≤ D.K, 0 < D.p k
  | 0, _ => h.pos
  | k + 1, hk => (h.p_pos k (by omega)).trans (h.mono k (by omega))

/-- **The last leg.** -/
theorem abs_sub_le_far {φ φ' : ℝ → ℝ} {a K L c : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ Ioi a, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioi a, |φ' x| ≤ K / x ^ 2)
    (hl : Tendsto φ (𝓝[>] a) (𝓝 L)) (hr : Tendsto φ atTop (𝓝 c)) : |L - c| ≤ K / a := by
  have h1 : Tendsto (fun y : ℝ => φ y⁻¹) (𝓝[>] 0) (𝓝 c) := hr.comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun y : ℝ => φ y⁻¹) (𝓝[<] a⁻¹) (𝓝 L) := by
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (continuousAt_inv₀ (inv_ne_zero ha.ne')).tendsto
      rw [inv_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 ha)] with y hy
      exact (lt_inv_comm₀ ha hy.1).2 hy.2
  have h3 := abs_sub_le_of_limits (φ' := fun y => φ' y⁻¹ * (-(y ^ 2)⁻¹)) (K := K) (inv_pos.2 ha)
    (fun y hy => (h y⁻¹ ((lt_inv_comm₀ ha hy.1).2 hy.2)).comp y (hasDerivAt_inv hy.1.ne'))
    (fun y hy => ?_) h1 h2
  · simpa [div_eq_mul_inv] using h3
  · have h4 := hK y⁻¹ ((lt_inv_comm₀ ha hy.1).2 hy.2)
    have h5 : 0 < y ^ 2 := pow_pos hy.1 2
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos h5, ← div_eq_mul_inv, div_le_iff₀ h5]
    simpa [div_eq_mul_inv] using h4

/-- **The number from one row.** If the row on the last leg, applied to the solution, tends to
`c` at infinity, then the target is `c` up to the sum of the errors. -/
theorem RowData.Passed.near {Φ : (ι → ℝ) → Prop} (h : D.Passed e m t₀ Φ) (hG : Solution e m G)
    (hB : D.Bounded G) (hΦ : Φ (G (D.p 0))) {c : ℝ}
    (hc : Tendsto (fun x => D.lam D.K x ⬝ᵥ G x) atTop (𝓝 c)) :
    |t₀ ⬝ᵥ G (D.p 0) - c| ≤ D.total := by
  have hd (k : ℕ) (hk : k ≤ D.K) (x : ℝ) (hx : x ∈ D.leg k) := hG.hasDerivAt_row
    ((h.p_pos k hk).trans (by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx]))
    (h.reg k hk x hx) (h.deriv k hk x hx)
  -- the limits from the right
  have key : ∀ k ≤ D.K, ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) ∧
      |t₀ ⬝ᵥ G (D.p 0) - L| ≤ D.δ 0 + ∑ k ∈ Finset.range k,
        (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => by simpa using h.endOk G hG hB hΦ
    | succ k ih =>
      intro hk
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      obtain ⟨R, L', h3, h4, h5⟩ := h.joint k (by omega) G hG hB
      have hleg : D.leg k = Ioo (D.p k) (D.p (k + 1)) := ite_eq_left (by omega : k < D.K)
      have h6 := abs_sub_le_of_limits (h.mono k (by omega))
        (fun x hx => hd k (by omega) x (hleg ▸ hx))
        (fun x hx => abs_dot_le (h.residual k (by omega) x (hleg ▸ hx))
          fun i => (hB k (by omega) x (hleg ▸ hx) i).trans_eq (by
            rw [RowData.bound, ite_eq_left (by omega : k < D.K), mul_one])) h1 h3
      refine ⟨L', h4, ?_⟩
      rw [Finset.sum_range_succ]
      have e1 := abs_sub_le (t₀ ⬝ᵥ G (D.p 0)) L L'
      have e2 := abs_sub_le L R L'
      rw [abs_sub_comm] at h6
      linarith
  obtain ⟨L, h1, h2⟩ := key D.K le_rfl
  have hleg : D.leg D.K = Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
  have h3 := abs_sub_le_far (K := D.ε D.K ⬝ᵥ D.B D.K) (h.p_pos D.K le_rfl)
    (fun x hx => hd D.K le_rfl x (hleg ▸ hx)) (fun x hx => ?_) h1 hc
  · have e1 := abs_sub_le (t₀ ⬝ᵥ G (D.p 0)) L c
    rw [RowData.total]
    linarith
  · refine (abs_dot_le (h.far x (hleg ▸ hx)) (hB D.K le_rfl x (hleg ▸ hx))).trans_eq ?_
    simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : x ^ D.a i ≠ 0 := zpow_ne_zero _ ((h.p_pos D.K le_rfl).trans hx).ne'
    rw [RowData.bound, ite_eq_right (lt_irrefl _)]
    field_simp

end QED.FourLoop.Passage
