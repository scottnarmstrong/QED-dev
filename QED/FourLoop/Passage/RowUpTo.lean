/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowFiniteLegs

/-!
# A change of the functions of a system, and rows that end at a point
-/

open Finset Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

/-! ### The change of the functions -/

section Change

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
  {e' : ι' → ℝ → ℝ} {m' : ι' → ι' → ℝ → ℝ} {bad : Finset ℝ} {G G' : ℝ → ι → ℝ}

/-- A function that agrees with a solution for positive arguments is a solution. -/
theorem solution_congr (h : Solution e m G) (hG : ∀ x, 0 < x → G' x = G x) :
    Solution e m G' := by
  have h1 (x : ℝ) (hx : 0 < x) : G' =ᶠ[𝓝 x] G := (eventually_gt_nhds hx).mono hG
  refine ⟨fun x hx => (h.smooth x hx).congr (h1 x hx).symm, fun x hx i => ?_⟩
  rw [(h1 x hx).deriv_eq, hG x hx]
  exact h.eqn x hx i

/-- **The change of the functions**: if `G` solves the system `e`, `m`, then `H = S G` solves the
system `e'`, `m'` as soon as `S' + S A = A' S` outside a finite set. The matrix `S` need not be
square: the functions of `H` are combinations of some of the functions of `G`. -/
theorem solution_mulVec (hG : Solution e m G) (hc : Coeffs e m bad) (hc' : Coeffs e' m' bad)
    {S : ℝ → Matrix ι' ι ℝ} (hS : ∀ i j, AnalyticOnNhd ℝ (fun x => S x i j) (Set.Ioi 0))
    (h : ∀ x, 0 < x → x ∉ bad → ∀ i j, deriv (fun x => S x i j) x + (S x * mat e m x) i j =
      (mat e' m' x * S x) i j) : Solution e' m' fun x => S x *ᵥ G x := by
  have hGi (x : ℝ) (hx : 0 < x) (j : ι) : AnalyticAt ℝ (fun x => G x j) x :=
    analyticAt_pi_iff.1 (hG.smooth x hx) j
  refine solution_of_hasDerivAt hc' (fun x hx => analyticAt_pi_iff.2 fun i =>
    Finset.analyticAt_fun_sum _ fun j _ => (hS i j x hx).mul (hGi x hx j)) fun x hx hb => ?_
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 := hasDerivAt_pi.1 (hG.hasDerivAt hc hx hb)
  have h2 : HasDerivAt (fun x => ∑ j, S x i j * G x j)
      (∑ j, (deriv (fun x => S x i j) x * G x j + S x i j * (mat e m x *ᵥ G x) j)) x :=
    HasDerivAt.fun_sum fun j _ => (hS i j x hx).differentiableAt.hasDerivAt.mul (h1 j)
  refine h2.congr_deriv ?_
  rw [mulVec_mulVec]
  have h3 : ∑ j, S x i j * (mat e m x *ᵥ G x) j = ∑ j, (S x * mat e m x) i j * G x j := by
    change S x i ⬝ᵥ (mat e m x *ᵥ G x) = ((S x * mat e m x) *ᵥ G x) i
    rw [← mulVec_mulVec]; rfl
  rw [sum_add_distrib, h3, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, h x hx hb i j]

end Change

/-! ### A row that ends at a point -/

section Left

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ}

/-- **All finite checks of a row on the legs `0, …, n`**, which end at `D.p (n + 1)`. Nothing is
asked of the leg behind this point, in particular no bound of the functions there. -/
structure CheckedUpTo (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (n : ℕ) : Prop where
  le : n < D.K
  pos : 0 ≤ D.p 0
  mono : ∀ k ≤ n, D.p k < D.p (k + 1)
  deriv : ∀ k ≤ n, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  /-- the equations and the residuals, outside a finite set: the systems have singular points inside
the legs -/
  off : ∃ bad : Finset ℝ, (∀ k ≤ n, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, e i x ≠ 0) ∧
    ∀ k ≤ n, ∀ x ∈ D.leg k, x ∉ bad → ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i
  joint : ∀ k < n, ∀ G, Solution e m G →
    (∀ k ≤ n, ∀ x ∈ D.leg k, ∀ i, |G x i| ≤ D.B k i) → ∃ L L',
      Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[<] D.p (k + 1)) (𝓝 L) ∧
      Tendsto (fun x => D.lam (k + 1) x ⬝ᵥ G x) (𝓝[>] D.p (k + 1)) (𝓝 L') ∧
      |L - L'| ≤ D.δ (k + 1)

/-- The legs of a stored row without the joints: the input of `jointUpTo_of_continuous` and
`jointUpTo_of_jump`, which give the joints in the form `hJ` of `checkedUpTo_of_stored`. -/
theorem legsUpTo_of_stored {D : Stored} {N n : ℕ} (hn : n + 1 = D.K) {p : List (ℕ × ℕ)}
    (h : D.endsTest p = true) (hS : incrs D.sys = true) {bad : Finset ℝ}
    (hc : ∀ i : Fin N, ∀ y : ℝ, 0 < y → y ∉ bad → evp (eqLead D.sys i) y ≠ 0)
    (hF : ∀ k < D.K, Stored.FinChecks N D.cs (D.leg k)) (hL : ∀ k < D.K, D.legTest k = true) :
    LegsUpTo (D.row N) (eqE D.sys) (eqM D.sys) n := by
  have hK (k : ℕ) (hk : k ≤ n) : k < D.K := by omega
  have hpos (k : ℕ) (y : ℝ) (hy : y ∈ (D.row N).leg k) : 0 < y := by
    unfold RowData.leg at hy
    split_ifs at hy with h1
    · exact (Stored.x_nonneg k).trans_lt hy.1
    · exact (Stored.x_nonneg k).trans_lt hy
  exact ⟨hK n le_rfl, Stored.x_nonneg 0, fun k hk => Stored.ends_mono h k (hK k hk),
    fun k hk y hy => Stored.deriv (hK k hk) (hF k (hK k hk)) (hL k (hK k hk)) hy,
    ⟨bad, fun k _ y hy hb s => hc s.1 y (hpos k y hy) hb, fun k hk y hy hb =>
      Stored.residual (hK k hk) (hF k (hK k hk)) (hL k (hK k hk)) hy
        (leadMat_mul_eq hS fun i => hc i y (hpos k y hy) hb)⟩⟩

/-- The checks of a row from its legs and its joints. -/
theorem LegsUpTo.checked {D : RowData ι} {n : ℕ}
    (h : LegsUpTo D e m n) (hJ : ∀ k < n, JointUpTo D e m n k) : CheckedUpTo D e m n :=
  ⟨h.le, h.pos, h.mono, h.deriv, h.off, hJ⟩

/-- **The same for a stored row** whose last finite leg is `n`: the tests are those of
`Stored.checked` without the leg at infinity. The bounds in the joints are those of the finite legs
only. -/
theorem checkedUpTo_of_stored {D : Stored} {N n : ℕ} (hn : n + 1 = D.K) {p : List (ℕ × ℕ)}
    (h : D.endsTest p = true) (hS : incrs D.sys = true) {bad : Finset ℝ}
    (hc : ∀ i : Fin N, ∀ y : ℝ, 0 < y → y ∉ bad → evp (eqLead D.sys i) y ≠ 0)
    (hF : ∀ k < D.K, Stored.FinChecks N D.cs (D.leg k)) (hL : ∀ k < D.K, D.legTest k = true)
    (hJ : ∀ k < n, ∀ G, Solution (eqE D.sys) (eqM D.sys) G →
      (∀ k ≤ n, ∀ x ∈ (D.row N).leg k, ∀ i, |G x i| ≤ (D.row N).B k i) → ∃ L L',
        Tendsto (fun x => (D.row N).lam k x ⬝ᵥ G x) (𝓝[<] (D.row N).p (k + 1)) (𝓝 L) ∧
        Tendsto (fun x => (D.row N).lam (k + 1) x ⬝ᵥ G x) (𝓝[>] (D.row N).p (k + 1)) (𝓝 L') ∧
        |L - L'| ≤ (D.row N).δ (k + 1)) :
    CheckedUpTo (D.row N) (eqE D.sys) (eqM D.sys) n :=
  (legsUpTo_of_stored hn h hS hc hF hL).checked hJ

/-- The errors of the legs `0, …, n` and of the joints between them. -/
noncomputable def errorUpTo (D : RowData ι) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) +
    D.ε n ⬝ᵥ D.B n * (D.p (n + 1) - D.p n)

/-- **The two ends of a row that ends at a point.** Both limits exist and differ at most by the
errors. -/
theorem exists_ends_upTo {D : RowData ι} {n : ℕ} (h : CheckedUpTo D e m n) (hG : Solution e m G)
    (hB : ∀ k ≤ n, ∀ x ∈ D.leg k, ∀ i, |G x i| ≤ D.B k i) : ∃ a L,
    Tendsto (fun x => D.lam 0 x ⬝ᵥ G x) (𝓝[>] D.p 0) (𝓝 a) ∧
    Tendsto (fun x => D.lam n x ⬝ᵥ G x) (𝓝[<] D.p (n + 1)) (𝓝 L) ∧ |a - L| ≤ errorUpTo D n := by
  have hn := h.le
  have hleg (k : ℕ) (hk : k ≤ n) : D.leg k = Set.Ioo (D.p k) (D.p (k + 1)) :=
    ite_eq_left (by omega : k < D.K)
  have hp : ∀ k ≤ n, 0 ≤ D.p k := by
    intro k
    induction k with
    | zero => exact fun _ => h.pos
    | succ k ih => exact fun hk => (ih (by omega)).trans (h.mono k (by omega)).le
  have hl : LegsUpTo D e m n := ⟨h.le, h.pos, h.mono, h.deriv, h.off⟩
  have hd := fun (k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : x ∈ Set.Ioo (D.p k) (D.p (k + 1))) =>
      hl.hasDerivAt hG hk hx
  have hr := fun (k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : x ∈ Set.Ioo (D.p k) (D.p (k + 1))) =>
      hl.residual_le hG hB hk hx
  obtain ⟨a, ha⟩ := exists_tendsto_right (h.mono 0 (Nat.zero_le _)) (hd 0 (Nat.zero_le _))
    (hr 0 (Nat.zero_le _))
  have key : ∀ k ≤ n, ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) ∧
      |a - L| ≤ ∑ k ∈ range k, (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨a, ha, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      obtain ⟨R, L', h3, h4, h5⟩ := h.joint k (by omega) G hG hB
      have h6 := abs_sub_le_of_limits (h.mono k (by omega)) (hd k (by omega))
          (hr k (by omega)) h1 h3
      refine ⟨L', h4, ?_⟩
      rw [sum_range_succ]
      have e1 := abs_sub_le a L L'
      have e2 := abs_sub_le L R L'
      rw [abs_sub_comm] at h6
      linarith
  obtain ⟨L, h1, h2⟩ := key n le_rfl
  obtain ⟨R, h3⟩ := exists_tendsto_left (h.mono n le_rfl) (hd n le_rfl) (hr n le_rfl)
  refine ⟨a, R, ha, h3, ?_⟩
  have h6 := abs_sub_le_of_limits (h.mono n le_rfl) (hd n le_rfl) (hr n le_rfl) h1 h3
  rw [abs_sub_comm] at h6
  have e1 := abs_sub_le a L R
  rw [errorUpTo]
  linarith

end Left

end QED.FourLoop.Passage
