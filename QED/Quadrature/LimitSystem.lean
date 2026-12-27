/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limits of solutions of linear systems from one observed component

Let `F n` solve `F' = A n F + r n` on an open interval `I`, where `A n → A` and `r n → 0`
locally uniformly along a filter. Assume that one linear functional `o` of `F n`, the
observation, converges locally uniformly to `U`. Put `c 0 = o` and `c (k + 1) = q k (c k' + c k
A)` near one point `s₀`, with scalar functions `q k`. If the functionals `c 0 s₀, …, c (m - 1)
s₀` separate points, then `F n` converges locally uniformly to a solution of `F' = A F` with the
observation `U`, and this solution is unique. This file has the estimates (`exists_bound_at`,
`uniformCauchy`); the result is in `LimitSystemResult`.

No bound of `F n` is assumed. The proof is direct: if `g' = A g + ρ` with bounded `g`, small `ρ`
and small observation, then `c k g → 0` at each point near `s₀` (`row_step`), so `g s₀` is small,
and `g` is small by Gronwall's inequality. This is applied to `F n` divided by the norm of
`F n s₀`, which gives the bound, and to the differences `F n - F n'`.
-/

@[expose] public section

open Set Filter Topology
namespace QED.Quadrature.LimitSystem

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  {p : Filter ι} {J : Set ℝ} {a b s₀ : ℝ}

/-! ### Uniformly small families -/

/-- The family `h` tends to zero uniformly on `J`. -/
def Small (p : Filter ι) (J : Set ℝ) (h : ι → ℝ → G) : Prop :=
  ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ J, ‖h n s‖ ≤ ε

theorem small_iff {h : ι → ℝ → G} : Small p J h ↔ TendstoUniformlyOn h 0 p J := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro H ε hε
    filter_upwards [H (ε / 2) (by positivity)] with n hn s hs
    rw [Pi.zero_apply, dist_zero_left]
    linarith [hn s hs]
  · intro H ε hε
    filter_upwards [H ε hε] with n hn s hs
    have := hn s hs
    rw [Pi.zero_apply, dist_zero_left] at this
    exact this.le

/-- A family which is bounded by a multiple of a small family. -/
theorem Small.of_le {H : Type*} [NormedAddCommGroup H] {h : ι → ℝ → G} {h' : ι → ℝ → H}
    (hh : Small p J h) {C : ℝ} (hC : ∀ᶠ n in p, ∀ s ∈ J, ‖h' n s‖ ≤ C * ‖h n s‖) :
    Small p J h' := by
  intro ε hε
  have hC' : 0 < |C| + 1 := by positivity
  filter_upwards [hh (ε / (|C| + 1)) (by positivity), hC] with n h₁ h₂ s hs
  calc ‖h' n s‖ ≤ C * ‖h n s‖ := h₂ s hs
    _ ≤ (|C| + 1) * ‖h n s‖ := by
      gcongr
      linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) := by gcongr; exact h₁ s hs
    _ = ε := by field_simp

theorem Small.add {h h' : ι → ℝ → G} (H : Small p J h) (H' : Small p J h') :
    Small p J fun n s => h n s + h' n s := by
  intro ε hε
  filter_upwards [H (ε / 2) (by positivity), H' (ε / 2) (by positivity)] with n h₁ h₂ s hs
  linarith [norm_add_le (h n s) (h' n s), h₁ s hs, h₂ s hs]

/-- The differences of a small family. -/
theorem Small.pair {h : ι → ℝ → G} (H : Small p J h) :
    Small (p ×ˢ p) J fun n s => h n.1 s - h n.2 s := by
  intro ε hε
  have h₁ := H (ε / 2) (by positivity)
  filter_upwards [h₁.prod_mk h₁] with n hn s hs
  linarith [norm_sub_le (h n.1 s) (h n.2 s), hn.1 s hs, hn.2 s hs]

/-- A continuous function on a compact interval is bounded by a positive number. -/
theorem exists_bound {h : ℝ → G} (hh : ContinuousOn h (Icc a b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc a b, ‖h s‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  exact ⟨max 1 C, le_max_left _ _, fun s hs => (hC s hs).trans (le_max_right _ _)⟩

/-! ### Gronwall's inequality in both directions -/

theorem gronwall_right {g g' : ℝ → E} {K σ : ℝ} (hK : 1 ≤ K) (hσ : 0 ≤ σ)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hb : ∀ s ∈ Icc a b, ‖g' s‖ ≤ K * ‖g s‖ + σ) :
    ∀ s ∈ Icc a b, ‖g s‖ ≤ (‖g a‖ + σ) * Real.exp (K * (b - a)) := by
  intro s hs
  have h₁ := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g a‖)
    (fun x hx => (hg x hx).continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) le_rfl (fun x hx => hb x (Ico_subset_Icc_self hx)) s hs
  refine h₁.trans ?_
  rw [gronwallBound_of_K_ne_0 (by linarith)]
  have h₂ : Real.exp (K * (s - a)) ≤ Real.exp (K * (b - a)) := by
    gcongr
    exact hs.2
  have h₃ : 1 ≤ Real.exp (K * (s - a)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by linarith [hs.1]))
  have h₄ : σ / K ≤ σ := div_le_self hσ hK
  have h₅ : σ / K * (Real.exp (K * (s - a)) - 1) ≤ σ * Real.exp (K * (b - a)) :=
    mul_le_mul h₄ (by linarith) (by linarith) hσ
  have h₆ : ‖g a‖ * Real.exp (K * (s - a)) ≤ ‖g a‖ * Real.exp (K * (b - a)) := by gcongr
  dsimp only
  linarith

/-- A solution with a small error is bounded by its value at one point, to both sides. -/
theorem gronwall_both {g g' : ℝ → E} {K σ : ℝ} (hK : 1 ≤ K) (hσ : 0 ≤ σ) (hs₀ : s₀ ∈ Icc a b)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hb : ∀ s ∈ Icc a b, ‖g' s‖ ≤ K * ‖g s‖ + σ) :
    ∀ s ∈ Icc a b, ‖g s‖ ≤ (‖g s₀‖ + σ) * Real.exp (K * (b - a)) := by
  intro s hs
  have hexp : ∀ x ≤ b - a, (‖g s₀‖ + σ) * Real.exp (K * x) ≤
      (‖g s₀‖ + σ) * Real.exp (K * (b - a)) := fun x hx => by gcongr
  rcases le_total s₀ s with h | h
  · have hsub : Icc s₀ b ⊆ Icc a b := Icc_subset_Icc_left hs₀.1
    exact (gronwall_right hK hσ (fun x hx => (hg x (hsub hx)).mono hsub)
      (fun x hx => hb x (hsub hx)) s ⟨h, hs.2⟩).trans (hexp _ (by linarith [hs₀.1]))
  · have hm : ∀ x ∈ Icc (-s₀) (-a), -x ∈ Icc a b := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1, hs₀.2]⟩
    have h₁ := gronwall_right (a := -s₀) (b := -a) (g := fun x => g (-x))
      (g' := fun x => -g' (-x)) hK hσ (fun x hx => by
        have h₂ := (hg (-x) (hm x hx)).scomp x ((hasDerivWithinAt_id x (Icc (-s₀) (-a))).neg)
          (fun y hy => hm y hy)
        simpa [Function.comp_def] using h₂)
      (fun x hx => by rw [norm_neg]; exact hb (-x) (hm x hx)) (-s)
      ⟨by linarith, by linarith [hs.1]⟩
    simp only [neg_neg] at h₁
    exact h₁.trans (hexp _ (by linarith [hs₀.2]))

/-! ### The rows -/

/-- The data of the rows near `s₀`: `c 0` is the observation `o`, and
`c (k + 1) = q k (c k' + c k A)` for `k + 1 < m`, where `d k` is the derivative of `c k`. The
factors `q k` can be used to clear denominators. -/
structure Rows (s₀ : ℝ) (A : ℝ → E →L[ℝ] E) (m : ℕ) (o : ℝ → E →L[ℝ] ℝ)
    (c d : ℕ → ℝ → E →L[ℝ] ℝ) (q : ℕ → ℝ → ℝ) : Prop where
  first : ∀ᶠ s in 𝓝 s₀, c 0 s = o s
  deriv : ∀ k, k + 1 < m → ∀ᶠ s in 𝓝 s₀, HasDerivAt (c k) (d k s) s
  next : ∀ k, k + 1 < m → ∀ᶠ s in 𝓝 s₀, c (k + 1) s = q k s • (d k s + (c k s).comp (A s))

variable {I : Set ℝ} {A : ℝ → E →L[ℝ] E} {m : ℕ} {o : ℝ → E →L[ℝ] ℝ}
  {c d : ℕ → ℝ → E →L[ℝ] ℝ} {q : ℕ → ℝ → ℝ}

/-- **One row more**: if `γ g → 0` at all points near `x`, then `(γ' + γ A) g → 0` at `x`. -/
theorem row_step {x : ℝ} (hx : x ∈ Ioo a b) (hA : ContinuousOn A (Icc a b)) {g ρ : ι → ℝ → E}
    (hg : ∀ᶠ n in p, ∀ s ∈ Icc a b, HasDerivWithinAt (g n) (A s (g n s) + ρ n s) (Icc a b) s)
    (hρ : Small p (Icc a b) ρ) {B : ℝ} (hB : ∀ᶠ n in p, ∀ s ∈ Icc a b, ‖g n s‖ ≤ B)
    {γ : ℝ → E →L[ℝ] ℝ} {δ : E →L[ℝ] ℝ} (hγ : HasDerivAt γ δ x)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (fun n => γ y (g n y)) p (𝓝 0)) :
    Tendsto (fun n => (δ + (γ x).comp (A x)) (g n x)) p (𝓝 0) := by
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  obtain ⟨CA, hCA₁, hCA⟩ := exists_bound hA
  set B' := |B| + 1 with hB'
  have hB'₀ : 0 < B' := by positivity
  set L := CA * B' + 1 with hL
  have hL₀ : 0 < L := by positivity
  set K := B' + ‖γ x‖ * (B' + CA * L + 1) + ‖δ‖ * L with hK
  have hK₀ : 0 < K := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (4 * K) with hη
  have hη₀ : 0 < η := by positivity
  -- a point `y` close to `x`
  have hAx : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ ≤ η := by
    have h₁ := (hA.continuousAt (Icc_mem_nhds hx.1 hx.2))
    filter_upwards [Metric.tendsto_nhds.1 h₁ η hη₀] with y hy
    rw [← dist_eq_norm]
    exact hy.le
  have hγx : ∀ᶠ y in 𝓝 x, ‖γ y - γ x - (y - x) • δ‖ ≤ η * ‖y - x‖ :=
    (hasDerivAt_iff_isLittleO.1 hγ).def hη₀
  obtain ⟨τ, hτ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hAx.and hγx).and (h.and (Ioo_mem_nhds hx.1 hx.2)))
  set y := x + min (τ / 2) η with hy
  have hτ' : 0 < min (τ / 2) η := lt_min (by positivity) hη₀
  have hyx : y - x = min (τ / 2) η := by rw [hy]; ring
  have hyx₀ : 0 < y - x := by rw [hyx]; exact hτ'
  have hyη : y - x ≤ η := by rw [hyx]; exact min_le_right _ _
  have hyτ : y - x < τ := by rw [hyx]; exact (min_le_left _ _).trans_lt (by linarith)
  have hball : ∀ z ∈ Icc x y, z ∈ Metric.ball x τ := fun z hz => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  have hyy : y ∈ Icc x y := ⟨by linarith, le_rfl⟩
  have hxx : x ∈ Icc x y := ⟨le_rfl, by linarith⟩
  have hsub : Icc x y ⊆ Icc a b := fun z hz => Ioo_subset_Icc_self (hb z (hball z hz)).2.2
  have hhy := (hb y (hball y hyy)).2.1
  have hhx := (hb x (hball x hxx)).2.1
  have hγy := (hb y (hball y hyy)).1.2
  rw [Real.norm_of_nonneg hyx₀.le] at hγy
  have hσ : 0 < ε / 8 * (y - x) := by positivity
  filter_upwards [hg, hB, hρ 1 one_pos, hρ η hη₀, Metric.tendsto_nhds.1 hhy _ hσ,
    Metric.tendsto_nhds.1 hhx _ hσ] with n hn hB h₁ h₂ h₃ h₄
  rw [dist_zero_right] at h₃ h₄ ⊢
  have hgB : ∀ s ∈ Icc a b, ‖g n s‖ ≤ B' := fun s hs =>
    (hB s hs).trans (by linarith [le_abs_self B])
  have hlip : ∀ z ∈ Icc x y, ‖g n z - g n x‖ ≤ L * (y - x) := fun z hz => by
    have h₅ : ‖g n z - g n x‖ ≤ L * ‖z - x‖ := by
      refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hn (fun s hs => ?_) hxI
        (hsub hz)
      have h₆ : ‖A s (g n s)‖ ≤ CA * B' :=
        ((A s).le_of_opNorm_le (hCA s hs) _).trans (by gcongr; exact hgB s hs)
      linarith [norm_add_le (A s (g n s)) (ρ n s), h₁ s hs]
    refine h₅.trans ?_
    rw [Real.norm_of_nonneg (by linarith [hz.1])]
    gcongr
    exact hz.2
  -- the increment of `g n`
  have hinc : ‖g n y - g n x - (y - x) • A x (g n x)‖ ≤ (B' + CA * L + 1) * η * (y - x) := by
    have h₅ := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => g n z - z • A x (g n x))
      (f' := fun z => A z (g n z) + ρ n z - (1 : ℝ) • A x (g n x))
      (C := (B' + CA * L + 1) * η) (fun z hz => ((hn z (hsub hz)).mono hsub).sub
        ((hasDerivWithinAt_id z _).smul_const (A x (g n x)))) (fun z hz => by
        have e₁ : A z (g n z) + ρ n z - (1 : ℝ) • A x (g n x) =
            (A z - A x) (g n z) + A x (g n z - g n x) + ρ n z := by
          rw [one_smul, sub_apply, map_sub]; abel
        have h₆ : ‖(A z - A x) (g n z)‖ ≤ η * B' :=
          ((A z - A x).le_of_opNorm_le (hb z (hball z hz)).1.1 _).trans
            (by gcongr; exact hgB z (hsub hz))
        have h₇ : ‖A x (g n z - g n x)‖ ≤ CA * (L * η) :=
          ((A x).le_of_opNorm_le (hCA x hxI) _).trans
            (by gcongr; exact (hlip z hz).trans (by gcongr))
        rw [e₁]
        have h₈ := norm_add₃_le (a := (A z - A x) (g n z)) (b := A x (g n z - g n x))
          (c := ρ n z)
        linarith [h₂ z (hsub hz)]) hxx hyy
    rw [Real.norm_of_nonneg hyx₀.le] at h₅
    have e₂ : g n y - g n x - (y - x) • A x (g n x) =
        g n y - y • A x (g n x) - (g n x - x • A x (g n x)) := by
      rw [sub_smul]; abel
    rw [e₂]
    exact h₅
  -- the identity for the row
  have e₃ : (y - x) * (δ + (γ x).comp (A x)) (g n x) = γ y (g n y) - γ x (g n x) -
      (γ y - γ x - (y - x) • δ) (g n y) - γ x (g n y - g n x - (y - x) • A x (g n x)) -
      (y - x) * δ (g n y - g n x) := by
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub,
      map_smul, smul_eq_mul]
    ring
  have b₁ : ‖(γ y - γ x - (y - x) • δ) (g n y)‖ ≤ η * (y - x) * B' :=
    (ContinuousLinearMap.le_of_opNorm_le _ hγy _).trans (by gcongr; exact hgB y (hsub hyy))
  have b₂ : ‖γ x (g n y - g n x - (y - x) • A x (g n x))‖ ≤
      ‖γ x‖ * ((B' + CA * L + 1) * η * (y - x)) := (γ x).le_opNorm_of_le hinc
  have b₃ : ‖(y - x) * δ (g n y - g n x)‖ ≤ (y - x) * (‖δ‖ * (L * η)) := by
    rw [norm_mul, Real.norm_of_nonneg hyx₀.le]
    gcongr
    exact δ.le_opNorm_of_le ((hlip y hyy).trans (by gcongr))
  have hKη : K * η = ε / 4 := by rw [hη]; field_simp
  have b₄ : (y - x) * ‖(δ + (γ x).comp (A x)) (g n x)‖ ≤ (y - x) * (ε / 2) := by
    calc _ = ‖(y - x) * (δ + (γ x).comp (A x)) (g n x)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hyx₀.le]
      _ ≤ ε / 8 * (y - x) + ε / 8 * (y - x) + η * (y - x) * B' +
          ‖γ x‖ * ((B' + CA * L + 1) * η * (y - x)) + (y - x) * (‖δ‖ * (L * η)) := by
        rw [e₃]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add h₃.le h₄.le)) b₁)) b₂)) b₃)
      _ = (y - x) * (ε / 4 + K * η) := by rw [hK]; ring
      _ = (y - x) * (ε / 2) := by rw [hKη]; ring
  have := le_of_mul_le_mul_left b₄ hyx₀
  linarith

/-- **The key step**: a bounded family of solutions with small errors and small observation is
small. -/
theorem small_solution [FiniteDimensional ℝ E] (hs₀ : s₀ ∈ Ioo a b)
    (hJ : Icc a b ⊆ I) (hA : ContinuousOn A I) (R : Rows s₀ A m o c d q)
    (hsep : ∀ x : E, (∀ k < m, c k s₀ x = 0) → x = 0) {g ρ : ι → ℝ → E}
    (hg : ∀ᶠ n in p, ∀ s ∈ Icc a b, HasDerivWithinAt (g n) (A s (g n s) + ρ n s) (Icc a b) s)
    (hρ : Small p (Icc a b) ρ) {B : ℝ} (hB : ∀ᶠ n in p, ∀ s ∈ Icc a b, ‖g n s‖ ≤ B)
    (hc : Small p (Icc a b) fun n s => o s (g n s)) : Small p (Icc a b) g := by
  have hs₀' : s₀ ∈ Icc a b := Ioo_subset_Icc_self hs₀
  have hrow : ∀ k < m, ∀ᶠ x in 𝓝 s₀, Tendsto (fun n => c k x (g n x)) p (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      filter_upwards [R.first, Ioo_mem_nhds hs₀.1 hs₀.2] with x h₁ h₂
      rw [h₁, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hc (ε / 2) (by positivity)] with n hn
      rw [dist_zero_right]
      linarith [hn x (Ioo_subset_Icc_self h₂)]
    | succ k ih =>
      intro hk
      filter_upwards [(ih (by omega)).eventually_nhds, R.deriv k hk, R.next k hk,
        Ioo_mem_nhds hs₀.1 hs₀.2] with x h₁ h₂ h₃ h₄
      have h₅ := (row_step h₄ (hA.mono hJ) hg hρ hB h₂ h₁).const_mul (q k x)
      rw [mul_zero] at h₅
      simpa only [h₃, smul_apply, smul_eq_mul] using h₅
  -- the rows at `s₀` control the value there
  let T : E →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun k => (c k s₀).toLinearMap
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => hsep x fun k hk => ?_
    exact congrFun hx ⟨k, hk⟩
  obtain ⟨K, hK₀, hK⟩ := T.exists_antilipschitzWith hT
  have hT₂ : ∀ x : E, ‖x‖ ≤ K * ‖T x‖ := fun x => by
    have := hK.le_mul_dist x 0
    simpa using this
  obtain ⟨CA, hCA₁, hCA⟩ := exists_bound (hA.mono hJ)
  set M := Real.exp (CA * (b - a)) with hM
  have hM₀ : 0 < M := Real.exp_pos _
  intro ε hε
  have hK₀' : (0 : ℝ) < K := by exact_mod_cast hK₀
  have h₁ : ∀ᶠ n in p, ∀ k : Fin m, ‖c k s₀ (g n s₀)‖ ≤ ε / (2 * M * K) :=
    eventually_all.2 fun k => by
      filter_upwards [Metric.tendsto_nhds.1 (hrow k k.2).self_of_nhds (ε / (2 * M * K))
        (by positivity)] with n hn
      rw [dist_zero_right] at hn
      exact hn.le
  filter_upwards [h₁, hg, hρ (ε / (2 * M)) (by positivity)] with n h₁ hg hρ s hs
  have h₂ : ‖g n s₀‖ ≤ ε / (2 * M) := by
    refine (hT₂ _).trans ?_
    calc (K : ℝ) * ‖T (g n s₀)‖ ≤ K * (ε / (2 * M * K)) := by
          gcongr
          exact (pi_norm_le_iff_of_nonneg (by positivity)).2 h₁
      _ = ε / (2 * M) := by field_simp
  refine (gronwall_both (σ := ε / (2 * M)) hCA₁ (by positivity) hs₀' hg (fun x hx => ?_) s
    hs).trans ?_
  · exact (norm_add_le _ _).trans (add_le_add ((A x).le_of_opNorm_le (hCA x hx) _) (hρ x hx))
  · calc _ ≤ (ε / (2 * M) + ε / (2 * M)) * M := by gcongr
      _ = ε := by field_simp; ring

/-! ### The limit -/

/-- The hypotheses for the limit: `F n` solves the system `A n` up to the error `r n`, and the
observation `o` of `F n` converges to `U`. -/
structure Approximates (p : Filter ι) (I : Set ℝ) (A : ℝ → E →L[ℝ] E) (o : ℝ → E →L[ℝ] ℝ)
    (An : ι → ℝ → E →L[ℝ] E) (r F : ι → ℝ → E) (U : ℝ → ℝ) : Prop where
  solves : ∀ᶠ n in p, ∀ s ∈ I, HasDerivAt (F n) (An n s (F n s) + r n s) s
  system : TendstoLocallyUniformlyOn An A p I
  error : TendstoLocallyUniformlyOn r 0 p I
  observed : TendstoLocallyUniformlyOn (fun n s => o s (F n s)) U p I

variable {An : ι → ℝ → E →L[ℝ] E} {r F : ι → ℝ → E} {U : ℝ → ℝ}

theorem small_of_locally {h : ι → ℝ → G} {h₀ : ℝ → G} (hJ : Icc a b ⊆ I)
    (H : TendstoLocallyUniformlyOn h h₀ p I) : Small p (Icc a b) fun n s => h n s - h₀ s := by
  have h₁ := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
    (H.mono hJ)
  rw [Metric.tendstoUniformlyOn_iff] at h₁
  intro ε hε
  filter_upwards [h₁ ε hε] with n hn s hs
  rw [← dist_eq_norm, dist_comm]
  exact (hn s hs).le

/-- **The bound**: the values of `F n` at one point are bounded. -/
theorem exists_bound_at [FiniteDimensional ℝ E] (hs₀ : s₀ ∈ Ioo a b)
    (hJ : Icc a b ⊆ I) (hA : ContinuousOn A I) (R : Rows s₀ A m o c d q)
    (hsep : ∀ x : E, (∀ k < m, c k s₀ x = 0) → x = 0) (hU : ContinuousOn U I)
    (H : Approximates p I A o An r F U) : ∃ B : ℝ, ∀ᶠ n in p, ‖F n s₀‖ ≤ B := by
  by_contra hcon
  push Not at hcon
  -- the filter along which the values tend to infinity
  set p' := p ⊓ comap (fun n => ‖F n s₀‖) atTop with hp'
  have hne : NeBot p' := by
    rw [hp', neBot_inf_comap_iff_map, inf_neBot_iff_frequently_right]
    intro P hP
    obtain ⟨B, hB⟩ := eventually_atTop.1 hP
    exact frequently_map.2 ((hcon B).mono fun n hn => hB _ hn.le)
  have hle : p' ≤ p := inf_le_left
  have htop : Tendsto (fun n => ‖F n s₀‖) p' atTop := tendsto_comap.mono_left inf_le_right
  have hAs := small_of_locally hJ H.system
  have hrs : Small p (Icc a b) r := by simpa using small_of_locally hJ H.error
  have hos := small_of_locally hJ H.observed
  obtain ⟨CA, hCA₁, hCA⟩ := exists_bound (hA.mono hJ)
  obtain ⟨CU, hCU₁, hCU⟩ := exists_bound (hU.mono hJ)
  set M := Real.exp ((CA + 1) * (b - a)) with hM
  -- the quotients
  let g : ι → ℝ → E := fun n s => ‖F n s₀‖⁻¹ • F n s
  let ρ : ι → ℝ → E := fun n s => (An n s - A s) (g n s) + ‖F n s₀‖⁻¹ • r n s
  have hinv : ∀ᶠ n in p', 0 < ‖F n s₀‖⁻¹ ∧ ‖F n s₀‖⁻¹ ≤ 1 := by
    filter_upwards [htop.eventually_ge_atTop 1] with n hn
    exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hn⟩
  have hg : ∀ᶠ n in p', ∀ s ∈ Icc a b,
      HasDerivWithinAt (g n) (A s (g n s) + ρ n s) (Icc a b) s := by
    filter_upwards [hle H.solves] with n hn s hs
    refine ((hn s (hJ hs)).const_smul ‖F n s₀‖⁻¹).hasDerivWithinAt.congr_deriv ?_
    simp only [g, ρ, sub_apply, map_smul, smul_add, smul_sub]
    abel
  have hB : ∀ᶠ n in p', ∀ s ∈ Icc a b, ‖g n s‖ ≤ (1 + 1) * M := by
    filter_upwards [hle H.solves, hle (hAs 1 one_pos), hle (hrs 1 one_pos), hinv]
      with n hn h₁ h₂ h₃ s hs
    have h₄ := gronwall_both (g := g n) (g' := fun s => An n s (g n s) + ‖F n s₀‖⁻¹ • r n s)
      (K := CA + 1) (σ := 1) (by linarith) zero_le_one (Ioo_subset_Icc_self hs₀) (fun x hx => by
        refine ((hn x (hJ hx)).const_smul ‖F n s₀‖⁻¹).hasDerivWithinAt.congr_deriv ?_
        simp only [g, map_smul, smul_add]) (fun x hx => by
        have h₅ : ‖An n x‖ ≤ CA + 1 := by
          have := norm_add_le (An n x - A x) (A x)
          rw [sub_add_cancel] at this
          linarith [h₁ x hx, hCA x hx]
        have h₆ : ‖‖F n s₀‖⁻¹ • r n x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg h₃.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) h₃.2).trans (h₂ x hx)
        exact (norm_add_le _ _).trans (add_le_add ((An n x).le_of_opNorm_le h₅ _) h₆)) s hs
    have h₅ : ‖g n s₀‖ = 1 := by
      simp only [g, norm_smul, Real.norm_of_nonneg h₃.1.le]
      exact inv_mul_cancel₀ (inv_pos.1 h₃.1).ne'
    rwa [h₅] at h₄
  have hρ : Small p' (Icc a b) ρ := by
    refine Small.add ?_ ?_
    · refine Small.of_le (h := fun n s => An n s - A s) (fun ε hε => hle (hAs ε hε))
        (C := (1 + 1) * M) ?_
      filter_upwards [hB] with n hn s hs
      rw [mul_comm]
      exact (An n s - A s).le_opNorm_of_le (hn s hs)
    · refine Small.of_le (h := r) (fun ε hε => hle (hrs ε hε)) (C := 1) ?_
      filter_upwards [hinv] with n hn s hs
      rw [norm_smul, Real.norm_of_nonneg hn.1.le]
      exact mul_le_mul_of_nonneg_right hn.2 (norm_nonneg _)
  have hc : Small p' (Icc a b) fun n s => o s (g n s) := by
    intro ε hε
    filter_upwards [hle (hos 1 one_pos), htop.eventually_ge_atTop ((CU + 1) / ε), hinv]
      with n h₁ h₂ h₃ s hs
    have h₄ : ‖o s (F n s)‖ ≤ CU + 1 := by
      have := norm_add_le (o s (F n s) - U s) (U s)
      rw [sub_add_cancel] at this
      linarith [h₁ s hs, hCU s hs]
    simp only [g, map_smul, norm_smul, Real.norm_of_nonneg h₃.1.le]
    have h₅ : 0 < ‖F n s₀‖ := inv_pos.1 h₃.1
    rw [inv_mul_le_iff₀ h₅]
    rw [div_le_iff₀ hε] at h₂
    exact h₄.trans h₂
  have hsmall := small_solution hs₀ hJ hA R hsep hg hρ hB hc (1 / 2) (by norm_num)
  obtain ⟨n, h₁, h₂⟩ := (hsmall.and hinv).exists
  have h₃ := h₁ s₀ (Ioo_subset_Icc_self hs₀)
  simp only [g, norm_smul, Real.norm_of_nonneg h₂.1.le] at h₃
  rw [inv_mul_cancel₀ (inv_pos.1 h₂.1).ne'] at h₃
  norm_num at h₃

/-- The family is uniformly Cauchy on compact intervals. -/
theorem uniformCauchy [FiniteDimensional ℝ E] (hs₀ : s₀ ∈ Ioo a b)
    (hJ : Icc a b ⊆ I) (hA : ContinuousOn A I) (R : Rows s₀ A m o c d q)
    (hsep : ∀ x : E, (∀ k < m, c k s₀ x = 0) → x = 0) (hU : ContinuousOn U I)
    (H : Approximates p I A o An r F U) : UniformCauchySeqOn F p (Icc a b) := by
  obtain ⟨B, hB⟩ := exists_bound_at hs₀ hJ hA R hsep hU H
  have hAs := small_of_locally hJ H.system
  have hrs : Small p (Icc a b) r := by simpa using small_of_locally hJ H.error
  have hos := small_of_locally hJ H.observed
  obtain ⟨CA, hCA₁, hCA⟩ := exists_bound (hA.mono hJ)
  set B' := (B + 1) * Real.exp ((CA + 1) * (b - a)) with hB'
  have hF : ∀ᶠ n in p, ∀ s ∈ Icc a b, ‖F n s‖ ≤ B' := by
    filter_upwards [H.solves, hAs 1 one_pos, hrs 1 one_pos, hB] with n hn h₁ h₂ h₃ s hs
    refine (gronwall_both (g := F n) (K := CA + 1) (σ := 1) (by linarith) zero_le_one
      (Ioo_subset_Icc_self hs₀) (fun x hx => (hn x (hJ hx)).hasDerivWithinAt) (fun x hx => ?_) s
      hs).trans ?_
    · have h₅ : ‖An n x‖ ≤ CA + 1 := by
        have := norm_add_le (An n x - A x) (A x)
        rw [sub_add_cancel] at this
        linarith [h₁ x hx, hCA x hx]
      exact (norm_add_le _ _).trans (add_le_add ((An n x).le_of_opNorm_le h₅ _) (h₂ x hx))
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  -- the errors with respect to the limit system
  let ρ : ι → ℝ → E := fun n s => (An n s - A s) (F n s) + r n s
  have hρ : Small p (Icc a b) ρ := by
    refine Small.add (Small.of_le hAs (C := B') ?_) hrs
    filter_upwards [hF] with n hn s hs
    rw [mul_comm]
    exact (An n s - A s).le_opNorm_of_le (hn s hs)
  have key : Small (p ×ˢ p) (Icc a b) fun n s => F n.1 s - F n.2 s := by
    refine small_solution hs₀ hJ hA R hsep (ρ := fun n s => ρ n.1 s - ρ n.2 s) (B := B' + B')
      ?_ hρ.pair ?_ ?_
    · filter_upwards [H.solves.prod_mk H.solves] with n hn s hs
      refine ((hn.1 s (hJ hs)).sub (hn.2 s (hJ hs))).hasDerivWithinAt.congr_deriv ?_
      simp only [ρ, sub_apply, map_sub]
      abel
    · filter_upwards [hF.prod_mk hF] with n hn s hs
      exact (norm_sub_le _ _).trans (add_le_add (hn.1 s hs) (hn.2 s hs))
    · refine hos.pair.of_le (C := 1) (Eventually.of_forall fun n s _ => ?_)
      rw [one_mul, map_sub, sub_sub_sub_cancel_right]
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  filter_upwards [key (ε / 2) (by positivity)] with n hn s hs
  refine hεu ?_
  rw [dist_eq_norm]
  linarith [hn s hs]

end QED.Quadrature.LimitSystem
