/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLimit
public import QED.FourLoop.Passage.RowSingular
public import QED.FourLoop.Passage.RowTwoEnds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The jump of a row at a singular point

The functions are analytic at a singular point `p` of the system, but the rows on both sides have
poles, logarithms and square roots there, and they may differ by every row that vanishes on the
solutions which are analytic at `p`.

* `limit_terms`: if the product of a row with a solution has a limit at `p`, then this limit is the
  finite part `coef p Q G 0 0 0`; the coefficients of poles and logarithms need no test;
* `Legs`: the finite checks of a row on its legs; they give the limits (`Legs.exists_right`,
  `Legs.exists_left`, `Legs.exists_atTop`);
* `adjRow`: the adjoint operator, applied to `y / (x - p) ^ N` and multiplied by
  `(x - p) ^ (N + 1)`; `tcoef_adjRow`: its product with a solution has the coefficient `0` in the
  order `N`, since it is a derivative without residue;
* `Legs.jointOk_jump`: **the joint at a singular point**. The parts of the two rows without
  logarithm and root differ by such a row, up to a small remainder.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {e : ι → ℝ → ℝ}
  {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ} {p ρ ρ' : ℝ}

/-! ### The limit is the finite part -/

/-- The dot product of two vector functions that are analytic at `p` is analytic at `p`. -/
theorem analyticAt_dot {q : ℝ → ι → ℝ} (hq : AnalyticAt ℝ q p) (hG : AnalyticAt ℝ G p) :
    AnalyticAt ℝ (fun x => q x ⬝ᵥ G x) p := Finset.analyticAt_fun_sum _ fun i _ =>
  (analyticAt_pi_iff.1 hq i).mul (analyticAt_pi_iff.1 hG i)

/-- The dot product of the value of a term with a vector `v` is the weight of the term times the
product of `t.q x` with `v`, divided by `(x - p) ^ t.a`. -/
theorem Term.val_dot (t : Term ι) (ρ p x : ℝ) (v : ι → ℝ) :
    t.val ρ p x ⬝ᵥ v = weight ρ p t.s t.b x * (t.q x ⬝ᵥ v / (x - p) ^ t.a) := by
  simp only [dotProduct, Term.val, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- One side of the point: `σ = 1` or `σ = -1`. -/
theorem tendsto_side {σ : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ) :
    Tendsto (fun y => p + σ * (ρ * y)) (𝓝[>] 0) (𝓝[≠] p) := by
  have hσ' : σ ≠ 0 := fun h => by simp [h] at hσ
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun y => p + σ * (ρ * y)) (𝓝 0) (𝓝 (p + σ * (ρ * 0))) :=
      (by fun_prop : Continuous fun y => p + σ * (ρ * y)).tendsto 0
    rw [mul_zero, mul_zero, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    simpa using ⟨hσ', hρ.ne', hy.ne'⟩

/-- **The limit is the finite part.** The square root occurs only with the powers `0` and `1`. -/
theorem limit_terms {Q : κ → Term ι} {σ : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ)
    (hG : AnalyticAt ℝ G p) (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hs : ∀ t, (Q t).s ≤ 1) {L : ℝ}
    (hL : Tendsto (fun y => ∑ t, (Q t).val ρ p (p + σ * (ρ * y)) ⬝ᵥ G (p + σ * (ρ * y)))
      (𝓝[>] 0) (𝓝 L)) : L = coef p Q G 0 0 0 := by
  classical
  choose K hK h1 using fun t => exists_div_pow (analyticAt_dot (hQ t) hG) (Q t).a
  have hσ' : σ * ρ ≠ 0 := mul_ne_zero (fun h => by simp [h] at hσ) hρ.ne'
  let I : Finset (κ × ℕ) := Finset.univ.sigma (fun t => Finset.range ((Q t).a + 1)) |>.map
    ⟨fun u => (u.1, u.2), fun u v h => by
      obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v; simpa using h⟩
  have hI (f : κ × ℕ → ℝ) : ∑ u ∈ I, f u = ∑ t, ∑ r ∈ Finset.range ((Q t).a + 1), f (t, r) := by
    rw [Finset.sum_map, Finset.sum_sigma]; rfl
  have key := limit_eq_sum (I := I) (k := fun u => (Q u.1).s / 2 - u.2) (b := fun u => (Q u.1).b)
    (d := fun u => tcoef p ((Q u.1).a - u.2) (fun x => (Q u.1).q x ⬝ᵥ G x) * ((σ * ρ) ^ u.2)⁻¹)
    hL (by
      have h2 := tendsto_finsetSum Finset.univ fun t (_ : t ∈ Finset.univ) =>
        ((tendsto_weight_mul_sub (p := p) hρ (Q t).s (Q t).b).mul
          ((hK t).tendsto.mono_left nhdsWithin_le_nhds)).comp (tendsto_side hσ hρ)
      simp only [zero_mul, Finset.sum_const_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : 0 < y := hy
      rw [hI, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h3 : p + σ * (ρ * y) - p = σ * ρ * y := by ring
      have h4 : p + σ * (ρ * y) ≠ p := fun h =>
        mul_ne_zero hσ' hy.ne' (by rw [← h3, h, sub_self])
      have h5 : weight ρ p (Q t).s (Q t).b (p + σ * (ρ * y)) =
          y ^ (((Q t).s : ℝ) / 2) * Real.log y ^ (Q t).b := by
        rw [weight, h3, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hρ, abs_of_pos hy,
          mul_div_cancel_left₀ _ hρ.ne', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
            hy.le]
        congr 2; ring
      rw [Term.val_dot, h1 t _ h4, Function.comp_apply, h3, h5, mul_add, Finset.mul_sum]
      have h6 : ∑ r ∈ Finset.range ((Q t).a + 1), y ^ (((Q t).s : ℝ) / 2) * Real.log y ^ (Q t).b *
          (tcoef p ((Q t).a - r) (fun x => (Q t).q x ⬝ᵥ G x) / (σ * ρ * y) ^ r) =
          ∑ r ∈ Finset.range ((Q t).a + 1), tcoef p ((Q t).a - r) (fun x => (Q t).q x ⬝ᵥ G x) *
            ((σ * ρ) ^ r)⁻¹ * powLog (((Q t).s : ℝ) / 2 - r, (Q t).b) y := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [powLog, Real.rpow_sub hy, Real.rpow_natCast, mul_pow (σ * ρ)]
        have := pow_ne_zero r hσ'
        field_simp
      rw [h6]
      ring)
  rw [key, hI, coef]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single 0]
  · have h2 : ((Q t).s : ℝ) / 2 - ((0 : ℕ) : ℝ) = 0 ↔ (Q t).s = 0 := by simp
    simp only [h2, Nat.zero_le, and_true, pow_zero, inv_one, mul_one]
  · intro r _ hr
    refine ite_eq_right fun h2 => hr ?_
    have h3 : ((Q t).s : ℝ) = 2 * r := by linarith [h2.1]
    have h4 : (Q t).s = 2 * r := by exact_mod_cast h3
    have := hs t
    omega
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- The same for a row on one side `l` of the point, which is a sum of terms and of a row that
tends to zero. -/
theorem limit_side {Q : κ → Term ι} {σ L : ℝ} {l : Filter ℝ} {f g : ℝ → ι → ℝ}
    (hσ : |σ| = 1) (hρ : 0 < ρ) (hG : AnalyticAt ℝ G p) (hQ : ∀ t, AnalyticAt ℝ (Q t).q p)
    (hs : ∀ t, (Q t).s ≤ 1) (hl : Tendsto (fun y => p + σ * (ρ * y)) (𝓝[>] 0) l)
    (hlp : l ≤ 𝓝 p) (hf : ∀ᶠ x in l, f x = g x + ∑ t, (Q t).val ρ p x) (hg : Tendsto g l (𝓝 0))
    (hL : Tendsto (fun x => f x ⬝ᵥ G x) l (𝓝 L)) : L = coef p Q G 0 0 0 := by
  have h0 : Tendsto (fun x => g x ⬝ᵥ G x) l (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (tendsto_pi_nhds.1 hg i).mul
        (tendsto_pi_nhds.1 (hG.continuousAt.tendsto.mono_left hlp) i)
    simpa [dotProduct] using h1
  have h1 := hL.sub h0
  rw [sub_zero] at h1
  refine limit_terms hσ hρ hG hQ hs ((h1.comp hl).congr' ?_)
  filter_upwards [hl.eventually hf] with y h1
  rw [Function.comp_apply, h1, add_dotProduct, add_sub_cancel_left, sum_dotProduct]

/-! ### Coefficients of the expansion -/

section Coefficients

variable {f g : ℝ → ℝ} {n : ℕ}

/-- Functions that agree near `p` have the same coefficients at `p`. -/
theorem tcoef_congr (h : f =ᶠ[𝓝 p] g) : tcoef p n f = tcoef p n g := by
  rw [tcoef, tcoef, h.iteratedDeriv_eq]

/-- The coefficient at `p` of a sum of two analytic functions is the sum of their coefficients. -/
theorem tcoef_add (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    tcoef p n (fun x => f x + g x) = tcoef p n f + tcoef p n g := by
  rw [tcoef, tcoef, tcoef, ← add_div]
  congr 1
  exact iteratedDeriv_add hf.contDiffAt hg.contDiffAt

/-- Multiplying a function by a constant `c` multiplies each of its coefficients by `c`. -/
theorem tcoef_const_mul (c : ℝ) : tcoef p n (fun x => c * f x) = c * tcoef p n f := by
  rw [tcoef, tcoef, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- The coefficient at `p` of a difference of two analytic functions is the difference of their
coefficients. -/
theorem tcoef_sub (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    tcoef p n (fun x => f x - g x) = tcoef p n f - tcoef p n g := by
  rw [tcoef, tcoef, tcoef, ← sub_div]
  congr 1
  exact iteratedDeriv_sub hf.contDiffAt hg.contDiffAt

/-- The coefficient at `p` of a finite sum of analytic functions is the sum of their
coefficients. -/
theorem tcoef_sum {α : Type*} {I : Finset α} {F : α → ℝ → ℝ}
    (hF : ∀ i ∈ I, AnalyticAt ℝ (F i) p) :
    tcoef p n (fun x => ∑ i ∈ I, F i x) = ∑ i ∈ I, tcoef p n (F i) := by
  simp only [tcoef, ← Finset.sum_div]
  congr 1
  exact iteratedDeriv_fun_sum fun i hi => (hF i hi).contDiffAt

/-- The coefficient of the order `0` at `p` is the value at `p`. -/
theorem tcoef_zero : tcoef p 0 f = f p := by simp [tcoef]

/-- The product with `x - p` shifts the coefficients. -/
theorem tcoef_succ_mul (hf : AnalyticAt ℝ f p) :
    tcoef p (n + 1) (fun x => (x - p) * f x) = tcoef p n f := by
  have h1 : iteratedDeriv (n + 1) (fun x => (x - p) * f x) p =
      (n + 1 : ℕ) * iteratedDeriv n f p := by
    have h2 := iteratedDeriv_mul (n := n + 1) (f := fun x : ℝ => x - p) (g := f) (x := p)
      (by fun_prop) hf.contDiffAt
    refine h2.trans ?_
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i _ hi
      rcases i with _ | _ | i
      · simp
      · exact absurd rfl hi
      · have h3 : iteratedDeriv (i + 2) (fun x : ℝ => x - p) = fun _ => 0 := by
          have h4 : deriv (fun x : ℝ => x - p) = fun _ => 1 := by simp
          have h5 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by simp
          rw [iteratedDeriv_succ', iteratedDeriv_succ', h4, h5]
          funext x
          simp
        simp [h3]
    · simp
  rw [tcoef, tcoef, h1, Nat.factorial_succ]
  push_cast
  field_simp

/-- Multiplying an analytic function by `(x - p) ^ k` raises the order of each coefficient by
`k`. -/
theorem tcoef_add_pow_mul (hf : AnalyticAt ℝ f p) : ∀ k : ℕ,
    tcoef p (n + k) (fun x => (x - p) ^ k * f x) = tcoef p n f
  | 0 => by simp
  | k + 1 => by
    have h1 : AnalyticAt ℝ (fun x => (x - p) ^ k * f x) p := by fun_prop
    rw [← tcoef_add_pow_mul hf k, ← tcoef_succ_mul h1]
    congr 1
    funext x
    ring

/-- The derivative of `f / (x - p) ^ n` has no residue. -/
theorem tcoef_deriv (hf : AnalyticAt ℝ f p) :
    tcoef p n (fun x => (x - p) * deriv f x - n * f x) = 0 := by
  rw [tcoef_sub (by fun_prop) (by fun_prop), tcoef_const_mul]
  cases n with
  | zero => simp [tcoef_zero]
  | succ n =>
    rw [tcoef_succ_mul hf.deriv, tcoef, tcoef, iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp
    ring

end Coefficients

/-- The part of a row without logarithm and root, multiplied by `(x - p) ^ N`. -/
noncomputable def finPart (Q : κ → Term ι) (p : ℝ) (N : ℕ) (x : ℝ) (i : ι) : ℝ :=
  ∑ t, if (Q t).s = 0 ∧ (Q t).b = 0 then (x - p) ^ (N - (Q t).a) * (Q t).q x i else 0

/-- The finite part is a coefficient of the order `N`. -/
theorem coef_eq_tcoef {Q : κ → Term ι} {N : ℕ} (hG : AnalyticAt ℝ G p)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hN : ∀ t, (Q t).s = 0 → (Q t).b = 0 → (Q t).a ≤ N) :
    AnalyticAt ℝ (fun x => finPart Q p N x ⬝ᵥ G x) p ∧
      coef p Q G 0 0 0 = tcoef p N (fun x => finPart Q p N x ⬝ᵥ G x) := by
  have h1 (x : ℝ) : finPart Q p N x ⬝ᵥ G x = ∑ t, if (Q t).s = 0 ∧ (Q t).b = 0 then
      (x - p) ^ (N - (Q t).a) * ((Q t).q x ⬝ᵥ G x) else 0 := by
    simp only [dotProduct, finPart, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    · simp
  have h2 (t : κ) : AnalyticAt ℝ (fun x => if (Q t).s = 0 ∧ (Q t).b = 0 then
      (x - p) ^ (N - (Q t).a) * ((Q t).q x ⬝ᵥ G x) else 0) p := by
    have := analyticAt_dot (hQ t) hG
    split_ifs <;> fun_prop
  simp only [h1]
  refine ⟨Finset.analyticAt_fun_sum _ fun t _ => h2 t, ?_⟩
  rw [tcoef_sum fun t _ => h2 t, coef]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h3 : (Q t).s = 0 ∧ (Q t).b = 0
  · simp only [h3, true_and, Nat.zero_le, ite_true, Nat.sub_zero]
    have h4 := tcoef_add_pow_mul (n := (Q t).a) (analyticAt_dot (hQ t) hG) (N - (Q t).a)
    rw [Nat.add_sub_cancel' (hN t h3.1 h3.2)] at h4
    exact h4.symm
  · have h4 : ¬((Q t).s = 0 ∧ (Q t).b = 0 ∧ 0 ≤ (Q t).a) := fun h => h3 ⟨h.1, h.2.1⟩
    simp only [ite_eq_right h3, ite_eq_right h4, tcoef]
    simp

/-! ### The adjoint operator -/

/-- The adjoint operator of the system, applied to the row `y / (x - p) ^ N` and multiplied by
`(x - p) ^ (N + 1)`. -/
noncomputable def adjRow (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (p : ℝ) (N : ℕ) (y : ℝ → ι → ℝ)
    (x : ℝ) (i : ι) : ℝ :=
  (x - p) * (deriv (fun x => y x i * e i x) x + ∑ l, y x l * m l i x) - N * (y x i * e i x)

/-- **It annihilates the analytic solutions**: the product is `x - p` times a derivative without
residue. -/
theorem tcoef_adjRow (hG : Solution e m G) (hp : 0 < p) (he : ∀ i, AnalyticAt ℝ (e i) p) {N : ℕ}
    {y : ℝ → ι → ℝ} (hy : AnalyticAt ℝ y p) :
    tcoef p N (fun x => adjRow e m p N y x ⬝ᵥ G x) = 0 := by
  have hG' := hG.smooth p hp
  have h1 (i : ι) : AnalyticAt ℝ (fun x => y x i * e i x) p :=
    (analyticAt_pi_iff.1 hy i).mul (he i)
  have h2 (i : ι) : AnalyticAt ℝ (fun x => G x i) p := analyticAt_pi_iff.1 hG' i
  have h3 : AnalyticAt ℝ (fun x => ∑ i, y x i * e i x * G x i) p :=
    Finset.analyticAt_fun_sum _ fun i _ => (h1 i).mul (h2 i)
  rw [← tcoef_deriv (n := N) h3]
  refine tcoef_congr ?_
  filter_upwards [eventually_all.2 fun i => (h1 i).eventually_analyticAt,
    hG'.eventually_analyticAt, eventually_gt_nhds hp] with x h4 h5 h6
  have h7 : HasDerivAt (fun x => ∑ i, y x i * e i x * G x i)
      (∑ i, (deriv (fun x => y x i * e i x) x * G x i + y x i * e i x * deriv G x i)) x :=
    HasDerivAt.fun_sum fun i _ => (h4 i).differentiableAt.hasDerivAt.mul
      (hasDerivAt_pi.1 h5.differentiableAt.hasDerivAt i)
  have h8 : ∑ i, y x i * e i x * deriv G x i = ∑ i, (∑ l, y x l * m l i x) * G x i := by
    simp only [mul_assoc, fun i => hG.eqn x h6 i, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h7.deriv, Finset.sum_add_distrib, h8]
  simp only [dotProduct, adjRow]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The row on its legs -/

/-- **The finite checks of a row on its legs**: those of `Checked` without the joints. -/
structure Legs (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) : Prop where
  pos : 0 ≤ D.p 0
  last : 0 < D.p D.K
  mono : ∀ k < D.K, D.p k < D.p (k + 1)
  reg : ∀ k ≤ D.K, ∀ x ∈ D.leg k, ∀ i, e i x ≠ 0
  deriv : ∀ k ≤ D.K, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  residual : ∀ k < D.K, ∀ x ∈ D.leg k, ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i
  far : ∀ x ∈ D.leg D.K, ∀ i,
    |(D.lam' D.K x + D.lam D.K x ᵥ* mat e m x) i| ≤ D.ε D.K i / x ^ D.a i / x ^ 2

namespace Legs

variable {D : RowData ι}

/-- The checks of a row on its legs, together with all its joints, give the conditions `Checked`. -/
theorem checked (h : Legs D e m) (hJ : ∀ k < D.K, D.JointOk e m k) : Checked D e m :=
  ⟨h.pos, h.last, h.mono, h.reg, h.deriv, h.residual, h.far, hJ⟩

/-- The points `D.p k` with `k ≤ D.K` are not negative. -/
theorem p_nonneg (h : Legs D e m) : ∀ k ≤ D.K, 0 ≤ D.p k
  | 0, _ => h.pos
  | k + 1, hk => (h.p_nonneg k (by omega)).trans (h.mono k (by omega)).le

/-- The points `D.p (k + 1)` with `k + 1 ≤ D.K` are positive. -/
theorem p_pos (h : Legs D e m) (k : ℕ) (hk : k + 1 ≤ D.K) : 0 < D.p (k + 1) :=
  (h.p_nonneg k (by omega)).trans_lt (h.mono k (by omega))

/-- On the leg `k`, the derivative of the product of the row with a solution is the product of the
residual of the row with the solution. -/
theorem hasDerivAt (h : Legs D e m) (hG : Solution e m G) {k : ℕ} (hk : k ≤ D.K) {x : ℝ}
    (hx : x ∈ D.leg k) : HasDerivAt (fun x => D.lam k x ⬝ᵥ G x)
      ((D.lam' k x + D.lam k x ᵥ* mat e m x) ⬝ᵥ G x) x :=
  hG.hasDerivAt_row ((h.p_nonneg k hk).trans_lt
    (by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx]))
    (h.reg k hk x hx) (h.deriv k hk x hx)

/-- On the last leg the derivative of the product decays like `1 / x ^ 2`. -/
theorem far_le (h : Legs D e m) (hB : D.Bounded G) {x : ℝ} (hx : x ∈ D.leg D.K) :
    |(D.lam' D.K x + D.lam D.K x ᵥ* mat e m x) ⬝ᵥ G x| ≤ (D.ε D.K ⬝ᵥ D.B D.K) / x ^ 2 := by
  have hx' : 0 < x := h.last.trans (by rwa [RowData.leg, ite_eq_right (lt_irrefl _)] at hx)
  refine (abs_dot_le (h.far x hx) (hB D.K le_rfl x hx)).trans_eq ?_
  simp only [dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : x ^ D.a i ≠ 0 := zpow_ne_zero _ hx'.ne'
  rw [RowData.bound, ite_eq_right (lt_irrefl _)]
  field_simp

/-- **The product has a limit at infinity.** -/
theorem exists_atTop (h : Legs D e m) (hG : Solution e m G) (hB : D.Bounded G) :
    ∃ L, Tendsto (fun x => D.lam D.K x ⬝ᵥ G x) atTop (𝓝 L) := by
  have hleg : D.leg D.K = Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
  exact exists_tendsto_atTop h.last (fun x hx => h.hasDerivAt hG le_rfl (hleg ▸ hx))
    fun x hx => h.far_le hB (hleg ▸ hx)

/-- On a leg before the last one, the derivative of the product of the row with a bounded solution
is at most `D.ε k ⬝ᵥ D.B k` in absolute value. -/
theorem residual_le (h : Legs D e m) (hB : D.Bounded G) {k : ℕ} (hk : k < D.K) {x : ℝ}
    (hx : x ∈ D.leg k) :
    |(D.lam' k x + D.lam k x ᵥ* mat e m x) ⬝ᵥ G x| ≤ D.ε k ⬝ᵥ D.B k :=
  abs_dot_le (h.residual k hk x hx) fun i => (hB k hk.le x hx i).trans_eq (by
    rw [RowData.bound, ite_eq_left hk, mul_one])

/-- **The product has a limit at the last point of a leg.** -/
theorem exists_left (h : Legs D e m) (hG : Solution e m G) (hB : D.Bounded G) {k : ℕ}
    (hk : k < D.K) : ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[<] D.p (k + 1)) (𝓝 L) := by
  have hleg : D.leg k = Ioo (D.p k) (D.p (k + 1)) := ite_eq_left hk
  exact exists_tendsto_left (h.mono k hk) (fun x hx => h.hasDerivAt hG hk.le (hleg ▸ hx))
    fun x hx => h.residual_le hB hk (hleg ▸ hx)

/-- **The product has a limit at the first point of a leg.** -/
theorem exists_right (h : Legs D e m) (hG : Solution e m G) (hB : D.Bounded G) {k : ℕ}
    (hk : k ≤ D.K) : ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) := by
  rcases lt_or_eq_of_le hk with hk' | rfl
  · have hleg : D.leg k = Ioo (D.p k) (D.p (k + 1)) := ite_eq_left hk'
    exact exists_tendsto_right (h.mono k hk') (fun x hx => h.hasDerivAt hG hk (hleg ▸ hx))
      fun x hx => h.residual_le hB hk' (hleg ▸ hx)
  · have hleg : D.leg D.K = Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
    refine exists_tendsto_right (b := D.p D.K + 1) (K := |D.ε D.K ⬝ᵥ D.B D.K| / D.p D.K ^ 2)
      (lt_add_one _) (fun x hx => h.hasDerivAt hG hk (hleg ▸ hx.1)) fun x hx => ?_
    refine (h.far_le hB (hleg ▸ hx.1)).trans ?_
    have h1 := h.last
    have h2 : D.p D.K ≤ x := hx.1.le
    gcongr
    exact le_abs_self _

/-! ### The joint -/

/-- **A joint at a singular point.** Up to rows that tend to zero, the rows on both sides are
finite sums of terms with poles, powers of the logarithm, and the square root at most once.
Multiplied by `(x - p) ^ N`, the parts without logarithm and root differ by the row
`adjRow e m p N y` and by `(x - p) ^ N` times a row `w`, which is at most `η` at the point. Nothing
is asked of the other parts. -/
theorem jointOk_jump (h : Legs D e m) {k : ℕ} (hk : k < D.K) {Q : κ → Term ι} {Q' : κ' → Term ι}
    (hp : D.p (k + 1) = p) (hρ : 0 < ρ) (hρ' : 0 < ρ') (he : ∀ i, AnalyticAt ℝ (e i) p)
    {rho rho' : ℝ → ι → ℝ} (hrho : Tendsto rho (𝓝[<] p) (𝓝 0))
    (hrho' : Tendsto rho' (𝓝[>] p) (𝓝 0))
    (hlam : ∀ᶠ x in 𝓝[<] p, D.lam k x = rho x + ∑ t, (Q t).val ρ p x)
    (hlam' : ∀ᶠ x in 𝓝[>] p, D.lam (k + 1) x = rho' x + ∑ t, (Q' t).val ρ' p x)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hQ' : ∀ t, AnalyticAt ℝ (Q' t).q p)
    (hs : ∀ t, (Q t).s ≤ 1) (hs' : ∀ t, (Q' t).s ≤ 1) {N : ℕ}
    (hN : ∀ t, (Q t).s = 0 → (Q t).b = 0 → (Q t).a ≤ N)
    (hN' : ∀ t, (Q' t).s = 0 → (Q' t).b = 0 → (Q' t).a ≤ N) {y w : ℝ → ι → ℝ} {η : ι → ℝ}
    (hy : AnalyticAt ℝ y p) (hw : AnalyticAt ℝ w p)
    (hD : ∀ᶠ x in 𝓝 p, ∀ i, finPart Q p N x i - finPart Q' p N x i =
      adjRow e m p N y x i + (x - p) ^ N * w x i)
    (hη : ∀ i, |w p i| ≤ η i) (hδ : η ⬝ᵥ D.bound (k + 1) p ≤ D.δ (k + 1)) :
    D.JointOk e m k := by
  subst hp
  intro G hG hB
  have hp := h.p_pos k hk
  have hG' := hG.smooth _ hp
  obtain ⟨L, hL⟩ := h.exists_left hG hB hk
  obtain ⟨L', hL'⟩ := h.exists_right hG hB hk
  refine ⟨L, L', hL, hL', ?_⟩
  -- the limits are the finite parts
  have e1 := limit_side (σ := -1) (by simp) hρ hG' hQ hs (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ).mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ * y := mul_pos hρ hy
      simpa using this⟩) nhdsWithin_le_nhds hlam hrho hL
  have e2 := limit_side (σ := 1) (by simp) hρ' hG' hQ' hs' (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ').mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ' * y := mul_pos hρ' hy
      simpa using this⟩) nhdsWithin_le_nhds hlam' hrho' hL'
  -- both are coefficients of the order `N`
  obtain ⟨a1, f1⟩ := coef_eq_tcoef hG' hQ hN
  obtain ⟨a2, f2⟩ := coef_eq_tcoef hG' hQ' hN'
  have hA : AnalyticAt ℝ (fun x => (x - D.p (k + 1)) ^ N * (w x ⬝ᵥ G x)) (D.p (k + 1)) := by
    have := analyticAt_dot hw hG'
    fun_prop
  have e3 : L - L' = w (D.p (k + 1)) ⬝ᵥ G (D.p (k + 1)) := by
    have h3 : tcoef (D.p (k + 1)) N (fun x => (x - D.p (k + 1)) ^ N * (w x ⬝ᵥ G x)) =
        w (D.p (k + 1)) ⬝ᵥ G (D.p (k + 1)) := by
      have h4 := tcoef_add_pow_mul (n := 0) (analyticAt_dot hw hG') N
      rwa [zero_add, tcoef_zero] at h4
    rw [e1, e2, f1, f2, ← tcoef_sub a1 a2, ← h3, ← sub_eq_zero, ← tcoef_sub (a1.fun_sub a2) hA,
      ← tcoef_adjRow hG hp he (N := N) hy]
    refine tcoef_congr ?_
    filter_upwards [hD] with x h4
    rw [← sub_dotProduct, sub_eq_iff_eq_add]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, h4 i]
    ring
  rw [e3]
  exact (abs_dot_le hη (hB.left hG hk hp fun h1 => h.mono (k + 1) h1)).trans hδ

end Legs

end QED.FourLoop.Passage
