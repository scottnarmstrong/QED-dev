/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Row
public import QED.FourLoop.SetThree.Num.Statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The ends of the legs

Criteria for the conditions of `RowData` at the points between two legs, at the first point, and at
infinity. At a singular point of the system, where a leading coefficient vanishes, an analytic
solution satisfies a linear relation (`Solution.relation`). Rows that differ by combinations of
these relations agree on analytic solutions.

* `RowData.jointOk`, `RowData.endOk`: the conditions at a joint and at the first point;
* `tendsto_div_pow`, `tendsto_log_pow_mul_div_pow`: rows with a pole and powers of the logarithm;
* `tendsto_start`, `tendsto_start_of_bounds`: the limit at infinity from one known function and
  bounds for the others; `quotient_bound`: such bounds for the first order in `d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix Asymptotics
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims Near Small)

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ}
  {D : RowData ι} {t₀ : ι → ℝ}

/-- The bounds hold at the left end of a leg. -/
theorem RowData.Bounded.left (hB : D.Bounded G) (hG : Solution e m G) {k : ℕ} (hk : k ≤ D.K)
    (hp : 0 < D.p k) (hm : k < D.K → D.p k < D.p (k + 1)) (i : ι) :
    |G (D.p k) i| ≤ D.bound k (D.p k) i := by
  have h4 : Tendsto (fun x => |G x i|) (𝓝[>] D.p k) (𝓝 |G (D.p k) i|) :=
    ((tendsto_pi_nhds.1 (hG.smooth _ hp).continuousAt.tendsto i).mono_left nhdsWithin_le_nhds).abs
  have h5 : Tendsto (fun x => D.bound k x i) (𝓝[>] D.p k) (𝓝 (D.bound k (D.p k) i)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    unfold RowData.bound
    split_ifs
    · exact tendsto_const_nhds
    · exact (continuousAt_zpow₀ _ _ (.inl hp.ne')).tendsto.const_mul _
  refine le_of_tendsto_of_tendsto h4 h5 ?_
  have h6 : D.leg k ∈ 𝓝[>] D.p k := by
    unfold RowData.leg
    split_ifs with h7
    · exact Ioo_mem_nhdsGT (hm h7)
    · exact self_mem_nhdsWithin
  filter_upwards [h6] with x hx
  exact hB k hk x hx i

/-- The rows that vanish on all smooth solutions at a point where `e i` is zero. -/
theorem Solution.relation (hG : Solution e m G) {x : ℝ} (hx : 0 < x) {i : ι} (h : e i x = 0) :
    (fun j => m i j x) ⬝ᵥ G x = 0 := by
  have := hG.eqn x hx i
  rw [h, zero_mul] at this
  exact this.symm

/-- A row that has a limit at a point, from one side. -/
theorem Solution.tendsto_row (hG : Solution e m G) {x : ℝ} (hx : 0 < x) {l : Filter ℝ}
    (hl : l ≤ 𝓝 x) {lam : ℝ → ι → ℝ} {u : ι → ℝ} (h : Tendsto lam l (𝓝 u)) :
    Tendsto (fun y => lam y ⬝ᵥ G y) l (𝓝 (u ⬝ᵥ G x)) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 h i).mul
    (tendsto_pi_nhds.1 ((hG.smooth x hx).continuousAt.tendsto.mono_left hl) i)

/-- **A joint, ordinary or singular.** The rows on both sides have limits `u` and `v`, and
`u - v` is a combination `w` of rows that vanish on all smooth solutions, up to the errors `η`. -/
theorem RowData.jointOk {k : ℕ} {u v w η : ι → ℝ} (hp : 0 < D.p (k + 1)) (hk : k + 1 ≤ D.K)
    (h1 : Tendsto (D.lam k) (𝓝[<] D.p (k + 1)) (𝓝 u))
    (h2 : Tendsto (D.lam (k + 1)) (𝓝[>] D.p (k + 1)) (𝓝 v))
    (hm : k + 1 < D.K → D.p (k + 1) < D.p (k + 2))
    (hw : ∀ G, Solution e m G → w ⬝ᵥ G (D.p (k + 1)) = 0) (hη : ∀ i, |u i - v i - w i| ≤ η i)
    (hδ : η ⬝ᵥ D.bound (k + 1) (D.p (k + 1)) ≤ D.δ (k + 1)) : D.JointOk e m k := by
  intro G hG hB
  refine ⟨_, _, hG.tendsto_row hp nhdsWithin_le_nhds h1,
    hG.tendsto_row hp nhdsWithin_le_nhds h2, ?_⟩
  have h3 := hB.left hG hk hp hm
  have h4 : u ⬝ᵥ G (D.p (k + 1)) - v ⬝ᵥ G (D.p (k + 1)) = (u - v - w) ⬝ᵥ G (D.p (k + 1)) := by
    rw [sub_dotProduct, sub_dotProduct, hw G hG, sub_zero]
  rw [h4]
  exact (abs_dot_le hη h3).trans hδ

/-- **Rows with a pole.** The row is `(x - p) ^ (-n)` times a row that is analytic at `p`; the
product `H` with the solution vanishes at `p` to the order `n`. Then the limit is the coefficient of
the order `n` of `H`, a combination of derivatives of the solution at `p`. -/
theorem tendsto_div_pow {H : ℝ → ℝ} {p : ℝ} {n : ℕ} (hH : AnalyticAt ℝ H p)
    (h0 : ∀ j < n, iteratedDeriv j H p = 0) :
    Tendsto (fun x => H x / (x - p) ^ n) (𝓝[≠] p) (𝓝 (iteratedDeriv n H p / n.factorial)) := by
  have h1 : AnalyticAt ℝ (fun z => H (p + z)) 0 :=
    (show AnalyticAt ℝ H (p + 0) by simpa using hH).comp (f := fun z => p + z) (by fun_prop)
  obtain ⟨K, hK, h2⟩ := h1.exists_eq_sum_add_pow_mul (n + 1)
  have h3 (z : ℝ) : H (p + z) = z ^ n * (iteratedDeriv n H p / n.factorial + z * K z) := by
    rw [h2, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
    · simp only [iteratedDeriv_comp_const_add, add_zero, smul_eq_mul]
      ring
    · simp only [iteratedDeriv_comp_const_add, add_zero]
      rw [h0 i (Finset.mem_range.1 hi), smul_zero]
  have h4 : Tendsto (fun z => iteratedDeriv n H p / n.factorial + z * K z) (𝓝 0)
      (𝓝 (iteratedDeriv n H p / n.factorial)) := by
    have := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul hK.continuousAt.tendsto
    simpa using this.const_add (iteratedDeriv n H p / n.factorial)
  have h5 : Tendsto (fun x => x - p) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x - p) (𝓝 p) (𝓝 (p - p)) := tendsto_id.sub_const p
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (h4.comp h5).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h6 : (x - p) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.2 hx)
  have h7 := h3 (x - p)
  rw [add_sub_cancel] at h7
  rw [h7, mul_div_cancel_left₀ _ h6]
  rfl

/-- **Rows with powers of the logarithm and a pole.** The factor of the power `j` of the logarithm
is `(x - p) ^ (-n)` times a row that is analytic at `p`; the product `H` of this row with the
solution vanishes at `p` to the order `n + 1`. -/
theorem tendsto_log_pow_mul_div_pow {H : ℝ → ℝ} {p : ℝ} {n : ℕ} (j : ℕ) (hH : AnalyticAt ℝ H p)
    (h0 : ∀ i ≤ n, iteratedDeriv i H p = 0) :
    Tendsto (fun x => Real.log |x - p| ^ j * (H x / (x - p) ^ n)) (𝓝[≠] p) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => |x - p|) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => |x - p|) (𝓝 p) (𝓝 |p - p|) :=
        ((continuous_id.sub continuous_const).abs).tendsto p
      rw [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact abs_pos.2 (sub_ne_zero.2 hx)
  have h2 : Tendsto (fun x => |Real.log (|x - p|)| ^ j * |x - p|) (𝓝[≠] p) (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => |Real.log x| ^ j * x) (𝓝[>] 0) (𝓝 0) := by
      refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -1) j
        (by norm_num)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul]
    exact h3.comp h1
  have h3 := (tendsto_div_pow (n := n + 1) hH fun i hi => h0 i (by omega)).abs
  have h4 := h2.mul h3
  rw [zero_mul] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h5 : |x - p| ≠ 0 := (abs_pos.2 (sub_ne_zero.2 hx)).ne'
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_div, abs_pow, abs_pow, pow_succ]
  refine le_of_eq ?_
  field_simp

/-- **The end at the target.** -/
theorem RowData.endOk {u w η : ι → ℝ} (hp : 0 < D.p 0)
    (h1 : Tendsto (D.lam 0) (𝓝[>] D.p 0) (𝓝 u)) (hm : 0 < D.K → D.p 0 < D.p 1)
    {Φ : (ι → ℝ) → Prop} (hw : ∀ G, Solution e m G → Φ (G (D.p 0)) → w ⬝ᵥ G (D.p 0) = 0)
    (hη : ∀ i, |t₀ i - u i - w i| ≤ η i)
    (hδ : η ⬝ᵥ D.bound 0 (D.p 0) ≤ D.δ 0) : D.EndOk e m t₀ Φ := by
  intro G hG hB hΦ
  refine ⟨_, hG.tendsto_row hp nhdsWithin_le_nhds h1, ?_⟩
  have h3 := hB.left hG (Nat.zero_le _) hp hm
  have h4 : t₀ ⬝ᵥ G (D.p 0) - u ⬝ᵥ G (D.p 0) = (t₀ - u - w) ⬝ᵥ G (D.p 0) := by
    rw [sub_dotProduct, sub_dotProduct, hw G hG hΦ, sub_zero]
  rw [h4]
  exact (abs_dot_le hη h3).trans hδ

/-- **The start at infinity.** The row applied to the solution is `w₀ h₀` plus a finite sum of
products `w k * h k`, where `h k` is at most a constant times `x ^ (-θ k)` and `w k` is smaller than
`x ^ (θ k)`; only `h₀` is known. The functions `h k` need not be members of the family. -/
theorem tendsto_start {κ : Type*} [Fintype κ] {φ w₀ h₀ : ℝ → ℝ} {w h : κ → ℝ → ℝ} {θ C : κ → ℝ}
    {c : ℝ} (h1 : ∀ᶠ x in atTop, φ x = w₀ x * h₀ x + ∑ k, w k x * h k x)
    (h2 : Tendsto (fun x => w₀ x * h₀ x) atTop (𝓝 c))
    (h3 : ∀ k, ∀ᶠ x in atTop, |h k x| ≤ C k * x ^ (-θ k))
    (h4 : ∀ k, Tendsto (fun x => w k x * x ^ (-θ k)) atTop (𝓝 0)) : Tendsto φ atTop (𝓝 c) := by
  have h5 (k : κ) : Tendsto (fun x => w k x * h k x) atTop (𝓝 0) := by
    have h6 := (h4 k).abs.const_mul (C k)
    rw [abs_zero, mul_zero] at h6
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [h3 k, eventually_gt_atTop 0] with x h7 h8
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h8 _)]
    calc |w k x| * |h k x| ≤ |w k x| * (C k * x ^ (-θ k)) := by gcongr
      _ = _ := by ring
  have h6 := h2.add (tendsto_finsetSum Finset.univ fun k _ => h5 k)
  simp only [Finset.sum_const_zero, add_zero] at h6
  exact h6.congr' (h1.mono fun x hx => hx.symm)

/-- **The start at infinity.** `H k` are limits of functions `f k` with bounds by powers of `x`,
uniformly in `d`. The row applied to `G` is a combination of them and of one known function `v`. -/
theorem tendsto_start_of_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] {G lam : ℝ → ι → ℝ}
    {f : κ → ℝ → ℝ → ℝ} {H w : κ → ℝ → ℝ} {w₀ v : ℝ → ℝ} {θ : κ → ℝ} {c : ℝ}
    (hf : ∀ k x, 1 ≤ x → Tendsto (fun d => f k d x) toFour (𝓝 (H k x)))
    (hb : ∀ k, ∃ C, ∀ᶠ d in toFour, ∀ x, 1 ≤ x → |f k d x| ≤ C * x ^ (-θ k))
    (hs : ∀ᶠ x in atTop, lam x ⬝ᵥ G x = w₀ x * v x + ∑ k, w k x * H k x)
    (h2 : Tendsto (fun x => w₀ x * v x) atTop (𝓝 c))
    (h4 : ∀ k, Tendsto (fun x => w k x * x ^ (-θ k)) atTop (𝓝 0)) :
    Tendsto (fun x => lam x ⬝ᵥ G x) atTop (𝓝 c) := by
  choose C hC using hb
  refine tendsto_start hs h2 (fun k => ?_) h4 (C := C)
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact le_of_tendsto (hf k x hx).abs ((hC k).mono fun d hd => hd x hx)

/-- **The bound of the first order** from a bound of the differences in `d`: this is `hb` of
`tendsto_start_of_bounds` for the functions `(f d x - g x) / (d - 4)`. -/
theorem quotient_bound {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C θ : ℝ}
    (hf : ∀ x, 1 ≤ x → Tendsto (fun d => f d x) toFour (𝓝 (g x)))
    (h : ∀ᶠ d in toFour, ∀ᶠ d' in toFour, ∀ x, 1 ≤ x →
      |f d x - f d' x| ≤ C * |d - d'| * x ^ (-θ)) :
    ∀ᶠ d in toFour, ∀ x, 1 ≤ x → |(f d x - g x) / (d - 4)| ≤ C * x ^ (-θ) := by
  filter_upwards [h, toFour_dims] with d h1 h2 x hx
  have h0 : 0 < d - 4 := sub_pos.2 h2.1
  have h3 : Tendsto (fun d' : ℝ => C * |d - d'| * x ^ (-θ)) toFour
      (𝓝 (C * |d - 4| * x ^ (-θ))) := by
    have : Continuous fun d' : ℝ => C * |d - d'| * x ^ (-θ) := by fun_prop
    exact (this.tendsto 4).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hf x hx)).abs) h3
    (h1.mono fun d' h5 => h5 x hx)
  rw [abs_div, div_le_iff₀ (abs_pos.2 h0.ne')]
  exact h4.trans_eq (by ring)

end QED.FourLoop.Passage
