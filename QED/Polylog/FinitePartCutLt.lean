/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionDecay
import Mathlib.Topology.Algebra.Polynomial

/-!
# The change of the cut on `p < q` from data at fixed `w`

`CutLt` asks for expansions of the density `D` in `(V, w)` and in `(V, q)`, `V = s / w`,
`q = s + w`. Here the second system of coordinates is removed. `CutLtBase` has the expansions in
`(V, w)`, the limits that name the coefficients, and regularity of the coefficients at the faces as
functions of one variable. `CutLtBase.cutLt` gives `CutLt`.

`cutF D X W` is the density at `log V = X`, `log w = W`. The model `cutM` has the named tails for
`X → ±∞` and the ray `s` fixed, `w → ∞`. The rest decays in `X`, so it keeps its form under
`W = log q - log (1 + V)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-- The data at fixed `w` for the chart `q = s + w`, `p = s / (1 + w)`. The coefficients: `h` at
`s = 0`, `c` at `s = ∞`, `κ` at `w = ∞`, `H` at the origin and `Φ` at `(∞, ∞)`. -/
structure CutLtBase (D : ℝ → ℝ → ℝ) (K : ℕ) (h c κ H Φ : ℕ → ℝ → ℝ) : Prop where
  cont : Continuous fun p : ℝ × ℝ => D (exp p.1) (exp p.2)
  w_zero : WexpMem {0} fun X Y => D (exp (X - Y)) (exp (-Y))
  w_top : WexpMem {0, 1} fun X Y => D (exp (X + Y)) (exp Y)
  lim_H : ∀ V, 0 < V → Tendsto (fun w => D (V * w) w -
    (cutPoly K fun k => H k V).eval (log w)) (𝓝[>] 0) (𝓝 0)
  lim_Φ : ∀ V, 0 < V → Tendsto (fun w => D (V * w) w -
    (cutPoly K fun k => Φ k V).eval (log w)) atTop (𝓝 0)
  lim_h : ∀ w, 0 < w → Tendsto (fun s => D s w -
    (cutPoly K fun k => h k w).eval (log s)) (𝓝[>] 0) (𝓝 0)
  lim_c : ∀ w, 0 < w → Tendsto (fun s => D s w -
    (cutPoly K fun k => c k w).eval (log s)) atTop (𝓝 0)
  lim_κ : ∀ s, 0 < s → Tendsto (fun w => D s w -
    (cutPoly K fun k => κ k s).eval (log w)) atTop (𝓝 0)
  reg_h : ∀ k, WexpReg fun T => h k (exp T)
  reg_c : ∀ k, WexpReg fun T => c k (exp T)
  reg_κ : ∀ k, WexpReg fun T => κ k (exp T)
  c_zero : ∀ k, Tendsto (c k) (𝓝[>] 0) (𝓝 0)

/-! ### Limits under a small change of the arguments -/

theorem cut_perturb_pow {α : Type*} {l : Filter α} {δ Z : α → ℝ}
    (hδ : ∀ n : ℕ, Tendsto (fun t => δ t * Z t ^ n) l (𝓝 0)) (k n : ℕ) :
    Tendsto (fun t => Z t ^ n * ((Z t - δ t) ^ k - Z t ^ k)) l (𝓝 0) := by
  induction k generalizing n with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    have h1 := ((ih (n + 1)).sub ((hδ 0).mul (ih n))).sub (hδ (n + k))
    simp only [mul_zero, sub_zero] at h1
    refine h1.congr fun t => ?_
    ring

theorem cut_perturb {α : Type*} {l : Filter α} {δ Z : α → ℝ} {η : ℝ → ℝ} {w₀ : ℝ}
    (hη : DifferentiableAt ℝ η w₀) (hδ : ∀ n : ℕ, Tendsto (fun t => δ t * Z t ^ n) l (𝓝 0))
    (k : ℕ) : Tendsto (fun t => η (w₀ - δ t) * (Z t - δ t) ^ k - η w₀ * Z t ^ k) l (𝓝 0) := by
  have h0 : Tendsto δ l (𝓝 0) := by simpa using hδ 0
  have h1 : Tendsto (fun t => w₀ - δ t) l (𝓝 w₀) := by simpa using h0.const_sub w₀
  have h2 : Tendsto (fun t => (η (w₀ - δ t) - η w₀) * Z t ^ k) l (𝓝 0) := by
    have h3 := (hη.isBigO_sub.comp_tendsto h1).mul (Asymptotics.isBigO_refl (fun t => Z t ^ k) l)
    refine h3.trans_tendsto ?_
    have := (hδ k).neg
    rw [neg_zero] at this
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    ring
  have h4 := ((hη.continuousAt.tendsto.comp h1).mul (cut_perturb_pow hδ k 0)).add h2
  rw [mul_zero, zero_add] at h4
  refine h4.congr fun t => ?_
  simp only [Function.comp_apply, pow_zero]
  ring

theorem cut_sum_bound (N : ℕ) (W A : ℝ) (a : ℕ → ℝ) (ha : ∀ k < N, |a k| ≤ A) :
    |∑ k ∈ Finset.range N, W ^ k * a k| ≤ N * A * (1 + |W|) ^ N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ k ∈ Finset.range N, |W ^ k * a k| ≤ A * (1 + |W|) ^ N := fun k hk => by
    have hk := Finset.mem_range.1 hk
    rw [abs_mul, abs_pow, mul_comm]
    have h2 : |W| ^ k ≤ (1 + |W|) ^ N :=
      (pow_le_pow_left₀ (abs_nonneg W) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg W]) hk.le)
    exact mul_le_mul (ha k hk) h2 (by positivity) ((abs_nonneg _).trans (ha k hk))
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### The model -/

/-- The density at `log V = X`, `log w = W`. -/
noncomputable def cutF (D : ℝ → ℝ → ℝ) (X W : ℝ) : ℝ := D (exp (X + W)) (exp W)

/-- A tail with named coefficients. -/
noncomputable def cutTail (K : ℕ) (a : ℕ → ℝ → ℝ) (X W : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k (exp W) * (X + W) ^ k

/-- The ray `s` fixed, without its polynomial at `s = 0`. -/
noncomputable def cutRay (K : ℕ) (κ : ℕ → ℝ → ℝ) (P : ℕ → Polynomial ℝ) (X W : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, W ^ k * (κ k (exp (X + W)) - (P k).eval (X + W))

/-- The model. -/
noncomputable def cutM (K : ℕ) (h c κ : ℕ → ℝ → ℝ) (P : ℕ → Polynomial ℝ) (X W : ℝ) : ℝ :=
  wexpCut X * (cutRay K κ P X W + cutTail K h X W) + (1 - wexpCut X) * cutTail K c X W

theorem continuous_wexpCut : Continuous wexpCut := WexpFam.cont wexpE_cut 0 le_rfl

theorem WexpReg.continuous {η : ℝ → ℝ} (hη : WexpReg η) : Continuous η :=
  WexpFam.cont hη.1 0 le_rfl

theorem cut_exp_sub (Z X : ℝ) : exp (Z - softL X) = exp Z / (1 + exp X) := by
  rw [exp_sub, softL, exp_log (by positivity)]

section class_mem

variable {M : Set ℝ} {w : ℝ → ℝ → ℝ} {a : ℕ → ℝ → ℝ} {K : ℕ}

theorem cutTail_mem (h0 : 0 ∈ M) (hw : WexpMem M w)
    (ha : ∀ k, WexpMem M fun X Y => a k (exp (w X Y))) :
    WexpMem M fun X Y => cutTail K a X (w X Y) :=
  .finset_sum h0 _ fun k _ => (ha k).mul (((WexpMem.of_left h0 .id).add hw).pow h0 k)

theorem cutRay_mem (h0 : 0 ∈ M) (hw : WexpMem M w) {P : ℕ → Polynomial ℝ}
    (ha : ∀ k, WexpMem M fun X Y => a k (exp (X + w X Y))) :
    WexpMem M fun X Y => cutRay K a P X (w X Y) :=
  .finset_sum h0 _ fun k _ => (hw.pow h0 k).mul
    ((ha k).sub (((WexpMem.of_left h0 .id).add hw).poly_comp h0 (P k)))

end class_mem

namespace CutLtBase

variable {D : ℝ → ℝ → ℝ} {K : ℕ} {h c κ H Φ : ℕ → ℝ → ℝ}

theorem continuous_cutF (hD : CutLtBase D K h c κ H Φ) :
    Continuous fun p : ℝ × ℝ => cutF D p.1 p.2 :=
  hD.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2, p.2))

theorem continuous_cutTail {a : ℕ → ℝ → ℝ} (ha : ∀ k, WexpReg fun T => a k (exp T)) :
    Continuous fun p : ℝ × ℝ => cutTail K a p.1 p.2 := by
  unfold cutTail
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((ha k).continuous.comp continuous_snd).mul (by fun_prop)

theorem continuous_cutM (hD : CutLtBase D K h c κ H Φ) (P : ℕ → Polynomial ℝ) :
    Continuous fun p : ℝ × ℝ => cutM K h c κ P p.1 p.2 := by
  have h1 := continuous_wexpCut
  have h2 := continuous_cutTail (K := K) hD.reg_h
  have h3 := continuous_cutTail (K := K) hD.reg_c
  have h4 : Continuous fun p : ℝ × ℝ => cutRay K κ P p.1 p.2 := by
    unfold cutRay
    refine continuous_finsetSum _ fun k _ => ?_
    have h5 : Continuous fun p : ℝ × ℝ => κ k (exp (p.1 + p.2)) :=
      (hD.reg_κ k).continuous.comp (by fun_prop)
    have h6 : Continuous fun p : ℝ × ℝ => (P k).eval (p.1 + p.2) :=
      (P k).continuous.comp (by fun_prop)
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ k).mul (h5.sub h6)
  unfold cutM
  fun_prop

theorem tendsto_right (hD : CutLtBase D K h c κ H Φ) (W : ℝ) :
    Tendsto (fun X => cutF D X W - cutTail K c X W) atTop (𝓝 0) := by
  refine ((hD.lim_c (exp W) (exp_pos W)).comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ W tendsto_id))).congr fun X => ?_
  simp [cutF, cutTail, cutPoly_eval]

theorem tendsto_left (hD : CutLtBase D K h c κ H Φ) (W : ℝ) :
    Tendsto (fun X => cutF D X W - cutTail K h X W) atBot (𝓝 0) := by
  have h1 : Tendsto (fun X => exp (X + W)) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ W tendsto_id), .of_forall fun _ => exp_pos _⟩
  refine ((hD.lim_h (exp W) (exp_pos W)).comp h1).congr fun X => ?_
  simp [cutF, cutTail, cutPoly_eval]

/-- `w ≤ 1`: the density minus its named tails. -/
theorem decay_zero (hD : CutLtBase D K h c κ H Φ) :
    ∃ (N : ℕ) (e : ℕ → ℝ → ℝ), ∃ ε > 0, ∃ C ≥ 0, (∀ k, WexpE (e k)) ∧
      (∀ k < N, ∀ X, |e k X| ≤ C * exp (-ε * |X|)) ∧ ∀ X Y, 0 ≤ Y →
        |cutF D X (-Y) - (wexpCut X * cutTail K h X (-Y) + (1 - wexpCut X) * cutTail K c X (-Y)) -
          ∑ k ∈ Finset.range N, Y ^ k * e k X| ≤ C * exp (-ε * |X| - ε * Y) := by
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  have hw : WexpMem {0} fun _ Y => -Y :=
    ((WexpMem.right h0).mul_const (-1)).congr fun X Y _ => by ring
  have hv {a : ℕ → ℝ → ℝ} (ha : ∀ k, WexpReg fun T => a k (exp T)) (k : ℕ) :
      WexpMem {0} fun _ Y => a k (exp (-Y)) :=
    (WexpMem.right_var h0 (ha k).1 (.inr rfl)).congr fun X Y _ => by simp
  refine WexpMem.decay ((hD.w_zero.congr fun X Y _ => ?_).sub
    (((WexpMem.of_left h0 wexpE_cut).mul (cutTail_mem h0 hw (hv hD.reg_h))).add
      ((WexpMem.of_left h0 wexpE_cut_compl).mul (cutTail_mem h0 hw (hv hD.reg_c)))))
    (fun Y _ => (hD.tendsto_right (-Y)).congr' ?_) (fun Y _ => (hD.tendsto_left (-Y)).congr' ?_)
  · rw [cutF, sub_eq_add_neg]
  · filter_upwards [eventually_ge_atTop 1] with X hX
    rw [wexpCut_of_one_le hX]
    ring
  · filter_upwards [eventually_le_atBot 0] with X hX
    rw [wexpCut_of_nonpos hX]
    ring

/-- `w ≥ 1`: the density minus the model. -/
theorem decay_top (hD : CutLtBase D K h c κ H Φ) {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) :
    ∃ (N : ℕ) (e : ℕ → ℝ → ℝ), ∃ ε > 0, ∃ C ≥ 0, (∀ k, WexpE (e k)) ∧
      (∀ k < N, ∀ X, |e k X| ≤ C * exp (-ε * |X|)) ∧ ∀ X Y, 0 ≤ Y →
        |cutF D X Y - cutM K h c κ P X Y - ∑ k ∈ Finset.range N, Y ^ k * e k X| ≤
          C * exp (-ε * |X| - ε * Y) := by
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h0' : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  have hv {a : ℕ → ℝ → ℝ} (ha : ∀ k, WexpReg fun T => a k (exp T)) (k : ℕ) :
      WexpMem {0, 1} fun _ Y => a k (exp Y) :=
    (WexpMem.right_var h0 (ha k).1 (.inl rfl)).congr fun X Y _ => by simp
  have hr (k : ℕ) : WexpMem {0, 1} fun X Y => κ k (exp (X + Y)) :=
    (WexpMem.ray 0 h1 (hD.reg_κ k).1).congr fun X Y _ => by simp
  have m1 : WexpMem {0, 1} fun X Y => cutF D X Y - cutM K h c κ P X Y :=
    hD.w_top.sub (((WexpMem.of_left h0 wexpE_cut).mul ((cutRay_mem h0 (.right h0) hr).add
      (cutTail_mem h0 (.right h0) (hv hD.reg_h)))).add
        ((WexpMem.of_left h0 wexpE_cut_compl).mul (cutTail_mem h0 (.right h0) (hv hD.reg_c))))
  -- the polynomial left on the ray
  choose Q hQ using fun k => (hD.reg_h k).1.near 0 1
  set R : ℝ → ℝ → ℝ := fun X Y => ∑ k ∈ Finset.range K, Y ^ k * (P k).eval (X + Y) -
    ∑ k ∈ Finset.range K, (Q k).eval Y * (X + Y) ^ k with hR
  have mR {M : Set ℝ} (h0 : 0 ∈ M) : WexpMem M R :=
    (WexpMem.finset_sum h0 _ fun k _ => ((WexpMem.right h0).pow h0 k).mul
      (((WexpMem.of_left h0 .id).add (.right h0)).poly_comp h0 (P k))).sub
      (WexpMem.finset_sum h0 _ fun k _ => ((WexpMem.right h0).poly_comp h0 (Q k)).mul
        (((WexpMem.of_left h0 .id).add (.right h0)).pow h0 k))
  have m2 : WexpMem {0} fun X Y => cutF D X Y - cutM K h c κ P X Y - R X Y := by
    refine (m1.sub (mR h0)).flat_of_ray fun T => ?_
    have t1 := (hD.lim_κ (exp T) (exp_pos T)).comp tendsto_exp_atTop
    have t2 : Tendsto (fun Y => ∑ k ∈ Finset.range K,
        (h k (exp (0 + 1 * Y)) - (Q k).eval Y) * T ^ k) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range K) fun k _ =>
        (hQ k).tendsto.mul_const (T ^ k)
      simpa using this
    have t3 := t1.sub t2
    rw [sub_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_ge_atTop T] with Y hY
    simp only [Function.comp_apply, cutPoly_eval, log_exp, cutF, cutM, cutRay, cutTail, hR,
      wexpCut_of_nonpos (sub_nonpos.2 hY), sub_add_cancel, zero_add, one_mul, sub_self, zero_mul,
      add_zero, sub_mul, Finset.sum_sub_distrib, mul_comm (Y ^ _)]
    ring
  refine WexpMem.decay ((m2.add (mR h0')).congr fun X Y _ => by ring)
    (fun Y _ => (hD.tendsto_right Y).congr' ?_) (fun Y _ => ?_)
  · filter_upwards [eventually_ge_atTop 1] with X hX
    rw [cutM, wexpCut_of_one_le hX]
    ring
  · have t1 : Tendsto (fun X => cutRay K κ P X Y) atBot (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range K) fun k _ =>
        (((hP k).neg.pow_tendsto 0 (-Y)).comp tendsto_neg_atBot_atTop).const_mul (Y ^ k)
      simp only [mul_zero, Finset.sum_const_zero] at this
      refine this.congr fun X => Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, pow_zero, one_mul]
      rw [show -(-Y + -X) = X + Y by ring]
    have t2 := (hD.tendsto_left Y).sub t1
    rw [sub_zero] at t2
    refine t2.congr' ?_
    filter_upwards [eventually_le_atBot 0] with X hX
    rw [cutM, wexpCut_of_nonpos hX]
    ring

/-- The ray part of the model for `w ≤ 1`. -/
theorem ray_bound {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ X W, X ≤ 1 → W ≤ 0 →
      |cutRay K κ P X W| ≤ K * (C * exp (ε * (1 - |X|))) * (1 + |W|) ^ K := by
  obtain ⟨ε, h1, C, h2, h3⟩ := exists_uniform_bound K
    (fun k ε C => ∀ S ≤ 1, |κ k (exp S) - (P k).eval S| ≤ C * exp (ε * (S - 1)))
    (fun k ε ε' C C' k1 k2 k3 k4 k5 S hS => (k5 S hS).trans (mul_le_mul k4 (exp_le_exp.2 (by
      nlinarith)) (exp_pos _).le (k3.trans k4))) fun k _ => by
        obtain ⟨e, he, k1⟩ := hP k
        obtain ⟨C, hC, k1⟩ := k1 _ (half_pos he) (half_lt_self he)
        refine ⟨_, half_pos he, C * exp (e / 2), by positivity, fun S _ => ?_⟩
        refine (k1 S 0 le_rfl).trans_eq ?_
        rw [mul_assoc C, ← exp_add]
        ring_nf
  refine ⟨ε, h1, C, h2, fun X W hX hW => cut_sum_bound K W _ _ fun k hk => ?_⟩
  refine (h3 k hk (X + W) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h1.le)) h2)
  rcases abs_cases X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- The density minus the model, at all `w`. -/
theorem bound (hD : CutLtBase D K h c κ H Φ) {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) :
    ∃ ρ > 0, ∃ A ≥ 0, ∃ m : ℕ, ∀ X W,
      |cutF D X W - cutM K h c κ P X W| ≤ A * (1 + |W|) ^ m * exp (-ρ * |X|) := by
  obtain ⟨N, e, ε, hε, C, hC, _, b1, b2⟩ := hD.decay_zero
  obtain ⟨N', e', ε', hε', C', hC', _, b1', b2'⟩ := hD.decay_top hP
  obtain ⟨ε₂, hε₂, C₂, hC₂, b3⟩ := ray_bound (K := K) hP
  have hρ : 0 < min ε (min ε' ε₂) := lt_min hε (lt_min hε' hε₂)
  have m1 : min ε (min ε' ε₂) ≤ ε := min_le_left _ _
  have m2 : min ε (min ε' ε₂) ≤ ε' := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ε (min ε' ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := min ε (min ε' ε₂)
  -- one half-line of `w`
  have half {n l : ℕ} {f : ℝ → ℕ → ℝ} {g δ B X W : ℝ} (hδ : ρ ≤ δ) (hB : 0 ≤ B) (hn : n ≤ l)
      (k1 : ∀ k < n, |f X k| ≤ B * exp (-δ * |X|)) {Y : ℝ} (hY : 0 ≤ Y) (hYW : Y = |W|)
      (k2 : |g - ∑ k ∈ Finset.range n, Y ^ k * f X k| ≤ B * exp (-δ * |X| - δ * Y)) :
      |g| ≤ (1 + n) * B * (1 + |W|) ^ l * exp (-ρ * |X|) := by
    have k3 := cut_sum_bound n Y _ _ k1
    have k4 : exp (-δ * |X|) ≤ exp (-ρ * |X|) :=
      exp_le_exp.2 (by nlinarith [abs_nonneg X])
    have k5 : exp (-δ * |X| - δ * Y) ≤ exp (-ρ * |X|) :=
      (exp_le_exp.2 (by nlinarith [mul_nonneg (hρ.le.trans hδ) hY])).trans k4
    have k6 : (1 + |W|) ^ n ≤ (1 + |W|) ^ l :=
      pow_le_pow_right₀ (by linarith [abs_nonneg W]) hn
    have k7 : 1 ≤ (1 + |W|) ^ l := one_le_pow₀ (by linarith [abs_nonneg W])
    have k8 := abs_add_le (g - ∑ k ∈ Finset.range n, Y ^ k * f X k)
      (∑ k ∈ Finset.range n, Y ^ k * f X k)
    rw [sub_add_cancel] at k8
    rw [hYW, abs_abs] at k3
    rw [hYW] at k2 k8 k5
    have k9 : B * exp (-δ * |X| - δ * |W|) ≤ B * (1 + |W|) ^ l * exp (-ρ * |X|) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (k5.trans ?_) hB
      exact le_mul_of_one_le_left (exp_pos _).le k7
    have k10 : n * (B * exp (-δ * |X|)) * (1 + |W|) ^ n ≤
        n * (B * exp (-ρ * |X|)) * (1 + |W|) ^ l := by gcongr
    calc |g| ≤ _ := k8.trans (add_le_add (k2.trans k9) (k3.trans k10))
      _ = _ := by ring
  refine ⟨ρ, hρ, (1 + N) * C + (1 + N') * C' + K * (C₂ * exp ε₂), by positivity,
    max N (max N' K), fun X W => ?_⟩
  set l := max N (max N' K)
  have l1 : N ≤ l := le_max_left _ _
  have l2 : N' ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : K ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  have hp := exp_pos (-ρ * |X|)
  have hq : 0 < (1 + |W|) ^ l := by positivity
  rcases le_total 0 W with hW | hW
  · have k1 := half (f := fun X k => e' k X) m2 hC' l2 (fun k hk => b1' k hk X) hW
      (abs_of_nonneg hW).symm (b2' X W hW)
    refine k1.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq.le) hp.le
    have : 0 ≤ (1 + (N : ℝ)) * C := by positivity
    have : 0 ≤ K * (C₂ * exp ε₂) := by positivity
    linarith
  · have k0 := b2 X (-W) (by linarith)
    rw [neg_neg] at k0
    have k1 := half (f := fun X k => e k X) m1 hC l1 (fun k hk => b1 k hk X)
      (show 0 ≤ -W by linarith) (abs_of_nonpos hW).symm k0
    have k2 : |wexpCut X * cutRay K κ P X W| ≤
        K * (C₂ * exp ε₂) * (1 + |W|) ^ l * exp (-ρ * |X|) := by
      rcases le_total X 1 with hX | hX
      · rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (wexpCut_abs_le X)).trans
          ((b3 X W hX hW).trans ?_)
        have k3 : exp (ε₂ * (1 - |X|)) ≤ exp ε₂ * exp (-ρ * |X|) := by
          rw [← exp_add]
          exact exp_le_exp.2 (by nlinarith [abs_nonneg X])
        have k4 : (1 + |W|) ^ K ≤ (1 + |W|) ^ l :=
          pow_le_pow_right₀ (by linarith [abs_nonneg W]) l3
        calc _ ≤ K * (C₂ * (exp ε₂ * exp (-ρ * |X|))) * (1 + |W|) ^ l := by gcongr
          _ = _ := by ring
      · rw [wexpCut_of_one_le hX, zero_mul, abs_zero]
        positivity
    have k3 : cutF D X W - cutM K h c κ P X W = (cutF D X W -
        (wexpCut X * cutTail K h X W + (1 - wexpCut X) * cutTail K c X W)) -
          wexpCut X * cutRay K κ P X W := by
      rw [cutM]
      ring
    rw [k3]
    refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
    have : 0 ≤ (1 + (N' : ℝ)) * C' * (1 + |W|) ^ l * exp (-ρ * |X|) := by positivity
    linarith

/-- The density minus the model tends to zero for `X → ±∞`, if `W` grows at most like `|X|`. -/
theorem tendsto_model (hD : CutLtBase D K h c κ H Φ) {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) {α : Type*} {l : Filter α}
    {X W : α → ℝ} (hX : Tendsto (fun t => |X t|) l atTop) {B : ℝ}
    (hW : ∀ᶠ t in l, |W t| ≤ B + |X t|) :
    Tendsto (fun t => cutF D (X t) (W t) - cutM K h c κ P (X t) (W t)) l (𝓝 0) := by
  obtain ⟨ρ, hρ, A, hA, m, h1⟩ := hD.bound hP
  have h2 : Tendsto (fun x : ℝ => A * exp (ρ * (1 + |B|)) *
      ((1 + |B| + x) ^ m * exp (-ρ * (1 + |B| + x)))) atTop (𝓝 0) := by
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m ρ hρ).comp
      (tendsto_atTop_add_const_left atTop (1 + |B|) tendsto_id)
    simpa using h3.const_mul (A * exp (ρ * (1 + |B|)))
  refine squeeze_zero_norm' ?_ (h2.comp hX)
  filter_upwards [hW] with t ht
  rw [Real.norm_eq_abs, Function.comp_apply]
  refine (h1 _ _).trans ?_
  have h4 : (1 + |W t|) ^ m ≤ (1 + |B| + |X t|) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self B]) m
  have h5 : exp (-ρ * |X t|) = exp (ρ * (1 + |B|)) * exp (-ρ * (1 + |B| + |X t|)) := by
    rw [← exp_add]
    ring_nf
  rw [h5]
  calc _ ≤ A * (1 + |B| + |X t|) ^ m * (exp (ρ * (1 + |B|)) * exp (-ρ * (1 + |B| + |X t|))) := by
        gcongr
    _ = _ := by ring

/-! ### The class in `(V, q)` -/

theorem q_zero (hD : CutLtBase D K h c κ H Φ) :
    WexpMem {0} fun X Y => D (exp (X - Y) / (1 + exp X)) (exp (-Y) / (1 + exp X)) := by
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  obtain ⟨N, e, ε, hε, C, hC, he, b1, b2⟩ := hD.decay_zero
  have hw : WexpMem {0} fun X Y => -(Y + softL X) :=
    (((WexpMem.right h0).add (.of_left h0 wexpE_softL)).mul_const (-1)).congr
      fun X Y _ => by ring
  set T : ℝ → ℝ → ℝ := fun X W =>
    wexpCut X * cutTail K h X W + (1 - wexpCut X) * cutTail K c X W with hT
  have mT : WexpMem {0} fun X Y => T X (-(Y + softL X)) :=
    ((WexpMem.of_left h0 wexpE_cut).mul (cutTail_mem h0 hw fun k => (hD.reg_h k).neg.soft_flat)).add
      ((WexpMem.of_left h0 wexpE_cut_compl).mul
        (cutTail_mem h0 hw fun k => (hD.reg_c k).neg.soft_flat))
  have me : WexpMem {0} fun X Y => ∑ k ∈ Finset.range N, (Y + softL X) ^ k * e k X :=
    .finset_sum h0 _ fun k _ =>
      (((WexpMem.right h0).add (.of_left h0 wexpE_softL)).pow h0 k).mul (.of_left h0 (he k))
  have cT : Continuous fun p : ℝ × ℝ => T p.1 p.2 := by
    have h1 := continuous_wexpCut
    have h2 := continuous_cutTail (K := K) hD.reg_h
    have h3 := continuous_cutTail (K := K) hD.reg_c
    simp only [hT]
    fun_prop
  have ce (k : ℕ) : Continuous (e k) := WexpFam.cont (he k) 0 le_rfl
  have cL := continuous_softL
  have cr : Continuous fun p : ℝ × ℝ => cutF D p.1 (-(p.2 + softL p.1)) -
      T p.1 (-(p.2 + softL p.1)) - ∑ k ∈ Finset.range N, (p.2 + softL p.1) ^ k * e k p.1 := by
    have h1 : Continuous fun p : ℝ × ℝ => (p.1, -(p.2 + softL p.1)) := by fun_prop
    exact ((hD.continuous_cutF.comp h1).sub (cT.comp h1)).sub
      (continuous_finsetSum _ fun k _ => by fun_prop)
  have hr := WexpFam.of_bound (f := fun X Y => cutF D X (-(Y + softL X)) - T X (-(Y + softL X)) -
      ∑ k ∈ Finset.range N, (Y + softL X) ^ k * e k X) cr.measurable
    (fun Y _ => cr.comp (by fun_prop : Continuous fun X : ℝ => (X, Y))) hε hC fun X Y hY => by
      refine (b2 X (Y + softL X) (add_nonneg hY (softL_nonneg X))).trans ?_
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [softL_nonneg X])) hC
  refine ((mT.add me).add (.small (neg_lt_zero.2 hε) hr)).congr fun X Y _ => ?_
  have e1 : cutF D X (-(Y + softL X)) =
      D (exp (X - Y) / (1 + exp X)) (exp (-Y) / (1 + exp X)) := by
    rw [cutF, show X + -(Y + softL X) = X - Y - softL X by ring, cut_exp_sub,
      show -(Y + softL X) = -Y - softL X by ring, cut_exp_sub]
  rw [← e1]
  ring

theorem q_top (hD : CutLtBase D K h c κ H Φ) : WexpMem {-1, 0, 1} fun X Y =>
    D (exp (X + Y) / (1 + exp X)) (exp Y / (1 + exp X)) := by
  have h0 : (0 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  choose P _ hP _ using fun k => (hD.reg_κ k).1.expansion
  obtain ⟨N, e, ε, hε, C, hC, he, b1, b2⟩ := hD.decay_top hP
  obtain ⟨ρ, hρ, A, hA, m, b3⟩ := hD.bound hP
  have hw : WexpMem {-1, 0, 1} fun X Y => Y - softL X :=
    (WexpMem.right h0).sub (.of_left h0 wexpE_softL)
  have hv {a : ℕ → ℝ → ℝ} (ha : ∀ k, WexpReg fun T => a k (exp T)) (k : ℕ) :
      WexpMem {-1, 0, 1} fun X Y => a k (exp (Y - softL X)) :=
    ((ha k).soft_ray.neg (M' := {-1, 0, 1}) fun m hm => by
      rcases hm with rfl | rfl <;> simp).congr fun X Y _ => by rw [neg_neg]
  have hr (k : ℕ) : WexpMem {-1, 0, 1} fun X Y => κ k (exp (X + (Y - softL X))) :=
    ((hD.reg_κ k).soft_ray.mono (M' := {-1, 0, 1}) fun m hm => by
      rcases hm with rfl | rfl <;> simp).congr fun X Y _ => by
        rw [softL_neg]
        ring_nf
  have mM : WexpMem {-1, 0, 1} fun X Y => cutM K h c κ P X (Y - softL X) :=
    ((WexpMem.of_left h0 wexpE_cut).mul ((cutRay_mem h0 hw hr).add
      (cutTail_mem h0 hw (hv hD.reg_h)))).add
        ((WexpMem.of_left h0 wexpE_cut_compl).mul (cutTail_mem h0 hw (hv hD.reg_c)))
  have me : WexpMem {-1, 0, 1} fun X Y => ∑ k ∈ Finset.range N, (Y - softL X) ^ k * e k X :=
    .finset_sum h0 _ fun k _ => (hw.pow h0 k).mul (.of_left h0 (he k))
  have ce (k : ℕ) : Continuous (e k) := WexpFam.cont (he k) 0 le_rfl
  have cL := continuous_softL
  have cr : Continuous fun p : ℝ × ℝ => cutF D p.1 (p.2 - softL p.1) -
      cutM K h c κ P p.1 (p.2 - softL p.1) -
        ∑ k ∈ Finset.range N, (p.2 - softL p.1) ^ k * e k p.1 := by
    have h1 : Continuous fun p : ℝ × ℝ => (p.1, p.2 - softL p.1) := by fun_prop
    exact ((hD.continuous_cutF.comp h1).sub ((hD.continuous_cutM P).comp h1)).sub
      (continuous_finsetSum _ fun k _ => by fun_prop)
  -- the exponent
  have hδ : 0 < min ε ρ := lt_min hε hρ
  have d1 : min ε ρ ≤ ε := min_le_left _ _
  have d2 : min ε ρ ≤ ρ := min_le_right _ _
  set δ := min ε ρ
  set l := max m N
  obtain ⟨C', hC', b4⟩ := wexp_pow_le l (ε := δ / 4) (by linarith)
  have hr := WexpFam.of_bound (f := fun X Y => cutF D X (Y - softL X) -
      cutM K h c κ P X (Y - softL X) - ∑ k ∈ Finset.range N, (Y - softL X) ^ k * e k X)
    cr.measurable (fun Y _ => cr.comp (by fun_prop : Continuous fun X : ℝ => (X, Y)))
    (show 0 < δ / 4 by linarith) (C := (C + (A + N * C) * C') * exp δ) (by positivity)
    fun X Y hY => by
      have hL := softL_nonneg X
      have hL' := softL_le X
      have hX := abs_nonneg X
      have p1 : 0 ≤ (A + N * C) * C' := by positivity
      rcases le_total 0 (Y - softL X) with hW | hW
      · refine (b2 X _ hW).trans ?_
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right d1 hX, mul_le_mul_of_nonneg_right d1 hW]
      · have hW1 : |Y - softL X| ≤ |X| + 1 := by
          rw [abs_of_nonpos hW]
          linarith
        have k1 := b3 X (Y - softL X)
        have k2 := cut_sum_bound N (Y - softL X) _ _ fun k hk => b1 k hk X
        have k3 : (1 + |Y - softL X|) ^ l ≤ C' * exp (δ / 4 * (|X| + 2)) := by
          have := b4 (1 + |Y - softL X|)
          rw [abs_of_nonneg (by positivity)] at this
          refine this.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC')
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have one : 1 ≤ 1 + |Y - softL X| := by linarith [abs_nonneg (Y - softL X)]
        have k4 : (1 + |Y - softL X|) ^ m ≤ C' * exp (δ / 4 * (|X| + 2)) :=
          (pow_le_pow_right₀ one (le_max_left _ _)).trans k3
        have k5 : (1 + |Y - softL X|) ^ N ≤ C' * exp (δ / 4 * (|X| + 2)) :=
          (pow_le_pow_right₀ one (le_max_right _ _)).trans k3
        have k6 : exp (-ρ * |X|) ≤ exp (-δ * |X|) := exp_le_exp.2 (by nlinarith)
        have k7 : exp (-ε * |X|) ≤ exp (-δ * |X|) := exp_le_exp.2 (by nlinarith)
        refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
        calc _ ≤ A * (C' * exp (δ / 4 * (|X| + 2))) * exp (-δ * |X|) +
              N * (C * exp (-δ * |X|)) * (C' * exp (δ / 4 * (|X| + 2))) := by gcongr
          _ = (A + N * C) * C' * exp (δ / 4 * (|X| + 2) + -δ * |X|) := by rw [exp_add]; ring
          _ ≤ _ := by
            rw [mul_assoc _ (exp δ), ← exp_add]
            refine mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
            nlinarith
  refine ((mM.add me).add (.small (by linarith) hr)).congr fun X Y _ => ?_
  have e1 : cutF D X (Y - softL X) = D (exp (X + Y) / (1 + exp X)) (exp Y / (1 + exp X)) := by
    rw [cutF, ← add_sub_assoc, cut_exp_sub, cut_exp_sub]
  rw [← e1]
  ring

/-! ### The limits in `(V, q)` -/

theorem cutTail_sub {a : ℕ → ℝ → ℝ} (ha : ∀ k, WexpReg fun T => a k (exp T)) {α : Type*}
    {l : Filter α} {δ Z : α → ℝ} (hδ : ∀ n : ℕ, Tendsto (fun t => δ t * Z t ^ n) l (𝓝 0))
    (w₀ : ℝ) : Tendsto (fun t => ∑ k ∈ Finset.range K, a k (exp (w₀ - δ t)) * (Z t - δ t) ^ k -
      ∑ k ∈ Finset.range K, a k (exp w₀) * Z t ^ k) l (𝓝 0) := by
  have := tendsto_finsetSum (Finset.range K) fun k _ => by
    obtain ⟨_, η', _, h1⟩ := ha k
    exact cut_perturb (h1 w₀).differentiableAt hδ k
  simpa [Finset.sum_sub_distrib] using this

theorem softL_mul_pow (b : ℝ) (n : ℕ) :
    Tendsto (fun X => softL X * (b - X) ^ n) atBot (𝓝 0) := by
  have h1 := (softL_rate.neg.pow_tendsto n (-b)).comp
    (tendsto_atTop_add_const_left atBot b tendsto_neg_atBot_atTop)
  refine h1.congr fun X => ?_
  simp only [Function.comp_apply]
  rw [show -(-b + (b + -X)) = X by ring, ← sub_eq_add_neg, mul_comm]

theorem softL_mul_pow' (b : ℝ) (n : ℕ) :
    Tendsto (fun X => softL X * (X + b) ^ n) atBot (𝓝 0) := by
  have h1 := (softL_mul_pow (-b) n).const_mul ((-1) ^ n)
  rw [mul_zero] at h1
  refine h1.congr fun X => ?_
  rw [mul_left_comm, ← mul_pow]
  ring_nf

theorem tendsto_softL_atBot : Tendsto softL atBot (𝓝 0) := by simpa using softL_mul_pow 0 0

theorem cutF_q {q V : ℝ} (hq : 0 < q) (hV : 0 < V) :
    cutF D (log V) (log q - softL (log V)) = D (q * V / (1 + V)) (q / (1 + V)) := by
  rw [cutF, ← add_sub_assoc, cut_exp_sub, cut_exp_sub, exp_add, exp_log hV, exp_log hq,
    mul_comm V]

theorem cutRay_tendsto {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) {α : Type*} {l : Filter α}
    {X W : α → ℝ} (hX : Tendsto X l atBot) {w₀ : ℝ} (hW : Tendsto W l (𝓝 w₀)) :
    Tendsto (fun t => cutRay K κ P (X t) (W t)) l (𝓝 0) := by
  have h1 : Tendsto (fun t => -(X t + W t)) l atTop :=
    tendsto_neg_atBot_atTop.comp (hX.atBot_add hW)
  have := tendsto_finsetSum (Finset.range K) fun k _ =>
    (hW.pow k).mul (((hP k).neg.pow_tendsto 0 0).comp h1)
  simp only [mul_zero, Finset.sum_const_zero] at this
  refine this.congr fun t => Finset.sum_congr rfl fun k _ => ?_
  simp

theorem vanish (hD : CutLtBase D K h c κ H Φ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun V => D (q * V / (1 + V)) (q / (1 + V))) atTop (𝓝 0) := by
  choose P _ hP _ using fun k => (hD.reg_κ k).1.expansion
  have hX := tendsto_log_atTop
  have h1 := hD.tendsto_model hP (X := log) (W := fun V => log q - softL (log V)) (B := |log q| + 1)
    (tendsto_abs_atTop_atTop.comp hX) (.of_forall fun V => by
      have k1 := softL_nonneg (log V)
      have k2 := softL_le (log V)
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (log q), le_abs_self (log q), abs_nonneg (log V)])
  have hs : Tendsto (fun V => softL (-log V)) atTop (𝓝 0) :=
    tendsto_softL_atBot.comp (tendsto_neg_atTop_atBot.comp hX)
  have h2 : Tendsto (fun V => cutTail K c (log V) (log q - softL (log V))) atTop (𝓝 0) := by
    have k1 : Tendsto (fun V => exp (log q - softL (log V))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_atBot.comp ?_, .of_forall fun _ => exp_pos _⟩
      refine tendsto_atBot_mono (fun V => (by linarith [softL_ge (log V)] :
        log q - softL (log V) ≤ log q + -log V)) ?_
      exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hX)
    have k2 : Tendsto (fun V => log V + (log q - softL (log V))) atTop (𝓝 (log q)) := by
      have := hs.const_sub (log q)
      rw [sub_zero] at this
      refine this.congr fun V => ?_
      rw [softL_neg]
      ring
    have := tendsto_finsetSum (Finset.range K) fun k _ =>
      ((hD.c_zero k).comp k1).mul (k2.pow k)
    simpa [cutTail] using this
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hX.eventually_ge_atTop 1, eventually_gt_atTop 0] with V k1 k2
  rw [cutF_q hq k2, cutM, wexpCut_of_one_le k1]
  ring

theorem lim_h' (hD : CutLtBase D K h c κ H Φ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun V => D (q * V / (1 + V)) (q / (1 + V)) -
      (cutPoly K fun k => h k q).eval (log (q * V))) (𝓝[>] 0) (𝓝 0) := by
  choose P _ hP _ using fun k => (hD.reg_κ k).1.expansion
  have hX := tendsto_log_nhdsGT_zero
  have h1 := hD.tendsto_model hP (X := log) (W := fun V => log q - softL (log V)) (B := |log q| + 1)
    (tendsto_abs_atBot_atTop.comp hX) (.of_forall fun V => by
      have k1 := softL_nonneg (log V)
      have k2 := softL_le (log V)
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (log q), le_abs_self (log q), abs_nonneg (log V)])
  have hW : Tendsto (fun V => log q - softL (log V)) (𝓝[>] 0) (𝓝 (log q)) := by
    simpa using (tendsto_softL_atBot.comp hX).const_sub (log q)
  have h2 := cutRay_tendsto (K := K) hP hX hW
  have h3 := cutTail_sub (K := K) hD.reg_h (δ := fun V => softL (log V))
    (Z := fun V => log V + log q) (fun n => (softL_mul_pow' (log q) n).comp hX) (log q)
  have h4 := (h1.add h2).add h3
  simp only [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hX.eventually_le_atBot 0, self_mem_nhdsWithin] with V k1 k2
  have k2 : 0 < V := k2
  rw [cutF_q hq k2, cutM, wexpCut_of_nonpos k1, cutPoly_eval, log_mul hq.ne' k2.ne', cutTail,
    exp_log hq]
  simp only [add_sub_assoc, add_comm (log q) (log V)]
  ring

theorem lim_c' (hD : CutLtBase D K h c κ H Φ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun q => D (q ^ 2 / (q + w)) (q * w / (q + w)) -
      (cutPoly K fun k => c k w).eval (log q)) atTop (𝓝 0) := by
  choose P _ hP _ using fun k => (hD.reg_κ k).1.expansion
  have hX : Tendsto (fun q => log q - log w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_log_atTop
  have hX' : Tendsto (fun q => log w - log q) atTop atBot := by
    simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hX
  have hs := tendsto_softL_atBot.comp hX'
  have h1 := hD.tendsto_model hP (X := fun q => log q - log w)
    (W := fun q => log w - softL (log w - log q)) (B := |log w| + 1)
    (tendsto_abs_atTop_atTop.comp hX) (by
      filter_upwards [hs.eventually_le_const one_pos] with q k1
      have k2 := softL_nonneg (log w - log q)
      simp only [Function.comp_apply] at k1
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (log w), le_abs_self (log w),
        abs_nonneg (log q - log w)])
  have h3 := cutTail_sub (K := K) hD.reg_c (δ := fun q => softL (log w - log q)) (Z := log)
    (fun n => ((softL_mul_pow (log w) n).comp hX').congr fun q => by simp) (log w)
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hX.eventually_ge_atTop 1, eventually_gt_atTop 0] with q k1 k2
  have e1 : cutF D (log q - log w) (log w - softL (log w - log q)) =
      D (q ^ 2 / (q + w)) (q * w / (q + w)) := by
    rw [cutF, show log q - log w + (log w - softL (log w - log q)) =
      log q - softL (log w - log q) by ring, cut_exp_sub, cut_exp_sub, exp_sub, exp_log hw,
      exp_log k2]
    congr 1 <;> field_simp
  rw [e1, cutM, wexpCut_of_one_le k1, cutPoly_eval, exp_log hw]
  simp only [cutTail, show log q - log w + (log w - softL (log w - log q)) =
    log q - softL (log w - log q) by ring]
  ring

/-- The two expansions at the corner `s = 0`, `w = ∞` agree. -/
theorem corner_match (hD : CutLtBase D K h c κ H Φ) {P : ℕ → Polynomial ℝ}
    (hP : ∀ k, WexpRate 1 0 fun T _ => κ k (exp T) - (P k).eval T) :
    ∃ Q : ℕ → Polynomial ℝ, (∀ k, Tendsto (fun W => h k (exp W) - (Q k).eval W) atTop (𝓝 0)) ∧
      ∀ S W, ∑ k ∈ Finset.range K, W ^ k * (P k).eval S =
        ∑ k ∈ Finset.range K, (Q k).eval W * S ^ k := by
  choose Q hQ using fun k => (hD.reg_h k).1.near 0 1
  have hQ' (k : ℕ) : Tendsto (fun W => h k (exp W) - (Q k).eval W) atTop (𝓝 0) := by
    simpa using (hQ k).tendsto
  refine ⟨Q, hQ', fun S W => ?_⟩
  set R : Polynomial ℝ := ∑ k ∈ Finset.range K, .X ^ k * .C ((P k).eval S) -
    ∑ k ∈ Finset.range K, Q k * .C (S ^ k) with hR
  have e (W : ℝ) : R.eval W = ∑ k ∈ Finset.range K, W ^ k * (P k).eval S -
      ∑ k ∈ Finset.range K, (Q k).eval W * S ^ k := by
    simp only [hR, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have h0 : R = 0 := poly_eq_zero_of_tendsto (by
    have h1 := hD.tendsto_model hP (l := atTop) (X := fun W => S - W) (W := fun W => W) (B := |S|)
      (tendsto_abs_atBot_atTop.comp ((tendsto_atBot_add_const_left atTop S
        tendsto_neg_atTop_atBot).congr fun W => (sub_eq_add_neg S W).symm))
      (.of_forall fun W => by
        have := abs_sub S (S - W)
        rwa [sub_sub_cancel] at this)
    have h2 := (hD.lim_κ (exp S) (exp_pos S)).comp tendsto_exp_atTop
    have h3 := tendsto_finsetSum (Finset.range K) fun k _ => (hQ' k).mul_const (S ^ k)
    simp only [zero_mul, Finset.sum_const_zero] at h3
    have h4 := (h1.sub h2).add h3
    simp only [sub_zero, add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop S] with W hW
    rw [e]
    simp only [Function.comp_apply, cutPoly_eval, log_exp, cutF, cutM, cutRay, cutTail,
      wexpCut_of_nonpos (sub_nonpos.2 hW), sub_add_cancel, one_mul, sub_self, zero_mul,
      add_zero, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_comm (κ _ _)]
    ring)
  have := e W
  rw [h0, Polynomial.eval_zero] at this
  linarith

theorem lim_κ' (hD : CutLtBase D K h c κ H Φ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q => D (q * s / (q + s)) (q ^ 2 / (q + s)) -
      (cutPoly K fun k => κ k s).eval (log q)) atTop (𝓝 0) := by
  choose P _ hP _ using fun k => (hD.reg_κ k).1.expansion
  obtain ⟨Q, hQ, hPQ⟩ := hD.corner_match hP
  have hX : Tendsto (fun q => log s - log q) atTop atBot := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      tendsto_atBot_add_const_left atTop (log s) (tendsto_neg_atTop_atBot.comp tendsto_log_atTop)
  have hs0 := tendsto_softL_atBot.comp hX
  have h1 := hD.tendsto_model hP (X := fun q => log s - log q)
    (W := fun q => log q - softL (log s - log q)) (B := |log s| + 1)
    (tendsto_abs_atBot_atTop.comp hX) (by
      filter_upwards [hs0.eventually_le_const one_pos, tendsto_log_atTop.eventually_ge_atTop 1]
        with q k1 k3
      have k2 := softL_nonneg (log s - log q)
      simp only [Function.comp_apply] at k1
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (log s), le_abs_self (log s),
        neg_abs_le (log s - log q), abs_nonneg (log s - log q)])
  have hW : Tendsto (fun q => log q - softL (log s - log q)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_log_atTop)
    filter_upwards [hs0.eventually_le_const one_pos] with q k1
    simp only [Function.comp_apply] at k1
    linarith
  have hS : Tendsto (fun q => log s - softL (log s - log q)) atTop (𝓝 (log s)) := by
    simpa using hs0.const_sub (log s)
  have h2 := tendsto_finsetSum (Finset.range K) fun k _ =>
    ((hQ k).comp hW).mul (hS.pow k)
  simp only [zero_mul, Finset.sum_const_zero] at h2
  have h3 := cutTail_sub (K := K) hD.reg_κ (δ := fun q => softL (log s - log q)) (Z := log)
    (fun n => ((softL_mul_pow (log s) n).comp hX).congr fun q => by simp) (log s)
  have h4 := (h1.add h2).add h3
  simp only [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hX.eventually_le_atBot 0, eventually_gt_atTop 0] with q k1 k2
  have e0 : log s - log q + (log q - softL (log s - log q)) = log s - softL (log s - log q) := by
    ring
  have e1 : cutF D (log s - log q) (log q - softL (log s - log q)) =
      D (q * s / (q + s)) (q ^ 2 / (q + s)) := by
    rw [cutF, e0, cut_exp_sub, cut_exp_sub, exp_sub, exp_log hs, exp_log k2]
    congr 1 <;> field_simp
  have e2 := hPQ (log s - softL (log s - log q)) (log q - softL (log s - log q))
  rw [e1, cutM, wexpCut_of_nonpos k1, cutPoly_eval, cutTail, cutRay, exp_log hs]
  simp only [Function.comp_apply, e0, mul_sub, sub_mul, Finset.sum_sub_distrib,
    mul_comm (κ _ _)]
  linear_combination e2

/-- **The data in `(V, q)` follow.** -/
theorem cutLt (hD : CutLtBase D K h c κ H Φ) : CutLt D K h c κ H Φ where
  w_zero := hD.w_zero
  w_top := hD.w_top
  q_zero := hD.q_zero
  q_top := hD.q_top
  vanish _ hq := hD.vanish hq
  lim_H := hD.lim_H
  lim_Φ := hD.lim_Φ
  lim_h := hD.lim_h
  lim_h' _ hq := hD.lim_h' hq
  lim_c := hD.lim_c
  lim_c' _ hw := hD.lim_c' hw
  lim_κ := hD.lim_κ
  lim_κ' _ hs := hD.lim_κ' hs

end CutLtBase

end QED.Polylog
