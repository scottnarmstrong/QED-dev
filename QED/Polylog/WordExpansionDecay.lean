/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCutOuter
public import QED.Polylog.WordExpansionSystem
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# The expansion class under the change `log w = log q - log (1 + V)`

* `WexpReg`: one-variable functions of the class with a derivative in the class;
* `WexpReg.soft_ray`, `WexpReg.soft_flat`: such a function along `log w` and `log s` in the
  coordinates `(V, q)`;
* `WexpMem.flat_of_ray`: without a limit on the ray, the ray is absent;
* `WexpMem.decay`: a function with zero tails in `X` is a sum of decaying ray terms, up to a term
  that decays in both variables.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {M : Set ℝ} {f : ℝ → ℝ → ℝ} {h η : ℝ → ℝ} {a : ℝ}

/-! ### Bounds in both variables -/

/-- A two-sided bound gives a small term. -/
theorem WexpFam.of_bound (hm : Measurable (Function.uncurry f))
    (hc : ∀ Y, 0 ≤ Y → Continuous fun X => f X Y) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hb : ∀ X Y, 0 ≤ Y → |f X Y| ≤ C * exp (-ε * |X| - ε * Y)) : WexpFam (-ε) f := by
  have key {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : WexpRate ς (-ε) fun X Y => f X Y - 0 := by
    refine ⟨ε, hε, fun δ h1 h2 => ⟨C, hC, fun X Y hY => ?_⟩⟩
    beta_reduce
    rw [sub_zero]
    refine (hb X Y hY).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC)
    have h3 : -|X| ≤ ς * X := by
      rcases hς with rfl | rfl
      · simpa using neg_abs_le X
      · simpa using le_abs_self X
    nlinarith [mul_le_mul_of_nonneg_left h3 h1.le, mul_le_mul_of_nonneg_right h2.le (abs_nonneg X)]
  exact ⟨hm, hc, ⟨_, .zero, key (.inl rfl)⟩, ⟨_, .zero, key (.inr rfl)⟩⟩

/-- Polynomials of functions of the class. -/
theorem WexpMem.poly_comp (h0 : 0 ∈ M) (hf : WexpMem M f) (P : Polynomial ℝ) :
    WexpMem M fun X Y => P.eval (f X Y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    refine (WexpMem.const h0 c).mul ?_
    induction n with
    | zero => simpa using WexpMem.const h0 1
    | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem WexpMem.pow (h0 : 0 ∈ M) (hf : WexpMem M f) (n : ℕ) :
    WexpMem M fun X Y => f X Y ^ n := by simpa using hf.poly_comp h0 (.X ^ n)

theorem WexpMem.of_left (h0 : 0 ∈ M) (hh : WexpE h) : WexpMem M fun X _ => h X :=
  (WexpMem.ray 0 h0 hh).congr fun X Y _ => by simp

theorem WexpMem.right (h0 : 0 ∈ M) : WexpMem M fun _ Y => Y := by
  simpa using WexpMem.poly_right h0 .X 0 1

theorem WexpMem.finset_sum (h0 : 0 ∈ M) {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ i ∈ s, WexpMem M (F i)) : WexpMem M fun X Y => ∑ i ∈ s, F i X Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WexpMem.const h0 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem wexpE_cut_compl : WexpE fun X => 1 - wexpCut X := by
  simpa [sub_eq_add_neg] using (WexpE.const 1).add ((WexpE.const (-1)).mul wexpE_cut)

theorem WexpE.sub (hh : WexpE h) (hη : WexpE η) : WexpE fun X => h X - η X := by
  simpa [sub_eq_add_neg] using hh.add ((WexpE.const (-1)).mul hη)

/-! ### Regular one-variable functions -/

/-- Functions of the one-variable class with a derivative in the class. -/
def WexpReg (η : ℝ → ℝ) : Prop :=
  WexpE η ∧ ∃ η', WexpE η' ∧ ∀ T, HasDerivAt η (η' T) T

theorem WexpReg.neg (hη : WexpReg η) : WexpReg fun T => η (-T) := by
  obtain ⟨h1, η', h2, h3⟩ := hη
  refine ⟨h1.neg, fun T => -1 * η' (-T), (WexpE.const (-1)).mul h2.neg, fun T => ?_⟩
  have := (h3 (-T)).comp T (hasDerivAt_neg T)
  simpa [Function.comp_def, mul_comm] using this

/-- A regular function minus its polynomial at `+∞` decays, together with its differences. -/
theorem WexpReg.split (hη : WexpReg η) : ∃ (Q : Polynomial ℝ) (ε C : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧
    0 ≤ C ∧ (∀ T, |η T - Q.eval T| ≤ C * exp (-ε * T)) ∧
    ∀ S T, S ≤ T → |(η S - Q.eval S) - (η T - Q.eval T)| ≤ C * (T - S) * exp (-ε * S) := by
  obtain ⟨h1, η', h2, h3⟩ := hη
  obtain ⟨_, Q, _, r1⟩ := h1.expansion
  have hu : WexpE fun T => η' T - Q.derivative.eval T := h2.sub (WexpE.poly _)
  obtain ⟨_, q, _, r2⟩ := hu.expansion
  have hd (T : ℝ) : HasDerivAt (fun T => η T - Q.eval T) (η' T - Q.derivative.eval T) T :=
    (h3 T).sub (Q.hasDerivAt T)
  -- the derivative has no polynomial part
  have hq : q = 0 := by
    obtain ⟨p, hp⟩ := hu.near 0 1
    have e1 : p = q := hp.eq_of_tendsto (by
      simpa using r2.pow_tendsto 0 0)
    obtain ⟨p', hp', hn⟩ := (hp.congr' (g' := fun T => η' T - Q.derivative.eval T)
      fun T _ => by simp).of_hasDerivAt fun T _ => hd T
    have e2 : p' = 0 := hn.eq_of_tendsto (by simpa using r1.pow_tendsto 0 0)
    rw [← e1, ← hp', e2, Polynomial.derivative_zero]
  subst hq
  obtain ⟨e, he, r1⟩ := r1
  obtain ⟨e', he', r2⟩ := r2
  have hm : 0 < min (min e e') 1 := lt_min (lt_min he he') one_pos
  set ε := min (min e e') 1 / 2 with hε
  have k0 : ε < min (min e e') 1 := half_lt_self hm
  obtain ⟨C, hC, r1⟩ := r1 ε (half_pos hm)
    (k0.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨C', hC', r2⟩ := r2 ε (half_pos hm)
    (k0.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨Q, ε, max C C', half_pos hm, ?_, hC.trans (le_max_left _ _), fun T => ?_,
    fun S T hST => ?_⟩
  · rw [hε]
    linarith [min_le_right (min e e') 1]
  · refine (r1 T 0 le_rfl).trans ?_
    rw [show -1 * ε * T + 0 * 0 = -ε * T by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · have := (convex_Icc S T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun T => η T - Q.eval T) (C := max C C' * exp (-ε * S))
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_) (right_mem_Icc.2 hST)
      (left_mem_Icc.2 hST)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm S T,
        abs_of_nonneg (sub_nonneg.2 hST)] at this
      exact this.trans_eq (by ring)
    · have k1 := r2 x 0 le_rfl
      beta_reduce at k1
      rw [Polynomial.eval_zero, sub_zero, show -1 * ε * x + 0 * 0 = -ε * x by ring] at k1
      refine k1.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
        (hC'.trans (le_max_right _ _)))
      nlinarith [mul_le_mul_of_nonneg_left hx.1 (half_pos hm).le]

/-! ### `log (1 + V)` -/

/-- `log (1 + V)` in terms of `X = log V`. -/
noncomputable def softL (X : ℝ) : ℝ := log (1 + exp X)

theorem softL_nonneg (X : ℝ) : 0 ≤ softL X := log_nonneg (by linarith [exp_pos X])

theorem softL_le_exp (X : ℝ) : softL X ≤ exp X := by
  have := log_le_sub_one_of_pos (show 0 < 1 + exp X by positivity)
  unfold softL
  linarith

theorem softL_neg (X : ℝ) : softL (-X) = softL X - X := by
  unfold softL
  rw [show 1 + exp (-X) = (1 + exp X) / exp X by rw [exp_neg]; field_simp; ring,
    log_div (by positivity) (exp_pos X).ne', log_exp]

theorem softL_ge (X : ℝ) : X ≤ softL X := by linarith [softL_nonneg (-X), softL_neg X]

theorem softL_le (X : ℝ) : softL X ≤ |X| + 1 := by
  rcases le_total 0 X with h | h
  · have := softL_le_exp (-X)
    rw [softL_neg] at this
    have h2 : exp (-X) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg h]
    linarith
  · have h2 : exp X ≤ 1 := exp_le_one_iff.2 h
    linarith [softL_le_exp X, abs_nonneg X]

theorem continuous_softL : Continuous softL := by
  unfold softL
  exact Continuous.log (by fun_prop) fun X => by positivity

theorem softL_rate : WexpRate 1 0 fun X _ => softL X := by
  refine ⟨1, one_pos, fun ε h0 h1 => ⟨1 / ε + 1, by positivity, fun X Y _ => ?_⟩⟩
  beta_reduce
  rw [abs_of_nonneg (softL_nonneg X), one_mul, zero_mul, add_zero]
  have hp := exp_pos (ε * X)
  rcases le_total X 0 with h | h
  · refine ((softL_le_exp X).trans (exp_le_exp.2 (show X ≤ ε * X by nlinarith))).trans ?_
    have : 0 ≤ 1 / ε * exp (ε * X) := by positivity
    linarith
  · refine (softL_le X).trans ?_
    rw [abs_of_nonneg h]
    have k1 := add_one_le_exp (ε * X)
    have k2 : X ≤ 1 / ε * exp (ε * X) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      linarith
    have k3 : 1 ≤ exp (ε * X) := one_le_exp (by positivity)
    linarith

theorem wexpE_softL : WexpE softL := by
  refine ⟨continuous_softL.measurable.comp measurable_fst, fun _ _ => continuous_softL,
    ⟨_, .zero, by simpa using softL_rate⟩, ⟨fun X _ => X, ?_, ?_⟩⟩
  · simpa using WexpPoly.mono (a := 0) 1 (fun _ => 1) measurable_const 1 fun Y _ => by simp
  · exact softL_rate.neg.congr fun X Y _ => softL_neg X

/-- Along `log s = log q - log (1 + 1 / V)` a regular function has the rays `0` and `1`. -/
theorem WexpReg.soft_ray (hη : WexpReg η) :
    WexpMem {0, 1} fun X Y => η (Y - softL (-X)) := by
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨Q, ε, C, hε, hε2, hC, b1, b2⟩ := hη.split
  have hc : Continuous η := WexpFam.cont hη.1 0 le_rfl
  have hQ := Q.continuous
  have hcut : Continuous wexpCut := WexpFam.cont wexpE_cut 0 le_rfl
  have hL := continuous_softL
  set u : ℝ → ℝ := fun T => η T - Q.eval T with hu
  have huc : Continuous u := by fun_prop
  have huE : WexpE u := hη.1.sub (WexpE.poly Q)
  -- moving the argument by `softL`
  have key (X Z : ℝ) (hX : X ≤ 1) :
      |u (Z - softL X) - u Z| ≤ C * exp 2 * exp (X - ε * Z) := by
    refine (b2 _ _ (sub_le_self _ (softL_nonneg X))).trans ?_
    have k1 : softL X ≤ 4 :=
      (softL_le_exp X).trans ((exp_le_exp.2 hX).trans (by linarith [exp_one_lt_d9]))
    rw [sub_sub_cancel, mul_assoc, mul_assoc C, ← exp_add]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (mul_le_mul_of_nonneg_right (softL_le_exp X) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith [softL_nonneg X])
  set r : ℝ → ℝ → ℝ := fun X Y => u (Y - softL (-X)) -
    (wexpCut X * u (X + Y) + (1 - wexpCut X) * u Y) with hr
  have hrb (X Y : ℝ) (hY : 0 ≤ Y) : |r X Y| ≤ C * exp 4 * exp (-ε * |X| - ε * Y) := by
    have e : r X Y = wexpCut X * (u (X + Y - softL X) - u (X + Y)) +
        (1 - wexpCut X) * (u (Y - softL (-X)) - u Y) := by
      rw [hr, show X + Y - softL X = Y - softL (-X) by rw [softL_neg]; ring]
      ring
    have c0 : 0 ≤ wexpCut X := le_max_left _ _
    have c1 : wexpCut X ≤ 1 := max_le zero_le_one (min_le_left _ _)
    set B := C * exp 4 * exp (-ε * |X| - ε * Y) with hB
    have k1 : wexpCut X * |u (X + Y - softL X) - u (X + Y)| ≤ wexpCut X * B := by
      rcases le_total X 1 with hX | hX
      · refine mul_le_mul_of_nonneg_left ((key X (X + Y) hX).trans ?_) c0
        rw [hB, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
        rcases abs_cases X with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
      · rw [wexpCut_of_one_le hX, zero_mul, zero_mul]
    have k2 : (1 - wexpCut X) * |u (Y - softL (-X)) - u Y| ≤ (1 - wexpCut X) * B := by
      rcases le_total 0 X with hX | hX
      · refine mul_le_mul_of_nonneg_left ((key (-X) Y (by linarith)).trans ?_) (by linarith)
        rw [hB, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
        rw [abs_of_nonneg hX]
        nlinarith
      · rw [wexpCut_of_nonpos hX, sub_self, zero_mul, zero_mul]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg (sub_nonneg.2 c1)]
    linarith
  have hrF : WexpFam (-ε) r := .of_bound (Continuous.measurable (by fun_prop))
    (fun Y _ => by fun_prop) hε (by positivity) hrb
  have t1 : WexpMem {0, 1} fun X Y => Q.eval (Y - softL (-X)) :=
    ((WexpMem.right h0).sub (.of_left h0 wexpE_softL.neg)).poly_comp h0 Q
  have t2 : WexpMem {0, 1} fun X Y => wexpCut X * u (X + Y) :=
    (WexpMem.of_left h0 wexpE_cut).mul ((WexpMem.ray 0 h1 huE).congr fun X Y _ => by simp)
  have t3 : WexpMem {0, 1} fun X Y => (1 - wexpCut X) * u Y :=
    (WexpMem.of_left h0 wexpE_cut_compl).mul ((WexpMem.right_var h0 huE (.inl rfl)).congr
      fun X Y _ => by simp)
  refine ((t1.add (t2.add t3)).add (.small (neg_lt_zero.2 hε) hrF)).congr fun X Y _ => ?_
  simp only [hr, hu]
  ring

/-- Along `log q + log (1 + V)` a regular function has the ray `0` only. -/
theorem WexpReg.soft_flat (hη : WexpReg η) : WexpMem {0} fun X Y => η (Y + softL X) := by
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  obtain ⟨Q, ε, C, hε, hε2, hC, b1, b2⟩ := hη.split
  have hc : Continuous η := WexpFam.cont hη.1 0 le_rfl
  have hQ := Q.continuous
  have hcut : Continuous wexpCut := WexpFam.cont wexpE_cut 0 le_rfl
  have hL := continuous_softL
  set u : ℝ → ℝ := fun T => η T - Q.eval T with hu
  have huc : Continuous u := by fun_prop
  have huE : WexpE u := hη.1.sub (WexpE.poly Q)
  set r : ℝ → ℝ → ℝ := fun X Y => u (Y + softL X) - wexpCut X * u Y with hr
  have hrb (X Y : ℝ) (hY : 0 ≤ Y) : |r X Y| ≤ C * exp 4 * exp (-ε * |X| - ε * Y) := by
    have e : r X Y = wexpCut X * (u (Y + softL X) - u Y) +
        (1 - wexpCut X) * u (Y + softL X) := by
      rw [hr]
      ring
    have c0 : 0 ≤ wexpCut X := le_max_left _ _
    have c1 : wexpCut X ≤ 1 := max_le zero_le_one (min_le_left _ _)
    set B := C * exp 4 * exp (-ε * |X| - ε * Y) with hB
    have k1 : wexpCut X * |u (Y + softL X) - u Y| ≤ wexpCut X * B := by
      rcases le_total X 1 with hX | hX
      · refine mul_le_mul_of_nonneg_left ?_ c0
        rw [abs_sub_comm]
        refine (b2 _ _ (le_add_of_nonneg_right (softL_nonneg X))).trans ?_
        rw [add_sub_cancel_left, mul_assoc, hB, mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left ?_ hC
        refine (mul_le_mul_of_nonneg_right (softL_le_exp X) (exp_pos _).le).trans ?_
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        rcases abs_cases X with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
      · rw [wexpCut_of_one_le hX, zero_mul, zero_mul]
    have k2 : (1 - wexpCut X) * |u (Y + softL X)| ≤ (1 - wexpCut X) * B := by
      rcases le_total 0 X with hX | hX
      · refine mul_le_mul_of_nonneg_left ((b1 _).trans ?_) (by linarith)
        rw [hB, mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
        rw [abs_of_nonneg hX]
        nlinarith [softL_ge X]
      · rw [wexpCut_of_nonpos hX, sub_self, zero_mul, zero_mul]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg (sub_nonneg.2 c1)]
    linarith
  have hrF : WexpFam (-ε) r := .of_bound (Continuous.measurable (by fun_prop))
    (fun Y _ => by fun_prop) hε (by positivity) hrb
  have t1 : WexpMem {0} fun X Y => Q.eval (Y + softL X) :=
    ((WexpMem.right h0).add (.of_left h0 wexpE_softL)).poly_comp h0 Q
  have t2 : WexpMem {0} fun X Y => wexpCut X * u Y :=
    (WexpMem.of_left h0 wexpE_cut).mul ((WexpMem.right_var h0 huE (.inl rfl)).congr
      fun X Y _ => by simp)
  refine ((t1.add t2).add (.small (neg_lt_zero.2 hε) hrF)).congr fun X Y _ => ?_
  simp only [hr, hu]
  ring

/-! ### Rays without a limit -/

/-- If `f` tends to zero along the ray `X = T - Y`, the ray is absent. -/
theorem WexpMem.flat_of_ray (hf : WexpMem {0, 1} f)
    (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y) atTop (𝓝 0)) : WexpMem {0} f := by
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  obtain ⟨N, h1⟩ := hf.normal
  obtain ⟨a, b, ε, s, ha, hb, hε, hs, h1⟩ := h1 N le_rfl
  choose P Q hP hQ using fun k => (ha k).expansion
  have key (T Y : ℝ) : ∑ k ∈ Finset.range N, Y ^ k * (P k).eval (T - Y) +
      ∑ k ∈ Finset.range N, Y ^ k * b k T = 0 := by
    set R : Polynomial ℝ := ∑ k ∈ Finset.range N, .X ^ k * (P k).comp (.C T - .X) +
      ∑ k ∈ Finset.range N, .X ^ k * .C (b k T) with hR
    have e (Y : ℝ) : R.eval Y = ∑ k ∈ Finset.range N, Y ^ k * (P k).eval (T - Y) +
        ∑ k ∈ Finset.range N, Y ^ k * b k T := by
      simp only [hR, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub]
    have h2 : R = 0 := poly_eq_zero_of_tendsto (by
      have t1 : Tendsto (fun Y => ∑ k ∈ Finset.range N,
          Y ^ k * (a k (T - Y) - (P k).eval (T - Y))) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.range N) fun k _ => (hP k).neg.pow_tendsto k (-T)
        simp only [Finset.sum_const_zero] at this
        refine this.congr fun Y => Finset.sum_congr rfl fun k _ => ?_
        rw [show -(-T + Y) = T - Y by ring]
      have t3 := ((hA T).sub t1).sub (hs.along hε T (-1))
      simp only [sub_zero] at t3
      refine t3.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with Y hY
      rw [e, h1 _ Y hY, show T + -1 * Y = T - Y by ring, sub_add_cancel]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring)
    rw [← e, h2, Polynomial.eval_zero]
  have t1 : WexpMem {0} fun X Y => ∑ k ∈ Finset.range N, Y ^ k * (a k X - (P k).eval X) :=
    .finset_sum h0 _ fun k _ => (WexpMem.ray k h0 ((ha k).sub (WexpE.poly (P k)))).congr
      fun X Y _ => by simp
  refine (t1.add (.small hε hs)).congr fun X Y hY => ?_
  have h2 := key (X + Y) Y
  rw [add_sub_cancel_right] at h2
  rw [h1 X Y hY]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination -h2

/-! ### Decay in `X` -/

theorem WexpMem.normal_flat (hf : WexpMem {0} f) : ∃ N₀, ∀ N ≥ N₀, ∃ (a : ℕ → ℝ → ℝ)
    (ε : ℝ) (s : ℝ → ℝ → ℝ), (∀ k, WexpE (a k)) ∧ ε < 0 ∧ WexpFam ε s ∧
      ∀ X Y, 0 ≤ Y → f X Y = ∑ k ∈ Finset.range N, Y ^ k * a k X + s X Y := by
  have z : ∀ k, WexpE ((0 : ℕ → ℝ → ℝ) k) := fun _ => WexpE.const 0
  have zs : WexpFam (-1) fun _ _ => (0 : ℝ) :=
    ⟨measurable_const, fun _ _ => continuous_const, ⟨_, .zero, by simpa using WexpRate.zero⟩,
      ⟨_, .zero, by simpa using WexpRate.zero⟩⟩
  induction hf with
  | @ray k m hm h hh =>
    obtain rfl := mem_singleton_iff.1 hm
    refine ⟨k + 1, fun N hN => ⟨fun j => if j = k then h else 0, -1, _, fun j => ?_,
      by norm_num, zs, fun X Y _ => ?_⟩⟩
    · beta_reduce
      split_ifs
      · exact hh
      · exact WexpE.const 0
    · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun hk => absurd (Finset.mem_range.2 (by omega)) hk)]
      simp
  | @small ε hε s hs => exact ⟨0, fun N _ => ⟨0, ε, s, z, hε, hs, fun X Y _ => by simp⟩⟩
  | add _ _ h1 h2 =>
    obtain ⟨N₁, h1⟩ := h1
    obtain ⟨N₂, h2⟩ := h2
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨a, ε, s, ha, hε, hs, h1⟩ := h1 N ((le_max_left _ _).trans hN)
    obtain ⟨a', ε', s', ha', hε', hs', h2⟩ := h2 N ((le_max_right _ _).trans hN)
    refine ⟨fun k X => a k X + a' k X, max ε ε', _, fun k => (ha k).add (ha' k), max_lt hε hε',
      (hs.mono (le_max_left _ _)).add (hs'.mono (le_max_right _ _)), fun X Y hY => ?_⟩
    beta_reduce
    rw [h1 X Y hY, h2 X Y hY]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  | congr _ hfg h1 =>
    obtain ⟨N₀, h1⟩ := h1
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨a, ε, s, ha, hε, hs, h1⟩ := h1 N hN
    exact ⟨a, ε, s, ha, hε, hs, fun X Y hY => hfg X Y hY ▸ h1 X Y hY⟩

theorem WexpRate.fix {ς : ℝ} (hf : WexpRate ς a f) {Y₀ : ℝ} (h0 : 0 ≤ Y₀) :
    WexpRate ς 0 fun X _ => f X Y₀ := by
  obtain ⟨e, he, h1⟩ := hf
  refine ⟨e, he, fun ε h2 h3 => ?_⟩
  obtain ⟨C, hC, h1⟩ := h1 ε h2 h3
  refine ⟨C * exp (a * Y₀), by positivity, fun X Y _ => (h1 X Y₀ h0).trans_eq ?_⟩
  rw [mul_assoc C, ← exp_add]
  ring_nf

theorem WexpRate.tendsto_right (hf : WexpRate (-1) a f) {Y : ℝ} (h0 : 0 ≤ Y) :
    Tendsto (fun X => f X Y) atTop (𝓝 0) := by
  simpa using (hf.fix h0).pow_tendsto 0 0

/-- If the sum tends to zero for `X → ∞` at every `Y`, all parts have a rate there. -/
theorem wexp_rate_of_tendsto {N : ℕ} {e : ℕ → ℝ → ℝ} {s : ℝ → ℝ → ℝ} (he : ∀ k, WexpE (e k))
    (ha : a < 0) (hs : WexpFam a s) (hf : ∀ Y, 0 ≤ Y →
      Tendsto (fun X => ∑ k ∈ Finset.range N, Y ^ k * e k X + s X Y) atTop (𝓝 0)) :
    (∀ k < N, WexpRate (-1) 0 fun X _ => e k X) ∧ WexpRate (-1) a s := by
  choose P Q _ hQ using fun k => (he k).expansion
  obtain ⟨p, hp, hs⟩ := hs.right
  -- the polynomials cancel
  have key (X Y : ℝ) (hY : 0 ≤ Y) :
      ∑ k ∈ Finset.range N, Y ^ k * (Q k).eval X + p X Y = 0 := by
    obtain ⟨q, hq⟩ := hp.restrict Y
    set R : Polynomial ℝ := ∑ k ∈ Finset.range N, .C (Y ^ k) * Q k + q with hR
    have e1 (X : ℝ) : R.eval X = ∑ k ∈ Finset.range N, Y ^ k * (Q k).eval X + p X Y := by
      simp only [hR, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, hq]
    have h2 : R = 0 := poly_eq_zero_of_tendsto (by
      have t1 : Tendsto (fun X => ∑ k ∈ Finset.range N, Y ^ k * (e k X - (Q k).eval X))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range N) fun k _ =>
          ((hQ k).pow_tendsto 0 0).const_mul (Y ^ k)
      have t2 := hs.tendsto_right hY
      have t3 := ((hf Y hY).sub t1).sub t2
      simp only [sub_zero] at t3
      refine t3.congr fun X => ?_
      rw [e1]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring)
    rw [← e1, h2, Polynomial.eval_zero]
  have key2 (X : ℝ) : (∀ k < N, (Q k).eval X = 0) := by
    set R : Polynomial ℝ := ∑ k ∈ Finset.range N, .monomial k ((Q k).eval X) with hR
    have h2 : R = 0 := poly_eq_zero_of_tendsto (by
      have t1 := ((WexpFam.of_poly hp).along ha X 0).const_mul (-1)
      rw [mul_zero] at t1
      refine t1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with Y hY
      simp only [hR, Polynomial.eval_finsetSum, Polynomial.eval_monomial, zero_mul, add_zero,
        mul_comm (Polynomial.eval X _)]
      linear_combination -key X Y hY)
    intro k hk
    have h4 : R.coeff k = (Q k).eval X := by
      simp [hR, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk]
    rw [← h4, h2, Polynomial.coeff_zero]
  refine ⟨fun k hk => (hQ k).congr fun X Y _ => by rw [key2 X k hk, sub_zero],
    hs.congr fun X Y hY => ?_⟩
  have h3 := key X Y hY
  rw [Finset.sum_eq_zero fun k hk => by rw [key2 X k (Finset.mem_range.1 hk), mul_zero],
    zero_add] at h3
  rw [h3, sub_zero]

/-- Uniform constants for finitely many bounds. -/
theorem exists_uniform_bound (N : ℕ) (P : ℕ → ℝ → ℝ → Prop)
    (hP : ∀ k ε ε' C C', 0 < ε' → ε' ≤ ε → 0 ≤ C → C ≤ C' → P k ε C → P k ε' C')
    (h : ∀ k < N, ∃ ε > 0, ∃ C ≥ 0, P k ε C) : ∃ ε > 0, ∃ C ≥ 0, ∀ k < N, P k ε C := by
  induction N with
  | zero => exact ⟨1, one_pos, 0, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨ε, h1, C, h2, h3⟩ := ih fun k hk => h k (hk.trans N.lt_succ_self)
    obtain ⟨ε', h1', C', h2', h3'⟩ := h N N.lt_succ_self
    refine ⟨min ε ε', lt_min h1 h1', max C C', h2.trans (le_max_left _ _), fun k hk => ?_⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with hk | rfl
    · exact hP _ _ _ _ _ (lt_min h1 h1') (min_le_left _ _) h2 (le_max_left _ _) (h3 k hk)
    · exact hP _ _ _ _ _ (lt_min h1 h1') (min_le_right _ _) h2' (le_max_right _ _) h3'

/-- Rates at both ends give a two-sided bound. -/
theorem WexpRate.two_sided (h1 : WexpRate 1 a f) (h2 : WexpRate (-1) a f) :
    ∃ e > 0, ∀ ε, 0 < ε → ε < e → ∃ C ≥ 0, ∀ X Y, 0 ≤ Y →
      |f X Y| ≤ C * exp (-ε * |X| + a * Y) := by
  obtain ⟨e, he, h1⟩ := h1
  obtain ⟨e', he', h2⟩ := h2
  refine ⟨min e e', lt_min he he', fun ε k1 k2 => ?_⟩
  obtain ⟨C, hC, h1⟩ := h1 ε k1 (k2.trans_le (min_le_left _ _))
  obtain ⟨C', hC', h2⟩ := h2 ε k1 (k2.trans_le (min_le_right _ _))
  refine ⟨max C C', hC.trans (le_max_left _ _), fun X Y hY => ?_⟩
  rcases abs_cases X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · refine (h2 X Y hY).trans ?_
    rw [show -1 * ε * X = -ε * X by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  · refine (h1 X Y hY).trans ?_
    rw [show -ε * -X = 1 * ε * X by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le

/-- **Decay.** A function without rays that vanishes for `X → ±∞` at every `Y` is a sum of terms
`Y ^ k e_k (X)` with decaying `e_k`, up to a term that decays in both variables. -/
theorem WexpMem.decay (hf : WexpMem {0} f)
    (hr : ∀ Y, 0 ≤ Y → Tendsto (fun X => f X Y) atTop (𝓝 0))
    (hl : ∀ Y, 0 ≤ Y → Tendsto (fun X => f X Y) atBot (𝓝 0)) :
    ∃ (N : ℕ) (e : ℕ → ℝ → ℝ), ∃ ε > 0, ∃ C ≥ 0, (∀ k, WexpE (e k)) ∧
      (∀ k < N, ∀ X, |e k X| ≤ C * exp (-ε * |X|)) ∧ ∀ X Y, 0 ≤ Y →
        |f X Y - ∑ k ∈ Finset.range N, Y ^ k * e k X| ≤ C * exp (-ε * |X| - ε * Y) := by
  obtain ⟨N, h1⟩ := hf.normal_flat
  obtain ⟨e, a, s, he, ha, hs, h1⟩ := h1 N le_rfl
  obtain ⟨r1, r2⟩ := wexp_rate_of_tendsto he ha hs fun Y hY =>
    (hr Y hY).congr fun X => h1 X Y hY
  obtain ⟨l1, l2⟩ := wexp_rate_of_tendsto (fun k => (he k).neg) ha hs.neg fun Y hY =>
    ((hl Y hY).comp tendsto_neg_atTop_atBot).congr fun X => h1 (-X) Y hY
  have l1 (k : ℕ) (hk : k < N) : WexpRate 1 0 fun X _ => e k X := by
    simpa using (l1 k hk).neg
  have l2 : WexpRate 1 a s := by simpa using l2.neg
  obtain ⟨ε, h2, C, h3, h4⟩ := exists_uniform_bound N
    (fun k ε C => ∀ X, |e k X| ≤ C * exp (-ε * |X|))
    (fun k ε ε' C C' k1 k2 k3 k4 k5 X => (k5 X).trans (mul_le_mul k4 (exp_le_exp.2 (by
      nlinarith [abs_nonneg X])) (exp_pos _).le (k3.trans k4))) fun k hk => by
        obtain ⟨e₀, he₀, h⟩ := (l1 k hk).two_sided (r1 k hk)
        obtain ⟨C, hC, h⟩ := h _ (half_pos he₀) (half_lt_self he₀)
        exact ⟨_, half_pos he₀, C, hC, fun X => by simpa using h X 0 le_rfl⟩
  obtain ⟨e₀, he₀, h5⟩ := l2.two_sided r2
  obtain ⟨C', hC', h5⟩ := h5 _ (half_pos he₀) (half_lt_self he₀)
  have hm : 0 < min ε (min (e₀ / 2) (-a)) := lt_min h2 (lt_min (half_pos he₀) (by linarith))
  have m1 : min ε (min (e₀ / 2) (-a)) ≤ ε := min_le_left _ _
  have m2 : min ε (min (e₀ / 2) (-a)) ≤ e₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ε (min (e₀ / 2) (-a)) ≤ -a := (min_le_right _ _).trans (min_le_right _ _)
  set δ := min ε (min (e₀ / 2) (-a))
  refine ⟨N, e, δ, hm, max C C', h3.trans (le_max_left _ _), he, fun k hk X => ?_,
    fun X Y hY => ?_⟩
  · refine (h4 k hk X).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (h3.trans (le_max_left _ _)))
    nlinarith [abs_nonneg X]
  · rw [h1 X Y hY, add_sub_cancel_left]
    refine (h5 X Y hY).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (h3.trans (le_max_left _ _)))
    nlinarith [abs_nonneg X, mul_le_mul_of_nonneg_right m3 hY]

end QED.Polylog
