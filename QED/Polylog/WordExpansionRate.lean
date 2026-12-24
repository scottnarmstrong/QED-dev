/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exponential rates in logarithmic coordinates

The two variables of an expansion are `X = log x` and `Y = -log y ≥ 0`. `WexpRate ς a g` says that
`g X Y` is `O(exp (ς ε X + a Y))` for every small `ε > 0`; for `ς = 1` this is a power decay as
`x → 0`, for `ς = -1` as `x → ∞`, both with the power `y ^ (-a)` in the second variable. The bounds
are asked for on the whole line in `X`, so that no case distinction is needed later.

`WexpPoly a P` says that `P` is a polynomial in `X` whose coefficients are `O(exp (a Y))`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-- `g` decays exponentially in the direction `-ς X`, at every rate below `e`. -/
def WexpRateAt (e ς a : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 ≤ Y →
    |g X Y| ≤ C * exp (ς * ε * X + a * Y)

/-- `g` decays exponentially in the direction `-ς X`, at every small rate. -/
def WexpRate (ς a : ℝ) (g : ℝ → ℝ → ℝ) : Prop := ∃ e : ℝ, 0 < e ∧ WexpRateAt e ς a g

/-- `f` grows more slowly than every exponential in `X`. -/
def WexpGrow (a : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 ≤ Y → |f X Y| ≤ C * exp (ε * |X| + a * Y)

/-- Polynomials in `X` with measurable coefficients of size `exp (a Y)`. -/
inductive WexpPoly (a : ℝ) : (ℝ → ℝ → ℝ) → Prop
  | mono (k : ℕ) (c : ℝ → ℝ) (hc : Measurable c) (C : ℝ)
      (h : ∀ Y, 0 ≤ Y → |c Y| ≤ C * exp (a * Y)) : WexpPoly a fun X Y => c Y * X ^ k
  | add {f g : ℝ → ℝ → ℝ} (hf : WexpPoly a f) (hg : WexpPoly a g) :
      WexpPoly a fun X Y => f X Y + g X Y

variable {ς a b : ℝ} {f g f' g' : ℝ → ℝ → ℝ}

/-- Powers are smaller than exponentials. -/
theorem wexp_pow_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, |X| ^ n ≤ C * exp (ε * |X|) := by
  refine ⟨n.factorial / ε ^ n, by positivity, fun X => ?_⟩
  have h := pow_div_factorial_le_exp (ε * |X|) (by positivity) n
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- A rate absorbs slow growth. -/
theorem WexpRateAt.mul_grow {e : ℝ} (hς : ς = 1 ∨ ς = -1) (h : WexpRateAt e ς a f)
    (hg : WexpGrow b g) :
    WexpRateAt e ς (a + b) fun X Y => f X Y * g X Y := by
  intro ε h1 h2
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ ε + δ < e :=
    ⟨min ε (e - ε) / 2, by have := lt_min h1 (sub_pos.2 h2); linarith,
      by have := min_le_left ε (e - ε); linarith, by have := min_le_right ε (e - ε); linarith⟩
  obtain ⟨C₁, hC₁, k₁⟩ := h (ε - δ) (by linarith) (by linarith)
  obtain ⟨C₂, hC₂, k₂⟩ := h (ε + δ) (by linarith) hδ2
  obtain ⟨C₃, hC₃, k₃⟩ := hg δ hδ
  refine ⟨(C₁ + C₂) * C₃, by positivity, fun X Y hY => ?_⟩
  have key : |f X Y| ≤ (C₁ + C₂) * exp (ς * ε * X - δ * |X| + a * Y) := by
    have p₁ := mul_nonneg hC₁ (exp_pos (ς * ε * X - δ * |X| + a * Y)).le
    have p₂ := mul_nonneg hC₂ (exp_pos (ς * ε * X - δ * |X| + a * Y)).le
    rw [add_mul]
    rcases hς with rfl | rfl <;> rcases abs_cases X with ⟨hX, _⟩ | ⟨hX, _⟩ <;>
      rw [hX] at p₁ p₂ ⊢
    · refine (k₁ X Y hY).trans (le_add_of_le_of_nonneg (le_of_eq ?_) p₂); ring_nf
    · refine (k₂ X Y hY).trans (le_add_of_nonneg_of_le p₁ (le_of_eq ?_)); ring_nf
    · refine (k₂ X Y hY).trans (le_add_of_nonneg_of_le p₁ (le_of_eq ?_)); ring_nf
    · refine (k₁ X Y hY).trans (le_add_of_le_of_nonneg (le_of_eq ?_) p₂); ring_nf
  rw [abs_mul]
  calc
    _ ≤ (C₁ + C₂) * exp (ς * ε * X - δ * |X| + a * Y) * (C₃ * exp (δ * |X| + b * Y)) :=
      mul_le_mul key (k₃ X Y hY) (abs_nonneg _) (by positivity)
    _ = (C₁ + C₂) * C₃ * (exp (ς * ε * X - δ * |X| + a * Y) * exp (δ * |X| + b * Y)) := by ring
    _ = _ := by rw [← exp_add]; ring_nf

namespace WexpRate

theorem congr (h : WexpRate ς a f) (hfg : ∀ X Y, 0 ≤ Y → f X Y = g X Y) : WexpRate ς a g := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, h⟩ := h ε h1 h2
  exact ⟨C, hC, fun X Y hY => hfg X Y hY ▸ h X Y hY⟩

theorem add (hf : WexpRate ς a f) (hg : WexpRate ς a g) :
    WexpRate ς a fun X Y => f X Y + g X Y := by
  obtain ⟨e, he, h⟩ := hf
  obtain ⟨e', he', h'⟩ := hg
  refine ⟨min e e', lt_min he he', fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, h⟩ := h ε h1 (h2.trans_le (min_le_left _ _))
  obtain ⟨C', hC', h'⟩ := h' ε h1 (h2.trans_le (min_le_right _ _))
  refine ⟨C + C', by positivity, fun X Y hY => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h X Y hY) (h' X Y hY)

theorem zero : WexpRate ς a fun _ _ => 0 :=
  ⟨1, one_pos, fun _ _ _ => ⟨0, le_rfl, fun X Y _ => by simp⟩⟩

theorem mono (h : WexpRate ς a f) (hab : a ≤ b) : WexpRate ς b f := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, h⟩ := h ε h1 h2
  refine ⟨C, hC, fun X Y hY => (h X Y hY).trans ?_⟩
  gcongr

/-- A rate absorbs slow growth. -/
theorem mul_grow (hς : ς = 1 ∨ ς = -1) (hf : WexpRate ς a f) (hg : WexpGrow b g) :
    WexpRate ς (a + b) fun X Y => f X Y * g X Y := hf.imp fun _ h => ⟨h.1, h.2.mul_grow hς hg⟩

theorem const_mul (hς : ς = 1 ∨ ς = -1) (hf : WexpRate ς a f) (c : ℝ) :
    WexpRate ς a fun X Y => c * f X Y := by
  have h : WexpGrow 0 fun _ _ => c := fun ε hε => ⟨|c|, abs_nonneg c, fun X Y _ =>
    le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (by positivity))⟩
  simpa [mul_comm] using hf.mul_grow hς h

theorem sub (hς : ς = 1 ∨ ς = -1) (hf : WexpRate ς a f) (hg : WexpRate ς a g) :
    WexpRate ς a fun X Y => f X Y - g X Y := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul hς (-1))

/-- A one-variable rate along the ray `X + m Y`, at the cost of a small power of `y`. -/
theorem shift {h : ℝ → ℝ} (hh : WexpRate ς 0 fun X _ => h X) (hς : ς = 1 ∨ ς = -1) (m : ℝ)
    (ha : 0 < a) : WexpRate ς a fun X Y => h (X + m * Y) := by
  obtain ⟨e, he, hh⟩ := hh
  refine ⟨min e (a / (|m| + 1)), lt_min he (by positivity), fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, hh⟩ := hh ε h1 (h2.trans_le (min_le_left _ _))
  refine ⟨C, hC, fun X Y hY => (hh (X + m * Y) 0 le_rfl).trans ?_⟩
  have h3 : ε * (|m| + 1) < a := (lt_div_iff₀ (by positivity)).1 (h2.trans_le (min_le_right _ _))
  have h4 : ς * m ≤ |m| := by
    rcases hς with rfl | rfl
    · simpa using le_abs_self m
    · simpa using neg_abs_le m |> neg_le_neg
  have h5 : ς * ε * m * Y ≤ a * Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY
    nlinarith
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC

end WexpRate

namespace WexpGrow

theorem add (hf : WexpGrow a f) (hg : WexpGrow a g) : WexpGrow a fun X Y => f X Y + g X Y := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf ε hε
  obtain ⟨C', hC', h'⟩ := hg ε hε
  refine ⟨C + C', by positivity, fun X Y hY => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h X Y hY) (h' X Y hY)

/-- Growth from the decomposition at the two ends. -/
theorem of_rate (hf : WexpGrow a f) (h1 : WexpRate 1 a fun X Y => g X Y - f X Y)
    (hf' : WexpGrow a f') (h2 : WexpRate (-1) a fun X Y => g X Y - f' X Y) : WexpGrow a g := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf ε hε
  obtain ⟨C', hC', h'⟩ := hf' ε hε
  obtain ⟨e, he, h1⟩ := h1
  obtain ⟨e', he', h2⟩ := h2
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε (lt_min he he'))
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hδ'
  obtain ⟨h4, h5⟩ := lt_min_iff.1 h4
  obtain ⟨D, hD, h1⟩ := h1 δ hδ h4
  obtain ⟨D', hD', h2⟩ := h2 δ hδ h5
  refine ⟨C + C' + D + D', by positivity, fun X Y hY => ?_⟩
  have hE := exp_pos (ε * |X| + a * Y)
  have q₁ := mul_nonneg hC hE.le
  have q₂ := mul_nonneg hC' hE.le
  have q₃ := mul_nonneg hD hE.le
  have q₄ := mul_nonneg hD' hE.le
  rcases le_total X 0 with hX | hX
  · have := h1 X Y hY
    have e1 : D * exp (1 * δ * X + a * Y) ≤ D * exp (ε * |X| + a * Y) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD
      nlinarith [mul_nonneg hε.le (abs_nonneg X)]
    have := abs_sub_abs_le_abs_sub (g X Y) (f X Y)
    linarith [h X Y hY]
  · have := h2 X Y hY
    have e1 : D' * exp (-1 * δ * X + a * Y) ≤ D' * exp (ε * |X| + a * Y) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD'
      rw [abs_of_nonneg hX]
      nlinarith
    have := abs_sub_abs_le_abs_sub (g X Y) (f' X Y)
    linarith [h' X Y hY]

end WexpGrow

namespace WexpPoly

theorem grow (h : WexpPoly a f) : WexpGrow a f := by
  induction h with
  | mono k c _ C h =>
    intro ε hε
    obtain ⟨D, hD, h'⟩ := wexp_pow_le k hε
    refine ⟨|C| * D, by positivity, fun X Y hY => ?_⟩
    rw [abs_mul, abs_pow, exp_add]
    calc
      _ ≤ (|C| * exp (a * Y)) * (D * exp (ε * |X|)) :=
        mul_le_mul ((h Y hY).trans (by gcongr; exact le_abs_self C)) (h' X) (by positivity)
          (by positivity)
      _ = _ := by ring
  | add _ _ hf hg => exact hf.add hg

theorem measurable (h : WexpPoly a f) : Measurable (Function.uncurry f) := by
  induction h with
  | mono k c hc C h => exact (hc.comp measurable_snd).mul (measurable_fst.pow_const k)
  | add _ _ hf hg => exact hf.add hg

theorem continuous (h : WexpPoly a f) (Y : ℝ) : Continuous fun X => f X Y := by
  induction h with
  | mono k c hc C h => fun_prop
  | add _ _ hf hg => exact hf.add hg

theorem mono_right (h : WexpPoly a f) (hab : a ≤ b) : WexpPoly b f := by
  induction h with
  | mono k c hc C h =>
    refine .mono k c hc |C| fun Y hY => (h Y hY).trans ?_
    gcongr
    exact le_abs_self C
  | add _ _ hf hg => exact hf.add hg

theorem mul (hf : WexpPoly a f) (hg : WexpPoly b g) :
    WexpPoly (a + b) fun X Y => f X Y * g X Y := by
  induction hf with
  | mono k c hc C h =>
    induction hg with
    | mono k' c' hc' C' h' =>
      convert WexpPoly.mono (a := a + b) (k + k') (fun Y => c Y * c' Y) (hc.mul hc') (C * C')
        (fun Y hY => ?_) using 3
      · ring
      · rw [abs_mul, show C * C' * exp ((a + b) * Y) = C * exp (a * Y) * (C' * exp (b * Y)) by
          rw [add_mul, exp_add]; ring]
        exact mul_le_mul (h Y hY) (h' Y hY) (abs_nonneg _) ((abs_nonneg _).trans (h Y hY))
    | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2
  | add _ _ h1 h2 => simpa only [add_mul] using h1.add h2

theorem const_mul (hf : WexpPoly a f) (q : ℝ) : WexpPoly a fun X Y => q * f X Y := by
  have h : WexpPoly 0 fun _ _ => q := by
    simpa using WexpPoly.mono (a := 0) 0 (fun _ => q) measurable_const |q| fun Y _ => by simp
  simpa using h.mul hf

theorem zero : WexpPoly a fun _ _ => 0 := by
  simpa using WexpPoly.mono (a := a) 0 (fun _ => 0) measurable_const 0 fun Y _ => by simp

/-- Primitive of a polynomial, without constant term; the last clause is its size at `X = 0`. -/
theorem prim (hf : WexpPoly a f) : ∃ F, WexpPoly a F ∧
    (∀ X Y, HasDerivAt (fun X => F X Y) (f X Y) X) ∧
    (∀ Y, MwordReg (𝓝[>] 0) (fun x => F (log x) Y) 0) ∧ ∀ Y, F 0 Y = 0 := by
  induction hf with
  | mono k c hc C h =>
    refine ⟨fun X Y => (k + 1 : ℝ)⁻¹ * (c Y * X ^ (k + 1)),
      (WexpPoly.mono (k + 1) c hc C h).const_mul _, fun X Y => ?_, fun Y => ?_, fun Y => by simp⟩
    · refine (((hasDerivAt_pow (k + 1) X).const_mul (c Y)).const_mul _).congr_deriv ?_
      push_cast
      field_simp
    · simpa using (((mwordReg_log (𝓝[>] (0 : ℝ))).pow (k + 1)).const_mul (c Y)).const_mul
        (k + 1 : ℝ)⁻¹
  | add _ _ hf hg =>
    obtain ⟨F, h1, h2, h3, h4⟩ := hf
    obtain ⟨G, k1, k2, k3, k4⟩ := hg
    exact ⟨_, h1.add k1, fun X Y => (h2 X Y).add (k2 X Y),
      fun Y => by simpa using (h3 Y).add (k3 Y), fun Y => by simp [h4, k4]⟩

/-- On a line `Y = const` the function is a polynomial. -/
theorem restrict (hf : WexpPoly a f) (Y : ℝ) : ∃ P : Polynomial ℝ, ∀ X, f X Y = P.eval X := by
  induction hf with
  | mono k c hc C h => exact ⟨.C (c Y) * .X ^ k, fun X => by simp⟩
  | add _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, fun X => by simp [hP, hQ]⟩

end WexpPoly

/-! ### Integration of rates -/

/-- A function with an exponentially decaying derivative on the left, and limit `0` there. -/
theorem wexp_left_bound {G G' : ℝ → ℝ} {A ε : ℝ} (hε : 0 < ε)
    (hG : ∀ X, HasDerivAt G (G' X) X) (hb : ∀ X, |G' X| ≤ A * exp (ε * X))
    (h0 : Tendsto G atBot (𝓝 0)) (X : ℝ) : |G X| ≤ A / ε * exp (ε * X) := by
  have hB (X : ℝ) : HasDerivAt (fun X => A / ε * exp (ε * X)) (A * exp (ε * X)) X := by
    refine ((((hasDerivAt_id' X).const_mul ε).exp).const_mul (A / ε)).congr_deriv ?_
    field_simp
  have hB0 : Tendsto (fun X => A / ε * exp (ε * X)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).const_mul (A / ε)
  have m1 : Monotone fun X => A / ε * exp (ε * X) - G X :=
    monotone_of_deriv_nonneg (fun X => ((hB X).fun_sub (hG X)).differentiableAt) fun X => by
      rw [((hB X).fun_sub (hG X)).deriv]; linarith [(abs_le.1 (hb X)).2]
  have m2 : Monotone fun X => A / ε * exp (ε * X) + G X :=
    monotone_of_deriv_nonneg (fun X => ((hB X).fun_add (hG X)).differentiableAt) fun X => by
      rw [((hB X).fun_add (hG X)).deriv]; linarith [(abs_le.1 (hb X)).1]
  have l1 := m1.le_of_tendsto (by simpa using hB0.sub h0) X
  have l2 := m2.le_of_tendsto (by simpa using hB0.add h0) X
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A function with an exponentially decaying derivative on the right has a limit there. -/
theorem wexp_right_limit {G G' : ℝ → ℝ} {A ε : ℝ} (hε : 0 < ε)
    (hG : ∀ X, HasDerivAt G (G' X) X) (hb : ∀ X, |G' X| ≤ A * exp (-1 * ε * X)) :
    ∃ c, Tendsto G atTop (𝓝 c) := by
  have hB (X : ℝ) : HasDerivAt (fun X => A / ε * exp (-1 * ε * X)) (-(A * exp (-1 * ε * X))) X := by
    refine ((((hasDerivAt_id' X).const_mul (-1 * ε)).exp).const_mul (A / ε)).congr_deriv ?_
    field_simp
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hb 0)
  have hB0 : Tendsto (fun X => A / ε * exp (-1 * ε * X)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (r := -1 * ε) (by linarith))).const_mul (A / ε)
  have m1 : Monotone fun X => G X - A / ε * exp (-1 * ε * X) :=
    monotone_of_deriv_nonneg (fun X => ((hG X).fun_sub (hB X)).differentiableAt) fun X => by
      rw [((hG X).fun_sub (hB X)).deriv]; linarith [(abs_le.1 (hb X)).1]
  have m2 : Antitone fun X => G X + A / ε * exp (-1 * ε * X) :=
    antitone_of_deriv_nonpos (fun X => ((hG X).fun_add (hB X)).differentiableAt) fun X => by
      rw [((hG X).fun_add (hB X)).deriv]; linarith [(abs_le.1 (hb X)).2]
  have hbd : BddAbove (range fun X => G X - A / ε * exp (-1 * ε * X)) := by
    refine ⟨G 0 + A / ε * exp (-1 * ε * 0), ?_⟩
    rintro _ ⟨X, rfl⟩
    have p (X : ℝ) : 0 ≤ A / ε * exp (-1 * ε * X) := by positivity
    rcases le_total X 0 with h | h
    · have := m1 h
      dsimp only at this ⊢
      linarith [p 0]
    · have := m2 h
      dsimp only at this ⊢
      linarith [p X]
  have := (tendsto_atTop_ciSup m1 hbd).add hB0
  exact ⟨_, by simpa using this⟩

end QED.Polylog

end
