/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Error calculus for the limit of moving words

For a parameter `y → 0⁺` and an endpoint `x` in the window `[√y, 1 / y]`, a function is *small*
if it is `O(y ^ δ)` for some `δ > 0` and *slow* if it is `O(y ^ (-κ))` for every `κ > 0`, both
uniformly in `x`. The file also defines the deconcatenation product of word functionals and
bounds words that contain a letter of order one near the base point.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog

/-- `O(y ^ δ)` for some `δ > 0`, uniformly for `x ∈ [√y, 1 / y]`. -/
def MwordSmall (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, ∀ x ∈ Icc √y y⁻¹, |F y x| ≤ C * y ^ δ

/-- `O(y ^ (-κ))` for every `κ > 0`, uniformly for `x ∈ [√y, 1 / y]`. -/
def MwordSlow (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, ∀ x ∈ Icc √y y⁻¹, |F y x| ≤ C * y ^ (-κ)

theorem mword_eventually_unit : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT one_pos

theorem mword_window {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : √y ∈ Icc √y y⁻¹ ∧ y⁻¹ ∈ Icc √y y⁻¹ := by
  have h1 : √y ≤ 1 := sqrt_le_one.2 hy.2.le
  have h2 : 1 ≤ y⁻¹ := (one_le_inv₀ hy.1).2 hy.2.le
  exact ⟨⟨le_rfl, h1.trans h2⟩, ⟨h1.trans h2, le_rfl⟩⟩

section Calculus

variable {F G : ℝ → ℝ → ℝ}

theorem MwordSmall.of_le (hF : MwordSmall F)
    (h : ∀ᶠ y in 𝓝[>] 0, ∀ x ∈ Icc √y y⁻¹, |G y x| ≤ |F y x|) : MwordSmall G := by
  obtain ⟨δ, hδ, C, hC⟩ := hF
  refine ⟨δ, hδ, C, ?_⟩
  filter_upwards [h, hC] with y h1 h2 x hx
  exact (h1 x hx).trans (h2 x hx)

theorem MwordSmall.congr (hF : MwordSmall F)
    (h : ∀ᶠ y in 𝓝[>] 0, ∀ x ∈ Icc √y y⁻¹, F y x = G y x) : MwordSmall G :=
  hF.of_le (h.mono fun _ hy x hx => (congrArg _ (hy x hx).symm).le)

theorem mwordSmall_zero : MwordSmall fun _ _ => 0 :=
  ⟨1, one_pos, 0, Eventually.of_forall fun y x _ => by simp⟩

theorem MwordSmall.add (hF : MwordSmall F) (hG : MwordSmall G) :
    MwordSmall fun y x => F y x + G y x := by
  obtain ⟨δ, hδ, C, hC⟩ := hF
  obtain ⟨η, hη, D, hD⟩ := hG
  refine ⟨min δ η, lt_min hδ hη, |C| + |D|, ?_⟩
  filter_upwards [hC, hD, mword_eventually_unit] with y h1 h2 hy x hx
  have e1 : y ^ δ ≤ y ^ min δ η := rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (min_le_left _ _)
  have e2 : y ^ η ≤ y ^ min δ η := rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (min_le_right _ _)
  have p1 := rpow_pos_of_pos hy.1 δ
  have p2 := rpow_pos_of_pos hy.1 η
  calc
    _ ≤ |F y x| + |G y x| := abs_add_le _ _
    _ ≤ |C| * y ^ δ + |D| * y ^ η := add_le_add
      ((h1 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) p1.le))
      ((h2 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self D) p2.le))
    _ ≤ |C| * y ^ min δ η + |D| * y ^ min δ η := by gcongr
    _ = _ := by ring

theorem MwordSmall.mul_slow (hF : MwordSmall F) (hG : MwordSlow G) :
    MwordSmall fun y x => F y x * G y x := by
  obtain ⟨δ, hδ, C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG (δ / 2) (half_pos hδ)
  refine ⟨δ / 2, half_pos hδ, |C| * |D|, ?_⟩
  filter_upwards [hC, hD, mword_eventually_unit] with y h1 h2 hy x hx
  have p1 := rpow_pos_of_pos hy.1 δ
  have p2 := rpow_pos_of_pos hy.1 (-(δ / 2))
  rw [abs_mul]
  calc
    _ ≤ (|C| * y ^ δ) * (|D| * y ^ (-(δ / 2))) := mul_le_mul
      ((h1 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) p1.le))
      ((h2 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self D) p2.le)) (abs_nonneg _)
      (by positivity)
    _ = |C| * |D| * (y ^ δ * y ^ (-(δ / 2))) := by ring
    _ = _ := by rw [← rpow_add hy.1]; ring_nf

theorem mwordSlow_const (a : ℝ) : MwordSlow fun _ _ => a := by
  refine fun κ hκ => ⟨|a|, ?_⟩
  filter_upwards [mword_eventually_unit] with y hy x _
  exact le_mul_of_one_le_right (abs_nonneg a)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2.le (by linarith))

theorem MwordSmall.const_mul (hF : MwordSmall F) (a : ℝ) : MwordSmall fun y x => a * F y x :=
  (hF.mul_slow (mwordSlow_const a)).congr (Eventually.of_forall fun _ _ _ => mul_comm _ _)

theorem MwordSmall.sub (hF : MwordSmall F) (hG : MwordSmall G) :
    MwordSmall fun y x => F y x - G y x :=
  (hF.add (hG.const_mul (-1))).congr (Eventually.of_forall fun _ _ _ => by ring)

theorem MwordSmall.at_left (hF : MwordSmall F) : MwordSmall fun y _ => F y √y := by
  obtain ⟨δ, hδ, C, hC⟩ := hF
  refine ⟨δ, hδ, C, ?_⟩
  filter_upwards [hC, mword_eventually_unit] with y h1 hy x _
  exact h1 _ (mword_window hy).1

theorem MwordSmall.at_right (hF : MwordSmall F) : MwordSmall fun y _ => F y y⁻¹ := by
  obtain ⟨δ, hδ, C, hC⟩ := hF
  refine ⟨δ, hδ, C, ?_⟩
  filter_upwards [hC, mword_eventually_unit] with y h1 hy x _
  exact h1 _ (mword_window hy).2

theorem mwordSlow_log : MwordSlow fun y _ => log y := by
  intro κ hκ
  obtain ⟨C, hC, h⟩ := mword_log_pow_le 1 hκ
  refine ⟨C * 2, ?_⟩
  filter_upwards [mword_eventually_unit] with y hy x _
  have e : y ^ κ ≤ y ^ (-κ) := rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith)
  have := h y hy.1
  rw [pow_one] at this
  exact this.trans (by rw [mul_assoc]; gcongr; linarith)

/-- A function with a logarithmic expansion is slow. -/
theorem MwordReg.slow {f : ℝ → ℝ} {a : ℝ} (hf : MwordReg (𝓝[>] 0) f a) :
    MwordSlow fun y _ => f y := by
  obtain ⟨P, -, h⟩ := hf
  intro κ hκ
  have hP (P : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (0 : ℝ) 1,
      |P.eval (log y)| ≤ C * y ^ (-κ) := by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      obtain ⟨C, hC, h1⟩ := hp
      obtain ⟨D, hD, h2⟩ := hq
      refine ⟨C + D, by positivity, fun y hy => ?_⟩
      rw [eval_add]
      exact (abs_add_le _ _).trans (by linarith [h1 y hy, h2 y hy])
    | monomial n a =>
      obtain ⟨C, hC, h1⟩ := mword_log_pow_le n hκ
      refine ⟨|a| * (C * 2), by positivity, fun y hy => ?_⟩
      have e : y ^ κ ≤ y ^ (-κ) := rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith)
      rw [eval_monomial, abs_mul, abs_pow, mul_assoc |a|]
      refine mul_le_mul_of_nonneg_left ((h1 y hy.1).trans ?_) (abs_nonneg a)
      rw [mul_assoc]; gcongr; linarith
  obtain ⟨C, hC, hP⟩ := hP P
  have h0 := h 0
  simp only [pow_zero, mul_one] at h0
  refine ⟨C + 1, ?_⟩
  filter_upwards [mword_eventually_unit, h0.abs.eventually_lt_const (u := 1) (by simp)]
    with y hy h1 x _
  have h2 : 1 ≤ y ^ (-κ) := one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2.le (by linarith)
  calc
    |f y| = |(f y - P.eval (log y)) + P.eval (log y)| := by rw [sub_add_cancel]
    _ ≤ 1 + C * y ^ (-κ) := (abs_add_le _ _).trans (add_le_add h1.le (hP y hy))
    _ ≤ _ := by linarith

/-- A small remainder does not change the regularized limit. -/
theorem MwordReg.of_small {f g : ℝ → ℝ} {a : ℝ} (hg : MwordReg (𝓝[>] 0) g a)
    (h : MwordSmall fun y _ => f y - g y) : MwordReg (𝓝[>] 0) f a := by
  obtain ⟨δ, hδ, C, hC⟩ := h
  refine mwordReg_of_le_zero hδ (A := C) ?_ hg
  filter_upwards [hC, mword_eventually_unit] with y h1 hy
  exact h1 _ (mword_window hy).1

/-- A derivative bounded by `R / t` gives a logarithmic increment. -/
theorem mword_increment {f f' : ℝ → ℝ} {p q R : ℝ} (hp : 0 < p)
    (hf : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc p q, |f' t| ≤ R * t⁻¹) :
    ∀ x ∈ Icc p q, |f x - f p| ≤ R * (log x - log p) := by
  intro x hx
  have hpq : p ≤ q := hx.1.trans hx.2
  have mono (s : ℝ) (hs : |s| = 1) :
      MonotoneOn (fun t => R * log t + s * f t) (Icc p q) := by
    have hd (t : ℝ) (ht : t ∈ Icc p q) :
        HasDerivAt (fun t => R * log t + s * f t) (R * t⁻¹ + s * f' t) t :=
      ((hasDerivAt_log (hp.trans_le ht.1).ne').const_mul R).add ((hf t ht).const_mul s)
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    have h1 := hb t (interior_subset ht)
    have h2 : |s * f' t| = |f' t| := by rw [abs_mul, hs, one_mul]
    linarith [neg_abs_le (s * f' t)]
  have hpm : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have h1 := mono 1 (by simp) hpm hx hx.1
  have h2 := mono (-1) (by simp) hpm hx hx.1
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Propagation of smallness from the left end of the window. -/
theorem MwordSmall.of_deriv {F F' : ℝ → ℝ → ℝ} (h0 : MwordSmall fun y _ => F y √y)
    (hd : ∀ᶠ y in 𝓝[>] 0, ∀ x ∈ Icc √y y⁻¹, HasDerivAt (F y) (F' y x) x)
    (hF' : MwordSmall fun y x => x * F' y x) : MwordSmall F := by
  obtain ⟨δ, hδ, C, hC⟩ := hF'
  have h1 : MwordSmall fun y _ => C * y ^ δ * (2 * log y) := by
    refine MwordSmall.mul_slow ⟨δ, hδ, |C|, ?_⟩ ?_
    · filter_upwards [mword_eventually_unit] with y hy x _
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hy.1 δ)]
    · intro κ hκ
      obtain ⟨D, hD⟩ := mwordSlow_log κ hκ
      refine ⟨2 * D, hD.mono fun y hy x hx => ?_⟩
      rw [abs_mul, abs_of_pos two_pos]
      linarith [hy x hx]
  have h2 : MwordSmall fun y x => F y x - F y √y := by
    refine h1.of_le ?_
    filter_upwards [hC, hd, mword_eventually_unit] with y h1 h2 hy x hx
    have hs : 0 < √y := sqrt_pos.2 hy.1
    have hR : 0 ≤ C * y ^ δ := (abs_nonneg _).trans (h1 _ (mword_window hy).1)
    have hl : log y < 0 := log_neg hy.1 hy.2
    refine (mword_increment hs h2 (R := C * y ^ δ) (fun t ht => ?_) x hx).trans ?_
    · have ht0 := hs.trans_le ht.1
      have := h1 t ht
      rw [abs_mul, abs_of_pos ht0] at this
      rwa [← div_eq_mul_inv, le_div_iff₀ ht0, mul_comm]
    · have e1 : log x ≤ -log y := by
        rw [← log_inv]; exact log_le_log (hs.trans_le hx.1) hx.2
      rw [abs_mul, abs_of_nonneg hR, abs_mul, abs_of_pos two_pos, abs_of_neg hl,
        log_sqrt hy.1.le]
      exact mul_le_mul_of_nonneg_left (by linarith) hR
  exact (h2.add h0).congr (Eventually.of_forall fun _ _ _ => by ring)

end Calculus

section Conv

variable {ι : Type*}

/-- Deconcatenation product: sum over the cuts `w = u ++ v` of `f u * g v`. -/
noncomputable def mwordConv (f g : List ι → ℝ) : List ι → ℝ
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + mwordConv (fun u => f (a :: u)) g w

theorem mwordConv_congr {f f' g g' : List ι → ℝ} {w : List ι}
    (h : ∀ u v, u ++ v = w → f u * g v = f' u * g' v) : mwordConv f g w = mwordConv f' g' w := by
  induction w generalizing f f' with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    rw [mwordConv, mwordConv, h [] (a :: w) rfl,
      ih fun u v huv => h (a :: u) v (by rw [List.cons_append, huv])]

/-- A property of functions that is stable under sums passes to the deconcatenation product. -/
theorem mwordConv_rec {β : Type*} {P : (β → ℝ) → Prop}
    (hadd : ∀ F G, P F → P G → P fun b => F b + G b) {F G : β → List ι → ℝ} {w : List ι}
    (h : ∀ u v, u ++ v = w → P fun b => F b u * G b v) :
    P fun b => mwordConv (F b) (G b) w := by
  induction w generalizing F with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    exact hadd _ _ (h [] (a :: w) rfl)
      (ih (F := fun b u => F b (a :: u)) fun u v huv => h (a :: u) v
        (by rw [List.cons_append, huv]))

theorem mwordConv_mul (k : ℝ) (f g : List ι → ℝ) (w : List ι) :
    mwordConv (fun u => k * f u) g w = k * mwordConv f g w := by
  induction w generalizing f with
  | nil => simp only [mwordConv]; ring
  | cons a w ih => simp only [mwordConv, ih]; ring

theorem mwordConv_hasDerivAt {F : ℝ → List ι → ℝ} {F' g : List ι → ℝ} {x : ℝ} {w : List ι}
    (h : ∀ u v, u ++ v = w → HasDerivAt (fun x => F x u) (F' u) x) :
    HasDerivAt (fun x => mwordConv (F x) g w) (mwordConv F' g w) x := by
  induction w generalizing F F' with
  | nil => exact (h [] [] rfl).mul_const _
  | cons a w ih =>
    exact ((h [] (a :: w) rfl).mul_const _).add
      (ih (F := fun x u => F x (a :: u)) fun u v huv => h (a :: u) v
        (by rw [List.cons_append, huv]))

theorem mwordConv_reg {F G : ℝ → List ι → ℝ} {A B : List ι → ℝ} {l : Filter ℝ} {w : List ι}
    (h : ∀ u v, u ++ v = w → MwordReg l (fun y => F y u * G y v) (A u * B v)) :
    MwordReg l (fun y => mwordConv (F y) (G y) w) (mwordConv A B w) := by
  induction w generalizing F A with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    exact (h [] (a :: w) rfl).add (ih (F := fun y u => F y (a :: u)) (A := fun u => A (a :: u))
      fun u v huv => h (a :: u) v (by rw [List.cons_append, huv]))

/-- The expansion at infinity is a deconcatenation product with powers of the logarithm. -/
theorem mwordAsym_eval_conv (w : List ℝ) (x : ℝ) : (mwordAsym w).eval x =
    mwordConv (fun u => x ^ u.length / (u.length.factorial : ℝ)) mwordInf w := by
  induction w generalizing x with
  | nil => simp [mwordAsym, mwordConv]
  | cons a w ih =>
    let f : ℝ → ℝ := fun x => (mwordAsym (a :: w)).eval x
    let g : ℝ → ℝ := fun x => mwordConv (fun u => x ^ u.length / (u.length.factorial : ℝ))
      mwordInf (a :: w)
    have hf (x : ℝ) : HasDerivAt f ((mwordAsym w).eval x) x := by
      have := (mwordAsym (a :: w)).hasDerivAt x
      rwa [mwordAsym, derivative_add, derivative_C, zero_add, mwordPrim_derivative] at this
    have hg (x : ℝ) : HasDerivAt g ((mwordAsym w).eval x) x := by
      rw [ih]
      have h1 := mwordConv_hasDerivAt (g := mwordInf) (w := w) (x := x)
        (F := fun x (u : List ℝ) => x ^ (u.length + 1) / ((u.length + 1).factorial : ℝ))
        (F' := fun u => x ^ u.length / (u.length.factorial : ℝ)) fun u v _ => by
          refine ((hasDerivAt_pow (u.length + 1) x).div_const _).congr_deriv ?_
          rw [Nat.factorial_succ]
          have : ((u.length.factorial : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
      refine (h1.const_add (mwordInf (a :: w))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)
      simp [g, mwordConv]
    have h0 : f 0 = g 0 := by
      have e (w : List ℝ) : mwordConv (fun u => (0 : ℝ) ^ (u.length + 1) /
          ((u.length + 1).factorial : ℝ)) mwordInf w = 0 := by
        have := mwordConv_congr (w := w) (g := mwordInf) (g' := mwordInf)
          (f := fun u => (0 : ℝ) ^ (u.length + 1) / ((u.length + 1).factorial : ℝ))
          (f' := fun u => 0 * 1) (fun u v _ => by simp)
        rw [this, mwordConv_mul, zero_mul]
      simp only [f, g, mwordConv, List.length_cons, e, ← coeff_zero_eq_eval_zero, mwordInf]
      simp
    have h1 := is_const_of_deriv_eq_zero (f := fun x => f x - g x)
      (fun x => ((hf x).sub (hg x)).differentiableAt)
      (fun x => ((hf x).sub (hg x)).deriv.trans (sub_self _)) x 0
    simp only [h0, sub_self] at h1
    exact sub_eq_zero.1 h1

end Conv

/-- A word containing a letter of order one is small near the base point. -/
theorem mword_big_bound (n : ℕ) {ε m : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ℝ, w.length = n → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      (∀ r ∈ w, r = 0 ∨ μ ≤ r) → (∃ r ∈ w, m ≤ r) → ∀ x ∈ Ioc (0 : ℝ) 1,
        |mword w x| ≤ C * μ ^ (-(2 * ε)) * x ^ (1 / 4 : ℝ) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun w hw μ _ _ _ hr => ?_⟩
    obtain ⟨r, hr, _⟩ := hr
    simp [List.length_eq_zero_iff.1 hw] at hr
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, h'⟩ := mwordK_bound (α := ℝ) n hε hε' le_rfl
    refine ⟨4 * (C + m⁻¹ * (D * 2)), by positivity, fun w hw μ hμ hμ' hin hr x hx => ?_⟩
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    have hw' : w.length = n := by simpa using hw
    have hz : ¬MwordZeros 0 (a :: w) := fun hz => by
      obtain ⟨r, hr, hm'⟩ := hr
      linarith [hz r hr]
    have ha : 0 ≤ a := (hin a List.mem_cons_self).elim (fun e => e.ge) hμ.le.trans
    have hin' : ∀ r ∈ w, r = 0 ∨ μ ≤ r := fun r hr => hin r (List.mem_cons_of_mem _ hr)
    have hA := rpow_pos_of_pos hμ (-(2 * ε))
    have hb (t : ℝ) (ht : t ∈ Ioc 0 x) : |mwordKernel a t * mwordK mwordKernel 0 w t| ≤
        ((C + m⁻¹ * (D * 2)) * μ ^ (-(2 * ε))) * t ^ (1 / 4 - 1 : ℝ) := by
      have ht0 := ht.1
      have ht1 : t ≤ 1 := ht.2.trans hx.2
      have hp := rpow_pos_of_pos ht0 (1 / 4 - 1 : ℝ)
      rw [abs_mul, mwordKernel, abs_of_nonneg (by positivity : 0 ≤ (t + a)⁻¹)]
      by_cases hr' : ∃ r ∈ w, m ≤ r
      · calc
          _ ≤ t⁻¹ * (C * μ ^ (-(2 * ε)) * t ^ (1 / 4 : ℝ)) :=
            mul_le_mul (inv_anti₀ ht0 (by linarith)) (h w hw' μ hμ hμ' hin' hr' t ⟨ht0, ht1⟩)
              (abs_nonneg _) (by positivity)
          _ = C * μ ^ (-(2 * ε)) * t ^ (1 / 4 - 1 : ℝ) := by rw [rpow_sub_one ht0.ne']; ring
          _ ≤ _ := by gcongr; linarith [show 0 ≤ m⁻¹ * (D * 2) by positivity]
      · have hma : m ≤ a := by
          obtain ⟨r, hr, hmr⟩ := hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hmr
          · exact (hr' ⟨r, hr, hmr⟩).elim
        have e1 : t ^ ε ≤ t ^ (1 / 4 - 1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
        have e2 : t ^ (-ε) ≤ t ^ (1 / 4 - 1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
        have h2 := (h' mwordKernel 0 w hw' μ t hμ hμ' ht0 (mwordBdd_real hμ hin' t)).1
        calc
          _ ≤ m⁻¹ * (D * μ ^ (-(2 * ε)) * (2 * t ^ (1 / 4 - 1 : ℝ))) :=
            mul_le_mul (inv_anti₀ hm (by linarith)) (h2.trans (by gcongr; linarith))
              (abs_nonneg _) (by positivity)
          _ = m⁻¹ * (D * 2) * μ ^ (-(2 * ε)) * t ^ (1 / 4 - 1 : ℝ) := by ring
          _ ≤ _ := by gcongr; linarith
    rw [mword, mwordK_cons hz]
    refine (abs_integral_le_of_le_rpow hx.1.le (by norm_num) hb).trans (le_of_eq ?_)
    norm_num
    ring

end QED.Polylog

end
