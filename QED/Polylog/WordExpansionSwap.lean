/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartSwap
public import QED.Polylog.WordExpansion
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From expansions along rays to the swap rule

A function on `(0, ∞)²` that is of class `WexpMem {0, 1}` for `y < 1` and of class `WexpMem {0}` for
`y ≥ 1` (in the coordinates `log x`, `|log y|`) satisfies the hypothesis of the swap rule. Its
corner profiles are read off from its behaviour on the ray `x = v y`, `y → 0`, at each fixed `v`
(`wexp_swapDecomp`); no decomposition has to be exhibited.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-- The function `f` in logarithmic coordinates on one side of `y = 1`: `y < 1` for `σ = true`. -/
noncomputable def wexpSide (σ : Bool) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if decide (y < 1) = σ then f (log x) |log y| else 0

/-- No corner term. -/
def WexpFlat (F : ℝ → ℝ → ℝ) : Prop := ∀ m, SwapDecomp m F 0

variable {F F' : ℝ → ℝ → ℝ} {σ : Bool} {f g : ℝ → ℝ → ℝ}

theorem WexpFlat.add (h : WexpFlat F) (h' : WexpFlat F') : WexpFlat fun x y => F x y + F' x y :=
  fun m => by
    have := (h m).add (h' m)
    simp only [Pi.zero_apply, add_zero] at this
    exact this

theorem WexpFlat.congr (h : WexpFlat F) (e : ∀ x, 0 < x → ∀ y, 0 < y → F x y = F' x y) :
    WexpFlat F' := fun m => (h m).congr e

theorem wexpFlat_tensor {a b : ℝ → ℝ} (ha : ClassE a) (hb : ClassE b) :
    WexpFlat fun x y => a x * b y := fun _ => .tensor ha.fpable hb.fpable

theorem wexp_measurableSet_side (σ : Bool) : MeasurableSet {y : ℝ | decide (y < 1) = σ} := by
  cases σ
  · simp only [decide_eq_false_iff_not, not_lt]
    exact measurableSet_Ici
  · simp only [decide_eq_true_eq]
    exact measurableSet_Iio

theorem wexp_min_eq {x : ℝ} (hx : 0 < x) : min x x⁻¹ = exp (-|log x|) := by
  rcases le_total 0 (log x) with h | h
  · rw [abs_of_nonneg h, exp_neg, exp_log hx, min_eq_right]
    have := (log_nonneg_iff hx).1 h
    exact (inv_le_one_of_one_le₀ this).trans this
  · rw [abs_of_nonpos h, neg_neg, exp_log hx, min_eq_left]
    have := (log_nonpos_iff hx.le).1 h
    exact this.trans ((one_le_inv₀ hx).2 this)

/-- One-variable functions of the class are of class E. -/
theorem WexpE.classE {h : ℝ → ℝ} (hh : WexpE h) : ClassE fun x => h (log x) := by
  obtain ⟨P, Q, ⟨e, he, h1⟩, e', he', h2⟩ := hh.expansion
  obtain ⟨ε, h0, h3⟩ := exists_between (lt_min he he')
  obtain ⟨C, hC, h1⟩ := h1 ε h0 (h3.trans_le (min_le_left _ _))
  obtain ⟨D, hD, h2⟩ := h2 ε h0 (h3.trans_le (min_le_right _ _))
  have hc : Continuous h := WexpFam.cont hh 0 le_rfl
  refine ⟨(hc.measurable.comp measurable_log).aestronglyMeasurable, ε, h0, max C D, P, Q,
    fun x hx _ => ?_, fun x hx => ?_⟩
  · refine (h1 (log x) 0 le_rfl).trans ?_
    rw [rpow_def_of_pos hx, mul_zero, add_zero, one_mul, mul_comm ε]
    gcongr
    exact le_max_left _ _
  · refine (h2 (log x) 0 le_rfl).trans ?_
    rw [rpow_def_of_pos (one_pos.trans_le hx), mul_zero, add_zero,
      show -1 * ε * log x = log x * -ε by ring]
    gcongr
    exact le_max_right _ _

/-- Coefficients that decay in `Y`, on one side of `y = 1`. -/
theorem wexp_side_classE {c : ℝ → ℝ} (hc : Measurable c) {a C : ℝ} (ha : a < 0)
    (h : ∀ Y, 0 ≤ Y → |c Y| ≤ C * exp (a * Y)) (σ : Bool) :
    ClassE fun y => if decide (y < 1) = σ then c |log y| else 0 := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 le_rfl)
  have key (y : ℝ) : |if decide (y < 1) = σ then c |log y| else 0| ≤ C * exp (a * |log y|) := by
    split_ifs
    · exact h _ (abs_nonneg _)
    · simpa using by positivity
  refine ⟨Measurable.aestronglyMeasurable ?_, -a, by linarith, C, 0, 0, fun x hx hx1 => ?_,
    fun x hx => ?_⟩
  · exact Measurable.ite (wexp_measurableSet_side σ)
      (hc.comp (continuous_abs.measurable.comp measurable_log)) measurable_const
  · rw [Polynomial.eval_zero, sub_zero, rpow_def_of_pos hx]
    refine (key x).trans (le_of_eq ?_)
    rw [abs_of_nonpos (log_nonpos hx.le hx1)]
    ring_nf
  · rw [Polynomial.eval_zero, sub_zero, rpow_def_of_pos (one_pos.trans_le hx)]
    refine (key x).trans (le_of_eq ?_)
    rw [abs_of_nonneg (log_nonneg hx)]
    ring_nf

theorem wexp_side_pow (k : ℕ) (σ : Bool) :
    ClassE fun y => if decide (y < 1) = σ then |log y| ^ k else 0 := by
  cases σ
  · refine (classE_logTail 0 (.X ^ k)).congr fun y hy => ?_
    by_cases h : y < 1
    · simp [logTail, h]
    · simp [logTail, h, abs_of_nonneg (log_nonneg (not_lt.1 h))]
  · refine (classE_logTail ((-.X) ^ k) 0).congr fun y hy => ?_
    by_cases h : y < 1
    · simp [logTail, h, abs_of_nonpos (log_nonpos hy.le h.le)]
    · simp [logTail, h]

/-- Uniformly small terms have no corner. -/
theorem wexpFlat_small {a : ℝ} (ha : a < 0) (hf : WexpFam a f) (σ : Bool) :
    WexpFlat (wexpSide σ f) := by
  have poly {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P) {t : ℝ → ℝ} (ht : ClassE t) :
      WexpFlat fun x y => t x * wexpSide σ P x y := by
    induction hP with
    | mono k c hc C h =>
      refine (wexpFlat_tensor (ht.mul (classE_log_pow k)) (wexp_side_classE hc ha h σ)).congr
        fun x _ y _ => ?_
      unfold wexpSide
      split_ifs <;> ring
    | add _ _ h1 h2 =>
      refine (h1.add h2).congr fun x _ y _ => ?_
      unfold wexpSide
      split_ifs <;> ring
  obtain ⟨P, hP, e, he, h1⟩ := hf.left
  obtain ⟨Q, hQ, e', he', h2⟩ := hf.right
  obtain ⟨ε, h0, h3⟩ := exists_between (lt_min he he')
  obtain ⟨C, hC, h1⟩ := h1 ε h0 (h3.trans_le (min_le_left _ _))
  obtain ⟨D, hD, h2⟩ := h2 ε h0 (h3.trans_le (min_le_right _ _))
  set R : ℝ → ℝ → ℝ := fun X Y => f X Y - if X < 0 then P X Y else Q X Y with hR
  have hRm : Measurable (Function.uncurry R) :=
    hf.meas.sub (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      hP.measurable hQ.measurable)
  have hRb (X Y : ℝ) (hY : 0 ≤ Y) : |R X Y| ≤ (C + D) * exp (-(ε * |X|) + a * Y) := by
    have p := exp_pos (-(ε * |X|) + a * Y)
    by_cases hX : X < 0
    · have := h1 X Y hY
      rw [show 1 * ε * X = -(ε * |X|) by rw [abs_of_neg hX]; ring] at this
      simp only [hR, hX, ↓reduceIte]
      linarith [mul_nonneg hD p.le]
    · have := h2 X Y hY
      rw [show -1 * ε * X = -(ε * |X|) by rw [abs_of_nonneg (not_lt.1 hX)]; ring] at this
      simp only [hR, hX, ↓reduceIte]
      linarith [mul_nonneg hC p.le]
  have hrem : WexpFlat (wexpSide σ R) := fun m => by
    refine .remainder_of_le (η := min ε (-a)) (C := C + D) (Measurable.aestronglyMeasurable ?_)
      (lt_min h0 (by linarith)) fun x hx y hy => ?_
    · exact Measurable.ite (measurable_snd (wexp_measurableSet_side σ))
        (hRm.comp ((measurable_log.comp measurable_fst).prodMk
          (continuous_abs.measurable.comp (measurable_log.comp measurable_snd)))) measurable_const
    · rw [wexp_min_eq hx, wexp_min_eq hy, ← exp_mul, ← exp_mul, mul_assoc, ← exp_add]
      have h4 : |wexpSide σ R x y| ≤ (C + D) * exp (-(ε * |log x|) + a * |log y|) := by
        unfold wexpSide
        split_ifs
        · exact hRb _ _ (abs_nonneg _)
        · simpa using by positivity
      refine h4.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
      nlinarith [min_le_left ε (-a), min_le_right ε (-a), abs_nonneg (log x), abs_nonneg (log y)]
  refine (((poly hP (classE_logTail 1 0)).add (poly hQ (classE_logTail 0 1))).add hrem).congr
    fun x hx y _ => ?_
  have hx1 : x < 1 ↔ log x < 0 := (log_neg_iff hx).symm
  unfold wexpSide
  by_cases h : log x < 0 <;> split_ifs <;> simp [logTail, hR, hx1, h]

/-- Without the diagonal ray there is no corner. -/
theorem WexpMem.flat (hf : WexpMem {0} f) (σ : Bool) : WexpFlat (wexpSide σ f) := by
  induction hf with
  | @ray k m hm h hh =>
    obtain rfl : m = 0 := hm
    refine (wexpFlat_tensor hh.classE (wexp_side_pow k σ)).congr fun x _ y _ => ?_
    unfold wexpSide
    split_ifs <;> simp [mul_comm]
  | small ha hs => exact wexpFlat_small ha hs σ
  | add _ _ h1 h2 =>
    refine (h1.add h2).congr fun x _ y _ => ?_
    unfold wexpSide
    split_ifs <;> simp
  | congr _ hfg h1 =>
    refine h1.congr fun x _ y _ => ?_
    unfold wexpSide
    rw [hfg _ _ (abs_nonneg _)]

/-! ### Profiles from the behaviour on the ray -/

/-- `φ T Y` is a polynomial in `Y` of degree at most `m` with polynomial coefficients. -/
def WexpBi (m : ℕ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∃ p : ℕ → Polynomial ℝ, ∀ T Y, φ T Y = ∑ j ∈ Finset.range (m + 1), Y ^ j * (p j).eval T

theorem wexpBi_ray (P : Polynomial ℝ) (k : ℕ) :
    ∃ m₀, ∀ m ≥ m₀, WexpBi m fun T Y => Y ^ k * P.eval (T - Y) := by
  have add {φ ψ : ℝ → ℝ → ℝ} {m : ℕ} (h : WexpBi m φ) (h' : WexpBi m ψ) :
      WexpBi m fun T Y => φ T Y + ψ T Y := by
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := h'
    exact ⟨fun j => p j + q j, fun T Y => by
      simp only [hp, hq, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]⟩
  have smul {φ : ℝ → ℝ → ℝ} {m : ℕ} (h : WexpBi m φ) (r : Polynomial ℝ) :
      WexpBi m fun T Y => r.eval T * φ T Y := by
    obtain ⟨p, hp⟩ := h
    exact ⟨fun j => r * p j, fun T Y => by
      simp only [hp, Polynomial.eval_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring⟩
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m₁, h1⟩ := hp
    obtain ⟨m₂, h2⟩ := hq
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    simpa only [Polynomial.eval_add, mul_add] using
      add (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm))
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    induction n generalizing k with
    | zero =>
      refine ⟨k, fun m hm => ⟨Pi.single k (.C c), fun T Y => ?_⟩⟩
      rw [Finset.sum_eq_single_of_mem k (by simp; omega) fun j _ hj => by simp [hj]]
      simp
    | succ n ih =>
      obtain ⟨m₁, h1⟩ := ih k
      obtain ⟨m₂, h2⟩ := ih (k + 1)
      refine ⟨max m₁ m₂, fun m hm => ?_⟩
      obtain ⟨p, hp⟩ := add (smul (h1 m (le_of_max_le_left hm)) .X)
        (smul (h2 m (le_of_max_le_right hm)) (.C (-1)))
      refine ⟨p, fun T Y => ?_⟩
      rw [← hp]
      simp only [Polynomial.eval_X, Polynomial.eval_C]
      ring

/-- Decomposition near the corner, with profiles known up to polynomials in `log v`. -/
theorem WexpMem.corner (hf : WexpMem {0, 1} f) : ∃ m₀, ∀ m ≥ m₀, ∃ (h : ℕ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ), WexpBi m φ ∧ SwapDecomp m (wexpSide true f) h ∧
      ∀ T, Tendsto (fun Y => f (T - Y) Y - ∑ j ∈ Finset.range (m + 1),
        Y ^ j * ((-1) ^ j * h j (exp T)) - φ T Y) atTop (𝓝 0) := by
  have zero (m : ℕ) : WexpBi m fun _ _ => 0 := ⟨0, by simp⟩
  induction hf with
  | @ray k m hm h hh =>
    rcases hm with rfl | rfl
    · obtain ⟨P, _, h1, _⟩ := hh.expansion
      obtain ⟨m₀, h2⟩ := wexpBi_ray P k
      refine ⟨m₀, fun m hm => ⟨0, _, h2 m hm,
        WexpMem.flat (.ray k (mem_singleton 0) hh) true m, fun T => ?_⟩⟩
      obtain ⟨e, he, h1⟩ := h1
      obtain ⟨C, hC, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
      have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ (half_pos he)).const_mul
        (C * exp (e / 2 * T))
      simp only [mul_zero, rpow_natCast] at h3
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop 0] with Y hY
      have h4 := h1 (T - Y) 0 le_rfl
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_mul, add_zero]
      rw [← mul_sub, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      rw [mul_zero, add_zero, show 1 * (e / 2) * (T - Y) = e / 2 * T + -(e / 2) * Y by ring,
        exp_add]
      ring
    · set g : ℝ → ℝ := fun v => (-1) ^ k * h (log v) with hg
      refine ⟨k, fun m hm => ⟨Pi.single k g, _, zero m,
        (SwapDecomp.corner hm (hh.classE.const_mul _)).congr fun x hx y hy => ?_, fun T => ?_⟩⟩
      · unfold wexpSide cornerTerm
        by_cases h1 : y < 1
        · have h2 : |log y| = -log y := abs_of_nonpos (log_nonpos hy.le h1.le)
          simp only [h1, ↓reduceIte, decide_true, h2, log_div hx.ne' hy.ne']
          rw [neg_pow (log y), one_mul, ← sub_eq_add_neg]
          ring
        · simp [h1]
      · refine tendsto_const_nhds.congr fun Y => ?_
        rw [Finset.sum_eq_single_of_mem k (by simp; omega) fun j _ hj => by simp [hj]]
        simp [hg, ← mul_assoc, ← mul_pow]
  | @small a ha s hs =>
    refine ⟨0, fun m _ => ⟨0, _, zero m, wexpFlat_small ha hs true m, fun T => ?_⟩⟩
    obtain ⟨C, hC, h1⟩ := hs.grow (-a / 2) (by linarith)
    have h3 : Tendsto (fun Y => C * exp (-a / 2 * |T|) * exp (a / 2 * Y)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (r := a / 2) (by linarith))).const_mul _
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop 0] with Y hY
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Real.norm_eq_abs]
    refine (h1 _ Y hY).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
    have := abs_sub T Y
    rw [abs_of_nonneg hY] at this
    nlinarith
  | add _ _ h1 h2 =>
    obtain ⟨m₁, h1⟩ := h1
    obtain ⟨m₂, h2⟩ := h2
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    obtain ⟨h, φ, ⟨p, hp⟩, h3, h4⟩ := h1 m (le_of_max_le_left hm)
    obtain ⟨h', φ', ⟨p', hp'⟩, h3', h4'⟩ := h2 m (le_of_max_le_right hm)
    refine ⟨_, fun T Y => φ T Y + φ' T Y, ⟨fun j => p j + p' j, fun T Y => ?_⟩,
      (h3.add h3').congr fun x _ y _ => ?_, fun T => ?_⟩
    · simp only [hp, hp', Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
    · unfold wexpSide
      split_ifs <;> simp
    · have := (h4 T).add (h4' T)
      rw [add_zero] at this
      refine this.congr fun Y => ?_
      simp only [mul_add, Finset.sum_add_distrib]
      ring
  | congr _ hfg h1 =>
    obtain ⟨m₀, h1⟩ := h1
    refine ⟨m₀, fun m hm => ?_⟩
    obtain ⟨h, φ, h2, h3, h4⟩ := h1 m hm
    refine ⟨h, φ, h2, h3.congr fun x _ y _ => ?_, fun T => (h4 T).congr' ?_⟩
    · unfold wexpSide
      rw [hfg _ _ (abs_nonneg _)]
    · filter_upwards [eventually_ge_atTop 0] with Y hY
      rw [hfg _ _ hY]

/-- **From expansions to the swap rule.** The profiles `A k` are given by the limit on the ray
`x = v y`, `y → 0`, `v = exp T` fixed. -/
theorem wexp_swapDecomp {F : ℝ → ℝ → ℝ} (hf : WexpMem {0, 1} f) (hg : WexpMem {0} g)
    (hF : ∀ x, 0 < x → ∀ y, 0 < y → F x y = wexpSide true f x y + wexpSide false g x y)
    {K : ℕ} {A : ℕ → ℝ → ℝ} (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y -
      ∑ k ∈ Finset.range K, Y ^ k * A k T) atTop (𝓝 0)) :
    ∃ m, K ≤ m ∧ SwapDecomp m F fun k v => if k < K then (-1) ^ k * A k (log v) else 0 := by
  obtain ⟨m₀, h1⟩ := hf.corner
  set m := max m₀ K with hm
  obtain ⟨h, φ, ⟨p, hp⟩, h2, h3⟩ := h1 m (le_max_left _ _)
  have hKm : K ≤ m := le_max_right _ _
  refine ⟨m, hKm, ?_⟩
  -- the profiles agree with `A` up to polynomials
  have key (T : ℝ) (k : ℕ) (hk : k ≤ m) :
      (-1) ^ k * h k (exp T) + (p k).eval T = if k < K then A k T else 0 := by
    set c : ℕ → ℝ := fun k => ((-1) ^ k * h k (exp T) + (p k).eval T) -
      if k < K then A k T else 0 with hc
    set R : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1), .monomial k (c k) with hR
    have h4 : Tendsto (fun Y => R.eval Y) atTop (𝓝 0) := by
      have := (hA T).sub (h3 T)
      rw [sub_zero] at this
      refine this.congr fun Y => ?_
      have h5 : ∑ k ∈ Finset.range K, Y ^ k * A k T =
          ∑ k ∈ Finset.range (m + 1), Y ^ k * if k < K then A k T else 0 := by
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk => ?_)
          fun k hk => by simp [Finset.mem_range.1 hk]
        simp only [Finset.mem_sdiff, Finset.mem_range] at hk
        simp [hk.2]
      rw [h5, hp, hR, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial, hc, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_comm (Y ^ _)]
      ring
    obtain ⟨h5, h6⟩ := (Polynomial.tendsto_nhds_iff R).1 h4
    have h7 : R = 0 := Polynomial.leadingCoeff_eq_zero.1 h5
    have h8 : R.coeff k = c k := by
      rw [hR, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' _ _ _, ite_eq_left (by simp; omega)]
    rw [h7, Polynomial.coeff_zero] at h8
    linarith [h8]
  -- polynomial profiles cost nothing
  have hpoly : SwapDecomp m (fun _ _ => 0) fun k v =>
      ((Finset.range (m + 1)).toList.map fun j =>
        (Pi.single j (fun v => (-1) ^ j * (p j).eval (log v)) : ℕ → ℝ → ℝ) k v).sum := by
    refine (SwapDecomp.list_sum _ fun j hj => ?_).congr fun x _ y _ => List.sum_map_zero
    have e1 := SwapDecomp.corner (m := m) (k := j) (by simpa [Nat.lt_succ_iff] using hj)
      ((WexpE.poly (p j)).classE.const_mul ((-1) ^ j))
    have e2 : WexpFlat (wexpSide true fun X Y => Y ^ j * (p j).eval (X + Y)) := by
      refine WexpMem.flat ((WexpMem.ray_poly (p j) (mem_singleton 0) (.const 1) j 1).congr
        fun X Y _ => ?_) true
      simp
    have e3 := e1.add ((e2 m).const_mul (-1))
    simp only [Pi.zero_apply, mul_zero, add_zero] at e3
    refine e3.congr fun x hx y hy => ?_
    unfold wexpSide cornerTerm
    by_cases h1 : y < 1
    · have h2 : |log y| = -log y := abs_of_nonpos (log_nonpos hy.le h1.le)
      simp only [h1, ↓reduceIte, decide_true, h2, log_div hx.ne' hy.ne']
      rw [neg_pow (log y), ← sub_eq_add_neg]
      ring
    · simp [h1]
  obtain ⟨hE, L, R, hL, hR, e⟩ := ((h2.add (hg.flat false m)).add hpoly).congr
    (F' := F) fun x hx y hy => by rw [hF x hx y hy, add_zero]
  have hprof (k : ℕ) (hk : k ≤ m) (v : ℝ) (hv : 0 < v) :
      h k v + (0 : ℕ → ℝ → ℝ) k v + ((Finset.range (m + 1)).toList.map fun j =>
        (Pi.single j (fun v => (-1) ^ j * (p j).eval (log v)) : ℕ → ℝ → ℝ) k v).sum =
      if k < K then (-1) ^ k * A k (log v) else 0 := by
    have h4 := key (log v) k hk
    rw [exp_log hv] at h4
    rw [Finset.sum_map_toList, Finset.sum_eq_single_of_mem k (by simp; omega) fun j _ hj => by
      simp [Pi.single_eq_of_ne hj.symm]]
    have h5 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have h6 := congrArg ((-1 : ℝ) ^ k * ·) h4
    simp only [mul_add, ← mul_assoc, h5, one_mul, mul_ite, mul_zero] at h6
    simpa using h6
  refine ⟨fun k => ?_, L, R, hL, hR, fun x hx y hy => ?_⟩
  · by_cases hk : k ≤ m
    · exact (hE k).congr (hprof k hk)
    · exact classE_zero.congr fun v _ => by simp [show ¬k < K by omega]
  · rw [e x hx y hy]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold cornerTerm
    beta_reduce
    rw [hprof k (by simpa [Nat.lt_succ_iff] using hk) _ (div_pos hx hy)]

end QED.Polylog

end
