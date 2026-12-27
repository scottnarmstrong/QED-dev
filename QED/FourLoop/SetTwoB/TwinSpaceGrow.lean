/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceExpand
public import QED.FourLoop.SetTwoB.TwinSpaceInner
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counterterms at infinity from expansions with one logarithm

A function `f s t = X s t + log t * Y s t`, where `X` and `Y` have expansions in `1/t`, needs four
counterterms at infinity, with the coefficients of `1`, `1/t`, `log t` and `log t / t`. After their
subtraction the function and its derivative along a line `t = s + d` are bounded by a multiple of
`(1 + d) ^ (-3/2)`, uniformly for `s` near `s₀`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Large
open QED.ChainPilot.Twin.Space.Inner (Counter)
variable {U : Set ℝ} {K M s₀ s d t : ℝ} {f X Y : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ}

/-- The derivative of an expansion along a line on which `t - s` is constant. -/
theorem Expansion.line (h : Expansion U K M f A) (hs : s ∈ U) (ht : 2 * K < s + d) :
    HasDerivAt (fun s => f s (s + d)) (deriv (fun x => f x (s + d)) s + deriv (f s) (s + d)) s := by
  have k₁ := h.one_le
  have hK : 0 < K := zero_lt_one.trans_le k₁
  have hK₂ : 0 < 2 * K := by positivity
  have m₀ := h.nonneg
  obtain ⟨T, hT, hTt⟩ := exists_between ht
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (h.isOpen.inter (isOpen_lt continuous_const
    (continuous_id.add continuous_const) : IsOpen {x : ℝ | T < id x + d})) s ⟨hs, hTt⟩
  have hT₀ : 0 < T := hK₂.trans hT
  have hd (x : ℝ) (hx : x ∈ U) (hx' : T < x + d) (n : ℕ) :
      HasDerivAt (fun x => A n x / (x + d) ^ n)
        (deriv (A n) x / (x + d) ^ n + -(n * A n x) / (x + d) ^ n / (x + d)) x := by
    have hx₀ : x + d ≠ 0 := (hT₀.trans hx').ne'
    refine ((h.diff x hx n).hasDerivAt.fun_div (((hasDerivAt_id' x).add_const d).fun_pow n)
      (pow_ne_zero n hx₀)).congr_deriv ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hu := (geometric hK₂ hT M).add (geometric hK₂ hT M)
  have key := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball s ε).isPreconnected (g := fun n x => A n x / (x + d) ^ n)
    (g' := fun n x => deriv (A n) x / (x + d) ^ n + -(n * A n x) / (x + d) ^ n / (x + d))
    (fun n x hx => hd x (hb hx).1 (hb hx).2 n) (fun n x hx => ?_) (Metric.mem_ball_self hε)
    (h.sum s hs (s + d) (by linarith)).summable (Metric.mem_ball_self hε)
  · have a := (h.derivS hs (t := s + d) (by linarith)).2
    have b := (h.derivT hs ht).2.div_const (s + d)
    rw [mul_div_cancel_left₀ _ (hK₂.trans ht).ne'] at b
    rw [(a.add b).tsum_eq] at key
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds s hε] with x hx
    have hx' : T < x + d := (hb hx).2
    exact (h.sum x (hb hx).1 (x + d) (by linarith)).tsum_eq.symm
  · have hx' : T < x + d := (hb hx).2
    have hx₁ : 1 ≤ x + d := by linarith
    have up {a : ℝ} (ha : |a| ≤ M * (2 * K) ^ n) : ‖a / (x + d) ^ n‖ ≤ M * (2 * K / T) ^ n := by
      refine (term_le hK₂ (hT.trans hx') ha).trans ?_
      gcongr
    refine (norm_add_le _ _).trans (add_le_add (up ((h.coefS x (hb hx).1 n).trans ?_)) ?_)
    · gcongr
      linarith
    · rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans hx₁)]
      exact (div_le_self (norm_nonneg _) hx₁).trans (up (h.coefT (hb hx).1 n))

/-- A function with an expansion which contains the logarithm of `t` to the first power. -/
structure Grow (s₀ : ℝ) (f : ℝ → ℝ → ℝ) (A B : ℕ → ℝ → ℝ) : Prop where
  parts : ∃ X Y, Expandable s₀ X A ∧ Expandable s₀ Y B ∧
    ∀ s t, 0 < s → s < t → f s t = X s t + log t * Y s t

/-- The counterterm at infinity. -/
def tailVal (A B : ℕ → ℝ → ℝ) (s d : ℝ) : ℝ :=
  A 0 s * (s + d) + A 1 s * log (s + d) + B 0 s * ((s + d) * log (s + d) - (s + d)) +
    B 1 s * (log (s + d) ^ 2 / 2)

/-- The derivative of the counterterm in `s`. -/
def tailDs (A B : ℕ → ℝ → ℝ) (s d : ℝ) : ℝ :=
  (deriv (A 0) s * (s + d) + A 0 s * 1) + (deriv (A 1) s * log (s + d) + A 1 s * (s + d)⁻¹) +
    (deriv (B 0) s * ((s + d) * log (s + d) - (s + d)) + B 0 s * log (s + d)) +
    (deriv (B 1) s * (log (s + d) ^ 2 / 2) + B 1 s * (log (s + d) / (s + d)))

/-- The derivative of the counterterm in `d`. -/
def tailDd (A B : ℕ → ℝ → ℝ) (s d : ℝ) : ℝ :=
  A 0 s * 1 + A 1 s * (s + d)⁻¹ + B 0 s * log (s + d) + B 1 s * (log (s + d) / (s + d))

/-- The mixed derivative of the counterterm. -/
def tailMix (A B : ℕ → ℝ → ℝ) (s d : ℝ) : ℝ :=
  (deriv (A 0) s * 1 + A 0 s * 0) + (deriv (A 1) s * (s + d)⁻¹ + A 1 s * -((s + d) ^ 2)⁻¹) +
    (deriv (B 0) s * log (s + d) + B 0 s * (s + d)⁻¹) +
    (deriv (B 1) s * (log (s + d) / (s + d)) + B 1 s * ((1 - log (s + d)) / (s + d) ^ 2))

/-- The four counterterms at infinity. -/
theorem exists_counter (hU : ∀ s ∈ U, 0 < s) (hA : ∀ s ∈ U, ∀ n, DifferentiableAt ℝ (A n) s)
    (hB : ∀ s ∈ U, ∀ n, DifferentiableAt ℝ (B n) s) : ∃ Q : Counter U,
    Q.val = tailVal A B ∧ Q.ds = tailDs A B ∧ Q.dd = tailDd A B ∧ Q.mix = tailMix A B := by
  have ne {t : ℝ} (h : t ∈ Ioi (0 : ℝ)) : t ≠ 0 := ne_of_gt h
  have cl : ContinuousOn (fun t : ℝ => log t) (Ioi 0) := continuousOn_id.log fun _ h => ne h
  let p₁ := Counter.shift (U := U) (A 0) (deriv (A 0)) (fun t => t) (fun _ => 1) (fun _ => 0) hU
    (fun s hs => (hA s hs 0).hasDerivAt) (fun t _ => hasDerivAt_id' t)
    (fun t _ => hasDerivAt_const t 1) continuousOn_const
  let p₂ := Counter.shift (U := U) (A 1) (deriv (A 1)) log (fun t => t⁻¹) (fun t => -(t ^ 2)⁻¹) hU
    (fun s hs => (hA s hs 1).hasDerivAt) (fun t ht => hasDerivAt_log ht.ne')
    (fun t ht => hasDerivAt_inv ht.ne')
    ((continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne ht)).neg
  let p₃ := Counter.shift (U := U) (B 0) (deriv (B 0)) (fun t => t * log t - t) log (fun t => t⁻¹)
    hU (fun s hs => (hB s hs 0).hasDerivAt)
    (fun t ht => (((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.ne')).fun_sub
      (hasDerivAt_id' t)).congr_deriv (by have := ht.ne'; field_simp; ring))
    (fun t ht => hasDerivAt_log ht.ne') (continuousOn_id.inv₀ fun t ht => ne ht)
  let p₄ := Counter.shift (U := U) (B 1) (deriv (B 1)) (fun t => log t ^ 2 / 2)
    (fun t => log t / t) (fun t => (1 - log t) / t ^ 2) hU (fun s hs => (hB s hs 1).hasDerivAt)
    (fun t ht => (((hasDerivAt_log ht.ne').fun_pow 2).div_const 2).congr_deriv (by
      have := ht.ne'; field_simp; ring))
    (fun t ht => ((hasDerivAt_log ht.ne').fun_div (hasDerivAt_id' t) ht.ne').congr_deriv (by
      have := ht.ne'; field_simp))
    ((continuousOn_const.sub cl).div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (ne ht))
  exact ⟨((p₁.add p₂).add p₃).add p₄, rfl, rfl, rfl, rfl⟩

/-- The weight which bounds all remainders. -/
def weight (d : ℝ) : ℝ := (1 + d) ^ (-(3 / 2) : ℝ)

theorem weight_pos (hd : 0 ≤ d) : 0 < weight d := rpow_pos_of_pos (by linarith) _

theorem weight_anti {e : ℝ} (hd : 0 ≤ d) (h : d ≤ e) : weight e ≤ weight d :=
  rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

theorem weight_integrable (C : ℝ) : IntegrableOn (fun d => C * weight d) (Ioi 0) := by
  have h : Integrable fun x : ℝ => (1 + ‖x‖) ^ (-(3 / 2) : ℝ) :=
    integrable_one_add_norm (by norm_num)
  refine (h.integrableOn.congr_fun (fun d hd => ?_) measurableSet_Ioi).const_mul C
  have : 0 < d := hd
  simp only [weight, Real.norm_of_nonneg this.le]

theorem weight_near (hd : 0 < d) (h : d ≤ 1) : 1 ≤ 4 * weight d := by
  have h₁ := weight_anti hd.le h
  have h₂ : (4 : ℝ)⁻¹ ≤ weight 1 := by
    rw [weight, show (1 : ℝ) + 1 = 2 by norm_num, show (4 : ℝ)⁻¹ = 2 ^ (-2 : ℝ) by
      rw [rpow_neg two_pos.le]; norm_num]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  linarith

theorem weight_far (hd : 1 < d) (h : d ≤ t) : (1 + log t) / t ^ 2 ≤ 12 * weight d := by
  have ht : 1 < t := hd.trans_le h
  have ht₀ : 0 < t := by linarith
  have hq := sqrt_pos.mpr ht₀
  have hl : 1 + log t ≤ 3 * √t := by
    have h₁ := log_le_sub_one_of_pos hq
    rw [log_sqrt ht₀.le] at h₁
    linarith
  have e : √t / t ^ 2 = t ^ (-(3 / 2) : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_sub ht₀]; norm_num
  have h₂ : t ^ (-(3 / 2) : ℝ) ≤ ((1 + d) / 2) ^ (-(3 / 2) : ℝ) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h₃ : ((1 + d) / 2) ^ (-(3 / 2) : ℝ) = 2 ^ (3 / 2 : ℝ) * weight d := by
    rw [div_rpow (by linarith) two_pos.le, weight, rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
  have h₄ : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans ?_
    norm_num
  have h₅ := weight_pos (d := d) (by linarith)
  calc (1 + log t) / t ^ 2 ≤ 3 * √t / t ^ 2 := by gcongr
    _ = 3 * t ^ (-(3 / 2) : ℝ) := by rw [mul_div_assoc, e]
    _ ≤ 3 * (2 ^ (3 / 2 : ℝ) * weight d) := by rw [← h₃]; gcongr
    _ ≤ 12 * weight d := by nlinarith

/-- The counterterms are bounded by a multiple of `1 + t`. -/
theorem tail_le (hX : Expansion U K M X A) (hY : Expansion U K M Y B) (hs : s ∈ U)
    (ht : 1 < s + d) : |tailDd A B s d| ≤ 8 * (M * K) * (1 + (s + d)) ∧
      |tailMix A B s d| ≤ 8 * (M * K) * (1 + (s + d)) := by
  have k₁ := hX.one_le
  have m₀ := hX.nonneg
  have c (n : ℕ) (hn : n ≤ 1) {x : ℝ} (hx : |x| ≤ M * K ^ n) : |x| ≤ M * K :=
    hx.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ k₁ hn).trans_eq (pow_one K)) m₀)
  have a₀ := c 0 zero_le_one (hX.coef s hs 0)
  have a₁ := c 1 le_rfl (hX.coef s hs 1)
  have b₀ := c 0 zero_le_one (hY.coef s hs 0)
  have b₁ := c 1 le_rfl (hY.coef s hs 1)
  have a₂ := c 0 zero_le_one (hX.coefS s hs 0)
  have a₃ := c 1 le_rfl (hX.coefS s hs 1)
  have b₂ := c 0 zero_le_one (hY.coefS s hs 0)
  have b₃ := c 1 le_rfl (hY.coefS s hs 1)
  unfold tailDd tailMix
  set t := s + d
  have ht₀ : 0 < t := by linarith
  have hl := log_nonneg ht.le
  have hl' : log t ≤ t := (log_le_sub_one_of_pos ht₀).trans (by linarith)
  have i₁ : |t⁻¹| ≤ 1 + t := by
    rw [abs_of_pos (inv_pos.mpr ht₀)]; linarith [inv_le_one_of_one_le₀ ht.le]
  have i₂ : |-(t ^ 2)⁻¹| ≤ 1 + t := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ ht.le (n := 2))]
  have i₃ : |log t| ≤ 1 + t := by rw [abs_of_nonneg hl]; linarith
  have i₄ : |log t / t| ≤ 1 + t := by
    rw [abs_of_nonneg (by positivity)]; linarith [(div_le_one ht₀).mpr hl']
  have i₅ : |(1 - log t) / t ^ 2| ≤ 1 + t := by
    rw [abs_div, abs_of_pos (a := t ^ 2) (by positivity)]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ ht.le)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have i₀ : |(1 : ℝ)| ≤ 1 + t := by rw [abs_one]; linarith
  have i₆ : |(0 : ℝ)| ≤ 1 + t := by rw [abs_zero]; linarith
  have p {x y : ℝ} (hx : |x| ≤ M * K) (hy : |y| ≤ 1 + t) : |x * y| ≤ M * K * (1 + t) := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have q₁ := p a₀ i₀
  have q₂ := p a₁ i₁
  have q₃ := p b₀ i₃
  have q₄ := p b₁ i₄
  have r₁ := p a₂ i₀
  have r₂ := p a₀ i₆
  have r₃ := p a₃ i₁
  have r₄ := p a₁ i₂
  have r₅ := p b₂ i₃
  have r₆ := p b₀ i₁
  have r₇ := p b₃ i₄
  have r₈ := p b₁ i₅
  have hp : 0 ≤ M * K * (1 + t) := by positivity
  constructor
  · rw [abs_le] at q₁ q₂ q₃ q₄ ⊢
    constructor <;> linarith [q₁.1, q₁.2, q₂.1, q₂.2, q₃.1, q₃.2, q₄.1, q₄.2]
  · rw [abs_le] at r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ ⊢
    constructor <;> linarith [r₁.1, r₁.2, r₂.1, r₂.2, r₃.1, r₃.2, r₄.1, r₄.2, r₅.1, r₅.2, r₆.1,
      r₆.2, r₇.1, r₇.2, r₈.1, r₈.2]

/-- The remainders after the subtraction, for large `t`. -/
theorem tail_large (hX : Expansion U K M X A) (hY : Expansion U K M Y B) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ U, ∀ d, 4 * K ≤ s + d →
      |X s (s + d) + log (s + d) * Y s (s + d) - tailDd A B s d| ≤
        C * ((1 + log (s + d)) / (s + d) ^ 2) ∧
      |(deriv (fun x => X x (s + d)) s + deriv (X s) (s + d)) +
        (1 / (s + d) * Y s (s + d) + log (s + d) *
          (deriv (fun x => Y x (s + d)) s + deriv (Y s) (s + d))) - tailMix A B s d| ≤
        C * ((1 + log (s + d)) / (s + d) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hX.remainder 2
  obtain ⟨D, hD, h'⟩ := hY.remainder 2
  refine ⟨3 * (C + D), by positivity, fun s hs d ht => ?_⟩
  obtain ⟨x₁, x₂, x₃⟩ := h s hs _ ht
  obtain ⟨y₁, y₂, y₃⟩ := h' s hs _ ht
  unfold tailDd tailMix
  set t := s + d
  have ht₁ : 1 < t := by linarith [hX.one_le]
  have ht₀ : 0 < t := by linarith
  have hl := log_nonneg ht₁.le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul] at x₁ x₂ x₃ y₁ y₂ y₃
  obtain ⟨w, hw⟩ : ∃ w, w = (t ^ 2)⁻¹ := ⟨_, rfl⟩
  have w₀ : 0 < w := by rw [hw]; positivity
  rw [div_eq_mul_inv C (t ^ 2), ← hw] at x₁ x₂ x₃
  rw [div_eq_mul_inv D (t ^ 2), ← hw] at y₁ y₂ y₃
  have i₁ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht₁.le
  have i₀ : 0 < t⁻¹ := by positivity
  have sm {x e c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : |x| ≤ e) : |c * x| ≤ e := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_of_le_one_left (abs_nonneg x) hc').trans hx
  have lg {x e : ℝ} (hx : |x| ≤ e) : |log t * x| ≤ log t * e := by
    rw [abs_mul, abs_of_nonneg hl]; gcongr
  have cw : 0 ≤ C * w := by positivity
  have dw : 0 ≤ D * w := by positivity
  have lc : 0 ≤ log t * (C * w) := by positivity
  have ld : 0 ≤ log t * (D * w) := by positivity
  have e : 3 * (C + D) * ((1 + log t) / t ^ 2) =
      3 * (C * w + D * w + log t * (C * w) + log t * (D * w)) := by
    rw [div_eq_mul_inv, ← hw]; ring
  rw [e]
  have ht₂ : t ≠ 0 := ht₀.ne'
  constructor
  · have z := lg y₁
    have e₁ : X s t + log t * Y s t - (A 0 s * 1 + A 1 s * t⁻¹ + B 0 s * log t +
        B 1 s * (log t / t)) = (X s t - (A 0 s + A 1 s / t)) +
          log t * (Y s t - (B 0 s + B 1 s / t)) := by
      field_simp; ring
    rw [e₁]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have z₁ := sm i₀.le i₁ x₃
    have z₂ := lg y₂
    have z₃ := lg (sm i₀.le i₁ y₃)
    have z₄ := sm i₀.le i₁ y₁
    generalize deriv (fun x => X x t) s = p₁ at *
    generalize deriv (X s) t = p₂ at *
    generalize deriv (fun x => Y x t) s = p₃ at *
    generalize deriv (Y s) t = p₄ at *
    have e₁ : (p₁ + p₂) + (1 / t * Y s t + log t * (p₃ + p₄)) -
        ((deriv (A 0) s * 1 + A 0 s * 0) + (deriv (A 1) s * t⁻¹ + A 1 s * -(t ^ 2)⁻¹) +
          (deriv (B 0) s * log t + B 0 s * t⁻¹) +
          (deriv (B 1) s * (log t / t) + B 1 s * ((1 - log t) / t ^ 2))) =
        (p₁ - (deriv (A 0) s + deriv (A 1) s / t)) + t⁻¹ * (t * p₂ - -A 1 s / t) +
          log t * (p₃ - (deriv (B 0) s + deriv (B 1) s / t)) +
          log t * (t⁻¹ * (t * p₄ - -B 1 s / t)) + t⁻¹ * (Y s t - (B 0 s + B 1 s / t)) := by
      field_simp; ring
    rw [e₁]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    linarith

/-- **The bounds at infinity.** After the subtraction of the four counterterms the function and its
derivative along `t = s + d` are bounded by a multiple of the weight. -/
theorem Grow.far (h : Grow s₀ f A B) {f' : ℝ → ℝ → ℝ}
    (hd : ∀ s d, 0 < s → 0 < d → HasDerivAt (fun s => f s (s + d)) (f' s d) s)
    (hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 (z.1 + z.2)) (Ioi 0 ×ˢ Ioi 0))
    (hc' : ContinuousOn (fun z : ℝ × ℝ => f' z.1 z.2) (Ioi 0 ×ˢ Ioi 0)) :
    ∃ U, IsOpen U ∧ s₀ ∈ U ∧ (∀ s ∈ U, 0 < s) ∧ (∀ s ∈ U, ∀ n, DifferentiableAt ℝ (A n) s) ∧
      (∀ s ∈ U, ∀ n, DifferentiableAt ℝ (B n) s) ∧ ∃ C, 0 ≤ C ∧ ∀ s ∈ U, ∀ d, 1 < d →
        |f s (s + d) - tailDd A B s d| ≤ C * weight d ∧
        |f' s d - tailMix A B s d| ≤ C * weight d := by
  obtain ⟨X, Y, hX, hY, he⟩ := h.parts
  obtain ⟨V, K, M, hsV, eX, eY⟩ := hX.both hY
  obtain ⟨C, hC, large⟩ := tail_large eX eY
  have hs₀ := eX.pos s₀ hsV
  have k₁ := eX.one_le
  have m₀ := eX.nonneg
  let U := V ∩ Ioo (s₀ / 2) (2 * s₀)
  set T := 4 * K + 1 with hT
  have hk : IsCompact (Icc (s₀ / 2) (2 * s₀) ×ˢ Icc (1 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (s₀ / 2) (2 * s₀) ×ˢ Icc (1 : ℝ) T ⊆ Ioi 0 ×ˢ Ioi 0 := fun z hz =>
    ⟨(show 0 < s₀ / 2 by positivity).trans_le hz.1.1, zero_lt_one.trans_le hz.2.1⟩
  obtain ⟨D₁, hD₁⟩ := hk.exists_bound_of_continuousOn (hc.mono hsub)
  obtain ⟨D₂, hD₂⟩ := hk.exists_bound_of_continuousOn (hc'.mono hsub)
  set E := |D₁| + |D₂| + 8 * (M * K) * (1 + (2 * s₀ + T)) with hE
  have hE₀ : 0 ≤ E := by positivity
  have wT : 0 < weight T := weight_pos (by positivity)
  refine ⟨U, eX.isOpen.inter isOpen_Ioo, ⟨hsV, by linarith, by linarith⟩,
    fun s hs => eX.pos s hs.1, fun s hs => eX.diff s hs.1, fun s hs => eY.diff s hs.1,
    12 * C + E * (weight T)⁻¹, by positivity, fun s hs d hd₁ => ?_⟩
  have hs' := eX.pos s hs.1
  have hd₀ : 0 < d := by linarith
  have w₀ := weight_pos hd₀.le
  rcases le_or_gt d T with hdT | hdT
  · have b₁ : |f s (s + d)| ≤ D₁ := hD₁ (s, d) ⟨Ioo_subset_Icc_self hs.2, hd₁.le, hdT⟩
    have b₂ : |f' s d| ≤ D₂ := hD₂ (s, d) ⟨Ioo_subset_Icc_self hs.2, hd₁.le, hdT⟩
    obtain ⟨c₁, c₂⟩ := tail_le eX eY hs.1 (d := d) (by linarith)
    have c₃ : 8 * (M * K) * (1 + (s + d)) ≤ 8 * (M * K) * (1 + (2 * s₀ + T)) := by
      have := hs.2.2
      gcongr
    have hw : E ≤ E * (weight T)⁻¹ * weight d := by
      rw [mul_assoc]
      refine le_mul_of_one_le_right hE₀ ?_
      rw [← div_eq_inv_mul, one_le_div wT]
      exact weight_anti hd₀.le hdT
    have hw' : 0 ≤ 12 * C * weight d := by positivity
    have := le_abs_self D₁
    have := le_abs_self D₂
    have := abs_nonneg D₁
    have := abs_nonneg D₂
    rw [add_mul]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  · have ht : 4 * K ≤ s + d := by linarith
    have ht₀ : 0 < s + d := by linarith
    obtain ⟨l₁, l₂⟩ := large s hs.1 d ht
    have hw : C * ((1 + log (s + d)) / (s + d) ^ 2) ≤
        (12 * C + E * (weight T)⁻¹) * weight d := by
      have := mul_le_mul_of_nonneg_left (weight_far hd₁ (show d ≤ s + d by linarith)) hC
      have : 0 ≤ E * (weight T)⁻¹ * weight d := by positivity
      linarith
    have der := (eX.line hs.1 (d := d) (by linarith)).fun_add
      ((((hasDerivAt_id' s).add_const d).log ht₀.ne').fun_mul (eY.line hs.1 (d := d) (by linarith)))
    have e' : f' s d = _ := (hd s d hs' hd₀).unique (der.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hs'] with x hx
      exact he x (x + d) hx (by linarith)))
    rw [he s (s + d) hs' (by linarith), e']
    exact ⟨l₁.trans hw, l₂.trans hw⟩

end Large
end
end QED.ChainPilot.Twin.Space
end
