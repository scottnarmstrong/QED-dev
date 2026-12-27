/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayFamily
public import QED.FourLoop.SetTwoB.TwinSpaceDecayPeak
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two momenta of different size

If the massless part of a family averages to zero, the average of the integrand is smaller by the
inverse square of the first momentum. If the second momentum is much larger, the average differs
from its leading term by another factor `s / t`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section

variable {s t : ℝ} {L : List (ℕ × Term)} {μ z : ℂ}

/-- The average of a family. -/
def Avg (L : List (ℕ × Term)) (μ z : ℂ) (s t : ℝ) : ℂ := mean (Fam L μ z) s t

theorem Avg_negN (h : MassFits L) (μ z : ℂ) (s t : ℝ) : Avg L (-μ) z s t = Avg L μ z s t := by
  rw [Avg, Avg, ← mean_negN (Fam L μ z)]
  exact mean_congr fun w => (Fam_negN h μ z _).symm

theorem Avg_negL (h : FitsAll L) (μ z : ℂ) (s t : ℝ) : Avg L μ (-z) s t = Avg L μ z s t := by
  rw [Avg, Avg, ← mean_negL (Fam L μ z)]
  exact mean_congr fun w => (Fam_negL h μ z _).symm

theorem mean_const (M : ℂ) (s t : ℝ) : mean (fun _ => M) s t = M := by
  have h := mean_mul M (fun _ => 1) s t
  rwa [AverageMean.mean_one, mul_one] at h

theorem norm_mean_const {F : Letters → ℂ} {M : ℝ} (h : ∀ w, ‖F (point s t w)‖ ≤ M) :
    ‖mean F s t‖ ≤ M := by
  have := norm_mean_le (F := F) (G := fun _ => (M : ℂ)) (s := s) (t := t) continuous_const
    fun w => by simpa using h w
  rwa [mean_const, Complex.ofReal_re] at this

/-! ### Lower bounds of the lines -/

theorem norm_add_ge (a b : ℂ) {A B : ℝ} (ha : A ≤ ‖a‖) (hb : ‖b‖ ≤ B) : A - B ≤ ‖a + b‖ := by
  have h := norm_sub_norm_le a (-b)
  rw [sub_neg_eq_add, norm_neg] at h
  linarith

theorem lineA_wide (hs : 0 < s) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (w : ℝ × ℝ × ℝ) :
    √s ^ 2 ≤ 2 * ‖lineA' μ (point s t w)‖ := by
  have h₀ : √s ^ 2 = s := sq_sqrt hs.le
  have h₁ : ‖point s t w 0‖ = s := by
    rw [point_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h₂ : ‖μ * point s t w 3‖ ≤ 1 / 4 * √s * (2 * √s) := by
    rw [norm_mul]
    exact mul_le_mul hμ (norm_side (sqrt_nonneg s) _) (norm_nonneg _) (by positivity)
  have := norm_add_ge _ _ h₁.ge h₂
  unfold lineA'
  nlinarith

/-- The lines for a second momentum which is much larger than the first. -/
theorem wide_far (hs : 0 < s) (ht : 0 < t) (hμ : ‖μ‖ ≤ 1 / 4 * √s)
    (hz : ‖z‖ * √s ≤ 1 / 6 * √t) (w : ℝ × ℝ × ℝ) :
    Wide √s √t 2 (12 / 11) (24 / 13) μ z (point s t w) := by
  have h₀ : √t ^ 2 = t := sq_sqrt ht.le
  have hx := point_sized hs ht w
  have h₁ : ‖point s t w 1‖ = t := by
    rw [point_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have ps := sqrt_pos.2 hs
  have pt := sqrt_pos.2 ht
  have hzz : 0 ≤ ‖z‖ * √s := by positivity
  have k₄ : ‖z * μ * point s t w 4‖ ≤ t / 12 := by
    rw [norm_mul, norm_mul]
    calc ‖z‖ * ‖μ‖ * ‖point s t w 4‖ ≤ ‖z‖ * (1 / 4 * √s) * (2 * √t) := by
          gcongr; exact hx.four
      _ = (‖z‖ * √s) * (√t / 2) := by ring
      _ ≤ 1 / 6 * √t * (√t / 2) := by gcongr
      _ = t / 12 := by nlinarith
  have k₂ : ‖z * point s t w 2‖ ≤ t / 3 := by
    rw [norm_mul]
    calc ‖z‖ * ‖point s t w 2‖ ≤ ‖z‖ * (2 * (√s * √t)) := by gcongr; exact hx.two
      _ = (‖z‖ * √s) * (2 * √t) := by ring
      _ ≤ 1 / 6 * √t * (2 * √t) := by gcongr
      _ = t / 3 := by nlinarith
  have k₀ : ‖z ^ 2 * point s t w 0‖ ≤ t / 36 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖point s t w 0‖ ≤ ‖z‖ ^ 2 * √s ^ 2 := by gcongr; exact hx.zero
      _ = (‖z‖ * √s) ^ 2 := by ring
      _ ≤ (1 / 6 * √t) ^ 2 := by gcongr
      _ = t / 36 := by nlinarith
  have k₃ : ‖z ^ 2 * μ * point s t w 3‖ ≤ t / 72 := by
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖μ‖ * ‖point s t w 3‖ ≤ ‖z‖ ^ 2 * (1 / 4 * √s) * (2 * √s) := by
          gcongr; exact hx.three
      _ = (‖z‖ * √s) ^ 2 / 2 := by ring
      _ ≤ (1 / 6 * √t) ^ 2 / 2 := by gcongr
      _ = t / 72 := by nlinarith
  refine ⟨lineA_wide hs hμ w, ?_, ?_, by rw [h₁, h₀]⟩
  · have := norm_add_ge _ _ h₁.ge k₄
    rw [h₀, lineB']
    linarith
  · have a₁ := norm_add_ge _ _ h₁.ge k₂
    have a₂ := norm_add_ge _ _ a₁ k₀
    have a₃ := norm_add_ge _ _ a₂ k₄
    have a₄ := norm_add_ge _ _ a₃ k₃
    rw [h₀, lineC']
    linarith

/-- The lines at the original scale for a second momentum which is at least twice the first. -/
theorem wide_mid (hs : 0 < s) (ht : 4 * s ≤ t) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (w : ℝ × ℝ × ℝ) :
    Wide √s √t 2 (4 / 3) 8 μ 1 (point s t w) := by
  have ht0 : 0 < t := by linarith
  have h₀ : √t ^ 2 = t := sq_sqrt ht0.le
  have h₀' : √s ^ 2 = s := sq_sqrt hs.le
  have hst : 2 * √s ≤ √t := by
    rw [show (2 : ℝ) * √s = √(4 * s) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt ht
  have hx := point_sized hs ht0 w
  have h₁ : ‖point s t w 1‖ = t := by
    rw [point_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have ps := sqrt_pos.2 hs
  have pt := sqrt_pos.2 ht0
  have k₄ : ‖1 * μ * point s t w 4‖ ≤ t / 4 := by
    rw [one_mul, norm_mul]
    calc ‖μ‖ * ‖point s t w 4‖ ≤ (1 / 4 * √s) * (2 * √t) := by gcongr; exact hx.four
      _ = (2 * √s) * (√t / 4) := by ring
      _ ≤ √t * (√t / 4) := by gcongr
      _ = t / 4 := by nlinarith
  refine ⟨lineA_wide hs hμ w, ?_, ?_, by rw [h₁, h₀]⟩
  · have := norm_add_ge _ _ h₁.ge k₄
    rw [h₀, lineB']
    linarith
  · have hr : t / 4 ≤ re₂ s t w := by
      have hd := direction_le w
      rw [re₂, lineC_re]
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (√s * √t)),
        sq_nonneg (√t - 2 * √s)]
    have hr0 : 0 < re₂ s t w := by linarith
    have hq := im_sq_le hs ht0 w
    have hsr : √s ≤ √(re₂ s t w) := sqrt_le_sqrt (by linarith)
    have hR := sq_sqrt hr0.le
    have hq' : |im₂ s t w| ≤ 2 * √(re₂ s t w) :=
      abs_le_of_sq_le_sq (by nlinarith) (by positivity)
    have e : lineC' μ 1 (point s t w) =
        (re₂ s t w : ℂ) + μ * ((im₂ s t w : ℂ) * Complex.I) := by
      rw [← whole_eq, ← sides_eq, lineC', whole]
      ring
    have k : ‖μ * ((im₂ s t w : ℂ) * Complex.I)‖ ≤ re₂ s t w / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc ‖μ‖ * |im₂ s t w| ≤ (1 / 4 * √(re₂ s t w)) * (2 * √(re₂ s t w)) := by
            gcongr
            linarith
        _ = re₂ s t w / 2 := by nlinarith
    have := norm_add_ge (re₂ s t w : ℂ) _ (A := re₂ s t w)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]) k
    rw [h₀, e]
    linarith

/-! ### Gain of one factor -/

/-- The massless part of a family averages to zero. -/
def Still (L : List (ℕ × Term)) (z : ℂ) (s t : ℝ) : Prop := Avg L 0 z s t = 0

theorem ball_le {R : ℝ} {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) R) : ‖z‖ ≤ R :=
  (mem_ball_zero_iff.1 h).le

theorem root_big (hs : 16 < s) : 1 < 1 / 4 * √s := by
  have : (4 : ℝ) < √s := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) hs
  linarith

/-- The average is of relative order `1/s` if the massless part averages to zero. -/
theorem avg_mid (hL : FitsAll L) (hs : 16 < s) (ht : 4 * s ≤ t) (h₀ : Still L 1 s t) :
    ‖Avg L 1 1 s t‖ ≤ 32 * (Cost L (1 / 4) (1 / 2) 2 (4 / 3) 8 : ℝ) / (s * (s * t)) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have ps := sqrt_pos.2 hs0
  have pt := sqrt_pos.2 ht0
  have hst : √s ≤ 1 / 2 * √t := by
    have : √s ≤ √(t / 4) := sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_div ht0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      div_eq_inv_mul, ← one_div] at this
  set K : ℝ := (Cost L (1 / 4) (1 / 2) 2 (4 / 3) 8 : ℝ)
  have wd (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (w : ℝ × ℝ × ℝ) := wide_mid hs0 ht hμ w
  have sd (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (w : ℝ × ℝ × ℝ) := (wd μ hμ w).sound ps pt
  have hR := root_big hs
  have n₀ : ‖(0 : ℂ)‖ ≤ 1 / 4 * √s := by simp
  have n₁ : ‖(1 : ℂ)‖ ≤ 1 / 4 * √s := by rw [norm_one]; exact hR.le
  have n₂ : ‖(-1 : ℂ)‖ ≤ 1 / 4 * √s := by rw [norm_neg]; exact n₁
  have c (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) : Continuous fun w => Fam L μ 1 (point s t w) :=
    Fam_cont L (sd μ hμ)
  have pw (w : ℝ × ℝ × ℝ) : ‖(Fam L 1 1 (point s t w) + Fam L (-1) 1 (point s t w)) / 2 -
      Fam L 0 1 (point s t w)‖ ≤ 32 * K / (s * (s * t)) := by
    have h := even_schwarz (f := fun μ => Fam L μ 1 (point s t w)) hR
      (Fam_mass L _ fun μ hμ => sd μ (ball_le hμ) w) (M := K / (√s ^ 2 * √t ^ 2)) fun μ hμ => by
        have := Fam_size (m := 1 / 4) (η := 1 / 2) (α := 2) (β := 4 / 3) (γ := 8) (by norm_num)
          (by norm_num) ps pt (point_sized hs0 ht0 w) hL (μ := μ) (z := 1)
          (by push_cast; exact ball_le hμ) (by push_cast; rw [norm_one, one_mul]; exact hst)
          (by push_cast; exact wd μ (ball_le hμ) w)
        exact this
    refine h.trans_eq ?_
    rw [mul_pow, sq_sqrt hs0.le, sq_sqrt ht0.le]
    field_simp
    ring
  have e : mean (fun x => 2⁻¹ * (Fam L 1 1 x + Fam L (-1) 1 x) - Fam L 0 1 x) s t =
      Avg L 1 1 s t := by
    rw [mean_sub (F := fun x => 2⁻¹ * (Fam L 1 1 x + Fam L (-1) 1 x))
      (continuous_const.mul ((c 1 n₁).add (c (-1) n₂))) (c 0 n₀), mean_mul,
      mean_add (c 1 n₁) (c (-1) n₂)]
    change 2⁻¹ * (Avg L 1 1 s t + Avg L (-1) 1 s t) - Avg L 0 1 s t = _
    rw [Avg_negN hL.mass, h₀]
    ring
  rw [← e]
  refine norm_mean_const fun w => ?_
  have := pw w
  rwa [div_eq_inv_mul] at this

/-! ### Gain of two factors -/

theorem avg_far (hL : FitsAll L) (hs : 16 < s) (ht : 144 * s ≤ t) (h₀ : Still L 1 s t)
    (h₁ : Still L 0 s t) : ‖Avg L 1 1 s t - Avg L 1 0 s t‖ ≤
      2304 * (Cost L (1 / 4) (1 / 6) 2 (12 / 11) (24 / 13) : ℝ) / (s * t ^ 2) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have ps := sqrt_pos.2 hs0
  have pt := sqrt_pos.2 ht0
  have hst : 12 * √s ≤ √t := by
    rw [show (12 : ℝ) * √s = √(144 * s) by
      rw [Real.sqrt_mul (by norm_num), show (144 : ℝ) = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt ht
  set K : ℝ := (Cost L (1 / 4) (1 / 6) 2 (12 / 11) (24 / 13) : ℝ)
  set R := √t / (6 * √s) with hRd
  have hR1 : 1 < R := by rw [hRd, lt_div_iff₀ (by positivity)]; linarith
  have hR := root_big hs
  have zz {z : ℂ} (h : ‖z‖ ≤ R) : ‖z‖ * √s ≤ 1 / 6 * √t := by
    calc ‖z‖ * √s ≤ R * √s := by gcongr
      _ = 1 / 6 * √t := by rw [hRd]; field_simp
  have wd (μ z : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (hz : ‖z‖ ≤ R) (w : ℝ × ℝ × ℝ) :=
    wide_far hs0 ht0 hμ (zz hz) w
  have sd (μ z : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (hz : ‖z‖ ≤ R) (w : ℝ × ℝ × ℝ) :=
    (wd μ z hμ hz w).sound ps pt
  have n₀ : ‖(0 : ℂ)‖ ≤ 1 / 4 * √s := by simp
  have n₁ : ‖(1 : ℂ)‖ ≤ 1 / 4 * √s := by rw [norm_one]; exact hR.le
  have n₂ : ‖(-1 : ℂ)‖ ≤ 1 / 4 * √s := by rw [norm_neg]; exact n₁
  have m₀ : ‖(0 : ℂ)‖ ≤ R := by rw [norm_zero]; linarith
  have m₁ : ‖(1 : ℂ)‖ ≤ R := by rw [norm_one]; exact hR1.le
  have m₂ : ‖(-1 : ℂ)‖ ≤ R := by rw [norm_neg]; exact m₁
  have c (μ z : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) (hz : ‖z‖ ≤ R) :
      Continuous fun w => Fam L μ z (point s t w) := Fam_cont L (sd μ z hμ hz)
  let V : ℂ → Letters → ℂ := fun μ x => 2⁻¹ * (Fam L μ 1 x + Fam L μ (-1) x) - Fam L μ 0 x
  have cV (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) : Continuous fun w => V μ (point s t w) :=
    (continuous_const.mul ((c μ 1 hμ m₁).add (c μ (-1) hμ m₂))).sub (c μ 0 hμ m₀)
  have mV (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) : mean (V μ) s t = Avg L μ 1 s t - Avg L μ 0 s t := by
    change mean (fun x => 2⁻¹ * (Fam L μ 1 x + Fam L μ (-1) x) - Fam L μ 0 x) s t = _
    rw [mean_sub (F := fun x => 2⁻¹ * (Fam L μ 1 x + Fam L μ (-1) x))
      (continuous_const.mul ((c μ 1 hμ m₁).add (c μ (-1) hμ m₂))) (c μ 0 hμ m₀), mean_mul,
      mean_add (c μ 1 hμ m₁) (c μ (-1) hμ m₂)]
    change 2⁻¹ * (Avg L μ 1 s t + Avg L μ (-1) s t) - Avg L μ 0 s t = _
    rw [Avg_negL hL]
    ring
  have bV (w : ℝ × ℝ × ℝ) (μ : ℂ) (hμ : ‖μ‖ ≤ 1 / 4 * √s) :
      ‖V μ (point s t w)‖ ≤ 72 * K / t ^ 2 := by
    have h := even_schwarz (f := fun z => Fam L μ z (point s t w)) hR1
      (Fam_scale L _ fun z hz => sd μ z hμ (ball_le hz) w) (M := K / (√s ^ 2 * √t ^ 2))
        fun z hz => by
        have := Fam_size (m := 1 / 4) (η := 1 / 6) (α := 2) (β := 12 / 11) (γ := 24 / 13)
          (by norm_num) (by norm_num) ps pt (point_sized hs0 ht0 w) hL (μ := μ) (z := z)
          (by push_cast; exact hμ) (by push_cast; exact zz (ball_le hz))
          (by push_cast; exact wd μ z hμ (ball_le hz) w)
        exact this
    rw [div_eq_inv_mul (Fam L μ 1 _ + Fam L μ (-1) _)] at h
    refine h.trans_eq ?_
    rw [hRd, div_pow, mul_pow, sq_sqrt hs0.le, sq_sqrt ht0.le]
    field_simp
    ring
  have pw (w : ℝ × ℝ × ℝ) : ‖2⁻¹ * (V 1 (point s t w) + V (-1) (point s t w)) -
      V 0 (point s t w)‖ ≤ 2304 * K / (s * t ^ 2) := by
    have hd : DifferentiableOn ℂ (fun μ => V μ (point s t w)) (Metric.ball 0 (1 / 4 * √s)) := by
      have d (z : ℂ) (hz : ‖z‖ ≤ R) :
          DifferentiableOn ℂ (fun μ => Fam L μ z (point s t w)) (Metric.ball 0 (1 / 4 * √s)) :=
        Fam_mass L _ fun μ hμ => sd μ z (ball_le hμ) hz w
      exact (((d 1 m₁).add (d (-1) m₂)).const_mul _).sub (d 0 m₀)
    have h := even_schwarz hR hd (M := 72 * K / t ^ 2) fun μ hμ => bV w μ (ball_le hμ)
    rw [div_eq_inv_mul (V 1 _ + V (-1) _)] at h
    refine h.trans_eq ?_
    rw [mul_pow, sq_sqrt hs0.le]
    field_simp
    ring
  have e : mean (fun x => 2⁻¹ * (V 1 x + V (-1) x) - V 0 x) s t =
      Avg L 1 1 s t - Avg L 1 0 s t := by
    rw [mean_sub (F := fun x => 2⁻¹ * (V 1 x + V (-1) x))
      (continuous_const.mul ((cV 1 n₁).add (cV (-1) n₂))) (cV 0 n₀), mean_mul,
      mean_add (cV 1 n₁) (cV (-1) n₂), mV 1 n₁, mV (-1) n₂, mV 0 n₀, Avg_negN hL.mass, Avg_negN
        hL.mass,
      h₀, h₁]
    ring
  rw [← e]
  exact norm_mean_const pw

end
end QED.ChainPilot.Twin.Space.Decay
end
