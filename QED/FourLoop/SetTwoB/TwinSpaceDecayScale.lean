/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bounded first momentum and a large second momentum

For `s ≤ 16` and `t > 4096` the average of the integrand differs from its leading term by at most
a constant times `(1 + φ(s)) / (s t²)`, where `φ(s)` is the average of `1/A`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section
open RotMean AverageMean

variable {s t : ℝ} {z : ℂ} {L : List (ℕ × Term)}

/-- The number of letters which are bounded by the first line. -/
def cnt (l : List (Fin 5)) : ℕ := (l.map ![1, 0, 0, 1, 0]).sum

/-- The first line has at most the power two after cancellation. -/
def Mild (L : List (ℕ × Term)) : Prop := ∀ q ∈ L, ∀ r ∈ q.2.rows, q.2.i ≤ 2 + cnt r.2

instance (L : List (ℕ × Term)) : Decidable (Mild L) := by unfold Mild; infer_instance

theorem mono_line {x : Letters} {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (h₀ : ‖x 0‖ ≤ a)
    (h₁ : ‖x 1‖ ≤ τ ^ 2) (h₂ : ‖x 2‖ ≤ 8 * τ) (h₃ : ‖x 3‖ ≤ a) (h₄ : ‖x 4‖ ≤ 8 * τ)
    (l : List (Fin 5)) : ‖mono l x‖ ≤ 8 ^ l.length * (a ^ cnt l * τ ^ large l) := by
  induction l with
  | nil => simp [mono, cnt, large]
  | cons i l hl =>
    have e₂ : cnt (i :: l) = ![1, 0, 0, 1, 0] i + cnt l := by simp [cnt]
    have e₃ : large (i :: l) = ![0, 2, 1, 0, 1] i + large l := by simp [large]
    have hi : ‖x i‖ ≤ 8 * (a ^ (![1, 0, 0, 1, 0] i : ℕ) * τ ^ (![0, 2, 1, 0, 1] i : ℕ)) := by
      have hτ2 : 0 ≤ τ ^ 2 := by positivity
      fin_cases i
      · simpa using h₀.trans (by linarith)
      · simpa using h₁.trans (by linarith)
      · simpa using h₂
      · simpa using h₃.trans (by linarith)
      · simpa using h₄
    rw [mono_cons, norm_mul, e₂, e₃, pow_add, pow_add, List.length_cons, pow_succ]
    refine (mul_le_mul hi hl (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

/-- The lines for a large second momentum. -/
structure Tall (s t : ℝ) (z : ℂ) (x : Letters) : Prop where
  low : s ≤ ‖lineA' 1 x‖
  high : ‖lineA' 1 x‖ ≤ 24
  inv : s / ‖lineA' 1 x‖ ^ 2 = ((lineA x)⁻¹).re
  zero : ‖x 0‖ ≤ ‖lineA' 1 x‖
  three : ‖x 3‖ ≤ ‖lineA' 1 x‖
  two : ‖x 2‖ ≤ 8 * √t
  four : ‖x 4‖ ≤ 8 * √t
  one : ‖x 1‖ = t
  second : t ≤ 2 * ‖lineB' 1 z x‖
  third : t ≤ 2 * ‖lineC' 1 z x‖

theorem tall (hs : 0 < s) (hs' : s ≤ 16) (ht : 4096 < t) (hz : ‖z‖ ≤ √t / 64)
    (w : ℝ × ℝ × ℝ) : Tall s t z (point s t w) := by
  have ht0 : 0 < t := by linarith
  have hx := point_sized hs ht0 w
  have h16 : √s ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have ps := sqrt_pos.2 hs
  have pt := sqrt_pos.2 ht0
  have htt := sq_sqrt ht0.le
  have a₀ : ‖point s t w 0‖ = s := by
    rw [point_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have a₁ : ‖point s t w 1‖ = t := by
    rw [point_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have a₂ : ‖point s t w 2‖ ≤ 8 * √t := hx.two.trans (by nlinarith)
  have a₃ : ‖point s t w 3‖ ≤ 8 := hx.three.trans (by linarith)
  have a₄ := hx.four
  have eA : lineA' 1 (point s t w) = lineA (point s t w) := by rw [lineA', lineA, one_mul]
  have h3 : (point s t w 3).re = 0 := by simp [point]
  have re : (lineA (point s t w)).re = s := by simp [lineA, point_zero, h3]
  have im : (lineA (point s t w)).im = (point s t w 3).im := by simp [lineA, point_zero]
  have b₁ : ‖z * point s t w 2‖ ≤ t / 8 := by
    rw [norm_mul]
    calc ‖z‖ * ‖point s t w 2‖ ≤ (√t / 64) * (8 * √t) := by gcongr
      _ = t / 8 := by nlinarith
  have b₂ : ‖z * point s t w 4‖ ≤ t / 32 := by
    rw [norm_mul]
    calc ‖z‖ * ‖point s t w 4‖ ≤ (√t / 64) * (2 * √t) := by gcongr
      _ = t / 32 := by nlinarith
  have zz : ‖z‖ ^ 2 ≤ t / 4096 := by
    calc ‖z‖ ^ 2 ≤ (√t / 64) ^ 2 := by gcongr
      _ = t / 4096 := by rw [div_pow, htt]; norm_num
  have b₃ : ‖z ^ 2 * point s t w 0‖ ≤ t / 256 := by
    rw [norm_mul, norm_pow, a₀]
    calc ‖z‖ ^ 2 * s ≤ t / 4096 * 16 := by gcongr
      _ = t / 256 := by ring
  have b₄ : ‖z ^ 2 * point s t w 3‖ ≤ t / 512 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖point s t w 3‖ ≤ t / 4096 * 8 := by gcongr
      _ = t / 512 := by ring
  constructor
  · rw [eA]; exact re.symm.le.trans (Complex.re_le_norm _)
  · rw [lineA', one_mul]
    exact (norm_add_le _ _).trans (by rw [a₀]; linarith)
  · rw [eA, Complex.inv_re, re, Complex.normSq_eq_norm_sq]
  · rw [eA, a₀]; exact re.symm.le.trans (Complex.re_le_norm _)
  · rw [eA]
    have : ‖point s t w 3‖ = |(lineA (point s t w)).im| := by
      have e : point s t w 3 = ((point s t w 3).im : ℂ) * Complex.I :=
        Complex.ext (by simp [h3]) (by simp)
      rw [im, ← Real.norm_eq_abs, ← Complex.norm_real]
      conv_lhs => rw [e, norm_mul, Complex.norm_I, mul_one]
    rw [this]
    exact Complex.abs_im_le_norm _
  · exact a₂
  · exact a₄.trans (by linarith)
  · exact a₁
  · have := norm_add_ge _ _ a₁.ge b₂
    rw [lineB', mul_one]
    linarith
  · have h := norm_add_ge _ _ (norm_add_ge _ _ (norm_add_ge _ _ (norm_add_ge _ _ a₁.ge b₁) b₃)
      b₂) b₄
    rw [lineC', mul_one, mul_one]
    linarith

/-- One row. -/
theorem row_scale {p : ℕ} {T : Term} (r : ℚ × List (Fin 5)) (hi : T.i ≤ 2 + cnt r.2)
    (hf : large r.2 + 2 ≤ 2 * (T.j + T.k + p)) {x : Letters} (hs : 0 < s) (ht : 4096 < t)
    (hz : ‖z‖ ≤ √t / 64) (h : Tall s t z x) :
    ‖(r.1 : ℂ) * (1 ^ massPow p T r.2 * z ^ scalePow p T r.2 * mono r.2 x) *
      (bottom p T 1 z x)⁻¹‖ ≤
    |(r.1 : ℝ)| * (8 ^ r.2.length * 2 ^ (T.j + T.k) * 24 ^ (cnt r.2 + 1)) *
      (s⁻¹ * t⁻¹ * (1 + ((lineA x)⁻¹).re)) := by
  have ht0 : 0 < t := by linarith
  have pt := sqrt_pos.2 ht0
  have htt := sq_sqrt ht0.le
  have hm := mono_line (norm_nonneg _) pt.le h.zero (by rw [h.one, htt]) h.two h.three h.four r.2
  rw [← h.inv]
  set a := ‖lineA' 1 x‖ with ha
  have ha0 : 0 < a := hs.trans_le h.low
  have hB : 0 < ‖lineB' 1 z x‖ := by linarith [h.second]
  have hC : 0 < ‖lineC' 1 z x‖ := by linarith [h.third]
  set f := scalePow p T r.2 with hfd
  have e : f + large r.2 + 2 = 2 * (T.j + T.k + p) := by simp only [hfd, scalePow]; omega
  -- the powers of the first line
  have k₁ : s * a ^ cnt r.2 ≤ 24 ^ (cnt r.2 + 1) * (1 + s / a ^ 2) * a ^ T.i := by
    have hsa : 0 ≤ s / a ^ 2 := by positivity
    have one : (1 : ℝ) ≤ 24 ^ (cnt r.2 + 1) := one_le_pow₀ (by norm_num)
    rcases Nat.lt_or_ge (cnt r.2) T.i with hc | hc
    · rcases (by omega : T.i = cnt r.2 + 1 ∨ T.i = cnt r.2 + 2) with hc | hc <;> rw [hc]
      · calc s * a ^ cnt r.2 ≤ a * a ^ cnt r.2 := by gcongr; exact h.low
          _ = 1 * (1 + 0) * a ^ (cnt r.2 + 1) := by ring
          _ ≤ _ := by gcongr
      · calc s * a ^ cnt r.2 = 1 * (0 + s / a ^ 2) * a ^ (cnt r.2 + 2) := by field_simp; ring
          _ ≤ _ := by gcongr; norm_num
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
      calc s * a ^ cnt r.2 ≤ 24 * (24 ^ d * a ^ T.i) := by
            rw [hd, pow_add, mul_comm (a ^ T.i)]
            gcongr
            · exact h.low.trans h.high
            · exact h.high
        _ = 24 ^ (d + 1) * (1 + 0) * a ^ T.i := by ring
        _ ≤ _ := by
          gcongr
          · norm_num
          · omega
  have k₂ : ‖z‖ ^ f * √t ^ large r.2 * t ≤ t ^ (T.j + T.k + p) := by
    calc ‖z‖ ^ f * √t ^ large r.2 * t ≤ √t ^ f * √t ^ large r.2 * √t ^ 2 := by
          rw [htt]
          gcongr
          exact hz.trans (by linarith)
      _ = _ := by rw [← pow_add, ← pow_add, e, pow_mul, htt]
  have k₃ : t ^ (T.j + T.k + p) ≤
      2 ^ (T.j + T.k) * (‖lineB' 1 z x‖ ^ T.j * ‖lineC' 1 z x‖ ^ T.k * t ^ p) := by
    calc t ^ (T.j + T.k + p) = t ^ T.j * t ^ T.k * t ^ p := by rw [pow_add, pow_add]
      _ ≤ (2 * ‖lineB' 1 z x‖) ^ T.j * (2 * ‖lineC' 1 z x‖) ^ T.k * t ^ p := by
          gcongr
          · exact h.second
          · exact h.third
      _ = _ := by ring
  rw [norm_mul, norm_mul, norm_inv, norm_rat, one_pow, one_mul, norm_mul, norm_pow, bottom,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, h.one, ← ha,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set b := ‖lineB' 1 z x‖ ^ T.j * ‖lineC' 1 z x‖ ^ T.k * t ^ p with hb
  have hb0 : 0 < b := by positivity
  calc ‖z‖ ^ f * ‖mono r.2 x‖ ≤
        ‖z‖ ^ f * (8 ^ r.2.length * (a ^ cnt r.2 * √t ^ large r.2)) := by gcongr
    _ = 8 ^ r.2.length * (s * a ^ cnt r.2) * (‖z‖ ^ f * √t ^ large r.2 * t) * (s⁻¹ * t⁻¹) := by
        field_simp
    _ ≤ 8 ^ r.2.length * (24 ^ (cnt r.2 + 1) * (1 + s / a ^ 2) * a ^ T.i) *
          (2 ^ (T.j + T.k) * b) * (s⁻¹ * t⁻¹) := by
        have := k₂.trans k₃
        gcongr ?_ * ?_ * _
        gcongr
    _ = _ := by rw [hb]; ring

/-- The integrand at every scale. -/
theorem Fam_scale_size (hF : FitsAll L) (hM : Mild L) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ a : (ℝ × ℝ) × ℂ × ℝ × ℝ × ℝ,
      (0 < a.1.1 ∧ a.1.1 ≤ 16 ∧ 4096 < a.1.2 ∧ ‖a.2.1‖ ≤ √a.1.2 / 64) →
    ‖Fam L 1 a.2.1 (point a.1.1 a.1.2 a.2.2)‖ ≤ K * (a.1.1⁻¹ * a.1.2⁻¹ *
      (1 + ((lineA (point a.1.1 a.1.2 a.2.2))⁻¹).re)) := by
  refine list_bound L (fun q (a : (ℝ × ℝ) × ℂ × ℝ × ℝ × ℝ) =>
    fam q.1 q.2 1 a.2.1 (point a.1.1 a.1.2 a.2.2)) _ _ fun q hq => ?_
  have h := list_bound q.2.rows (fun r (a : (ℝ × ℝ) × ℂ × ℝ × ℝ × ℝ) =>
    (r.1 : ℂ) * (1 ^ massPow q.1 q.2 r.2 * a.2.1 ^ scalePow q.1 q.2 r.2 *
      mono r.2 (point a.1.1 a.1.2 a.2.2)) *
      (bottom q.1 q.2 1 a.2.1 (point a.1.1 a.1.2 a.2.2))⁻¹)
    (fun a => a.1.1⁻¹ * a.1.2⁻¹ * (1 + ((lineA (point a.1.1 a.1.2 a.2.2))⁻¹).re))
    (fun a => 0 < a.1.1 ∧ a.1.1 ≤ 16 ∧ 4096 < a.1.2 ∧ ‖a.2.1‖ ≤ √a.1.2 / 64)
    fun r hr => ⟨|(r.1 : ℝ)| * (8 ^ r.2.length * 2 ^ (q.2.j + q.2.k) * 24 ^ (cnt r.2 + 1)),
      by positivity, fun a ha => row_scale r (hM q hq r hr) (hF q hq r hr).2 ha.1 ha.2.2.1
        ha.2.2.2 (tall ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 a.2.2)⟩
  simp only [List.sum_map_mul_right, ← div_eq_mul_inv (List.sum _)] at h
  exact h

/-- **Bounded first momentum**: the average differs little from its leading term. -/
theorem avg_scale (hF : FitsAll L) (hM : Mild L) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, 0 < s → s ≤ 16 →
    4096 < t → ‖Avg L 1 1 s t - Avg L 1 0 s t‖ ≤ K * (1 + phi s) / (s * t ^ 2) := by
  obtain ⟨K, hK, hb⟩ := Fam_scale_size hF hM
  refine ⟨8192 * K, by positivity, fun s t hs hs' ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have pt := sqrt_pos.2 ht0
  have htt := sq_sqrt ht0.le
  have hR : 1 < √t / 64 := by
    rw [lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have sd (z : ℂ) (hz : ‖z‖ ≤ √t / 64) (w : ℝ × ℝ × ℝ) : Sound 1 z (point s t w) := by
    have h := tall hs hs' ht hz w
    refine ⟨norm_pos_iff.1 (hs.trans_le h.low), norm_pos_iff.1 (by linarith [h.second]),
      norm_pos_iff.1 (by linarith [h.third]), norm_pos_iff.1 (by linarith [h.one])⟩
  have m₀ : ‖(0 : ℂ)‖ ≤ √t / 64 := by rw [norm_zero]; linarith
  have m₁ : ‖(1 : ℂ)‖ ≤ √t / 64 := by rw [norm_one]; exact hR.le
  have m₂ : ‖(-1 : ℂ)‖ ≤ √t / 64 := by rw [norm_neg]; exact m₁
  have c₁ := Fam_cont L (sd 1 m₁)
  have c₂ := Fam_cont L (sd (-1) m₂)
  have c₀ := Fam_cont L (sd 0 m₀)
  have e : mean (fun x => 2⁻¹ * (Fam L 1 1 x + Fam L 1 (-1) x) - Fam L 1 0 x) s t =
      Avg L 1 1 s t - Avg L 1 0 s t := by
    rw [mean_sub (F := fun x => 2⁻¹ * (Fam L 1 1 x + Fam L 1 (-1) x))
      (continuous_const.mul (c₁.add c₂)) c₀, mean_mul, mean_add c₁ c₂]
    change 2⁻¹ * (Avg L 1 1 s t + Avg L 1 (-1) s t) - Avg L 1 0 s t = _
    rw [Avg_negL hF]
    ring
  have pw (w : ℝ × ℝ × ℝ) : ‖2⁻¹ * (Fam L 1 1 (point s t w) + Fam L 1 (-1) (point s t w)) -
      Fam L 1 0 (point s t w)‖ ≤
      8192 * K / (s * t ^ 2) * (1 + ((lineA (point s t w))⁻¹).re) := by
    have h := even_schwarz (f := fun z => Fam L 1 z (point s t w)) hR
      (Fam_scale L _ fun z hz => sd z (ball_le hz) w)
      (M := K * (s⁻¹ * t⁻¹ * (1 + ((lineA (point s t w))⁻¹).re)))
      fun z hz => hb ((s, t), z, w) ⟨hs, hs', ht, ball_le hz⟩
    rw [div_eq_inv_mul (Fam L 1 1 _ + Fam L 1 (-1) _)] at h
    refine h.trans_eq ?_
    rw [div_pow, htt]
    field_simp
    ring
  have cA : Continuous fun w => (lineA (point s t w))⁻¹ :=
    (lineA_cont s t).inv₀ (lineA_ne hs t)
  have h := norm_mean_le (s := s) (t := t)
    (F := fun x => 2⁻¹ * (Fam L 1 1 x + Fam L 1 (-1) x) - Fam L 1 0 x)
    (G := fun x => ((8192 * K / (s * t ^ 2) : ℝ) : ℂ) * (1 + (lineA x)⁻¹))
    (continuous_const.mul (continuous_const.add cA)) fun w => by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
      exact pw w
  rw [e, mean_mul, Complex.re_ofReal_mul, mean_add (F := fun _ => 1) continuous_const cA,
    mean_one, Complex.add_re, Complex.one_re] at h
  have p := pole_one hs ht0
  simp only [pole, pow_one] at p
  rw [p] at h
  refine h.trans_eq ?_
  ring

end
end QED.ChainPilot.Twin.Space.Decay
end
