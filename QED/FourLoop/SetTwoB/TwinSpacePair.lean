/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEnds
public import QED.FourLoop.SetTwoB.TwinSpaceTeleValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Later coefficients at a large second square

The coefficient of `1/t²` in the average of `1/(A C)`, the coefficient of `1/t³` in the average of
`1/(A B C)`, and the third coefficients of the root and of the angle. The coefficients of the
averages follow from the first ones and from the differential equations in `t`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Pair
open Large Tele
variable {s t : ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

/-! ### Two coefficients at a fixed first square -/

/-- The expansion `a + b/t` with an error `o(1/t)`. -/
def Two (f : ℝ → ℝ) (a b : ℝ) : Prop := Tendsto (fun t => t * (f t - a)) atTop (𝓝 b)

theorem inv_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero

theorem Two.first (h : Two f a b) : Tendsto f atTop (𝓝 a) := by
  have k := (Tendsto.mul h inv_zero).add_const a
  rw [mul_zero, zero_add] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp; ring

theorem Two.add (h : Two f a b) (k : Two g c d) : Two (fun t => f t + g t) (a + c) (b + d) :=
  (Tendsto.add h k).congr fun t => by ring

theorem Two.mul (h : Two f a b) (k : Two g c d) :
    Two (fun t => f t * g t) (a * c) (b * c + a * d) :=
  ((Tendsto.mul h k.first).add (Tendsto.const_mul a k)).congr fun t => by ring

theorem Two.scale (h : Two f a b) (r : ℝ) : Two (fun t => r * f t) (r * a) (r * b) :=
  (Tendsto.const_mul r h).congr fun t => by ring

theorem Two.congr (h : Two f a b) (e : ∀ᶠ t in atTop, g t = f t) (e₀ : c = a) (e₁ : d = b) :
    Two g c d := by
  subst e₀ e₁
  refine Tendsto.congr' ?_ h
  filter_upwards [e] with t ht
  rw [ht]

theorem Two.unique (h : Two f a b) (k : Two f a c) : b = c := tendsto_nhds_unique h k

theorem two_poly (a b c : ℝ) : Two (fun t => a + b * t⁻¹ + c * t⁻¹ ^ 2) a b := by
  have k := (inv_zero.const_mul c).const_add b
  rw [mul_zero, add_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp; ring

theorem two_of {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) (hs : 0 < s) :
    Two (f s) (a₀ s) (a₁ s) := by
  obtain ⟨A, hA, a⟩ := h
  have k := (hA s hs).limit 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    (a s hs).1, (a s hs).2] at k
  exact k

theorem two_ratio (r : ℝ) : Two (fun t => t * (t + r)⁻¹) 1 (-r) :=
  (two_of (.ratio r 0) one_pos).congr (.of_forall fun t => by simp) rfl (by simp)

/-! ### The root and the angle -/

/-- The root `disc t` over `t`. -/
def stem (t : ℝ) : ℝ := √(1 + 4 * t⁻¹)

theorem stem_two : Two stem 1 2 := two_of leads_root one_pos

theorem stem_sq (ht : 0 < t) : stem t ^ 2 = 1 + 4 * t⁻¹ := sq_sqrt (by positivity)

theorem stem_pos (ht : 0 < t) : 0 < stem t := sqrt_pos.mpr (by positivity)

/-- The first coefficients of `t (stem t - 1)`. -/
theorem stem_next : Two (fun t => t * (stem t - 1)) 2 (-2) := by
  have h := ((stem_two.first.add_const 1).inv₀ (by norm_num)).mul (Tendsto.const_mul (-2) stem_two)
  have e : (1 + 1 : ℝ)⁻¹ * (-2 * 2) = -2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have p := stem_pos ht
  have q := stem_sq ht
  have r : t * stem t ^ 2 = t + 4 := by rw [q]; field_simp
  field_simp
  linear_combination -r

/-- Three coefficients of the root, with an error of the third order. -/
theorem stem_three : ∃ c, Tendsto (fun t => t ^ 3 * (stem t - (1 + 2 / t - 2 / t ^ 2))) atTop
    (𝓝 c) := by
  obtain ⟨A, hA, a⟩ := leads_root
  have h₂ := (hA 1 one_pos).limit 2
  have h₃ := (hA 1 one_pos).limit 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    (a 1 one_pos).1, (a 1 one_pos).2] at h₂ h₃
  have e : A 2 1 = -2 := tendsto_nhds_unique h₂ (stem_next.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    change _ = t ^ 2 * (stem t - (1 + 2 / t))
    field_simp; ring))
  rw [e] at h₃
  exact ⟨_, h₃.congr fun t => by rw [stem]; ring⟩

/-- The angle without its logarithm. -/
def rest (t : ℝ) : ℝ := 2 * log ((1 + √(1 + 4 * t⁻¹)) / 2)

/-- Three coefficients of the angle, with an error of the third order. -/
theorem rest_three : ∃ c, Tendsto (fun t => t ^ 3 * (rest t - (2 / t - 3 / t ^ 2))) atTop
    (𝓝 c) := by
  obtain ⟨A, hA, a⟩ := leads_angle
  have h₂ := (hA 1 one_pos).limitT 2
  have h₃ := (hA 1 one_pos).limit 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    (a 1 one_pos).1, (a 1 one_pos).2, Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at h₂ h₃
  have k := (((Tendsto.const_mul (-1) stem_next).add (stem_next.first.const_mul 2))).mul
    (stem_two.first.inv₀ one_ne_zero)
  norm_num at k
  have e : -(2 * A 2 1) = 6 := by
    refine tendsto_nhds_unique h₂ (k.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hd : HasDerivAt rest (1 / disc t - t⁻¹) t := by
      refine ((angle_deriv ht).sub (hasDerivAt_log ht.ne')).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with x hx
      simp only [Pi.sub_apply]
      rw [angle_eq hx, rest]; ring
    change _ = t ^ 2 * (t * deriv rest t - -2 / t)
    have p := stem_pos ht
    have q : disc t = t * stem t := disc_eq ht
    rw [hd.deriv, q]
    field_simp; ring
  have e' : A 2 1 = -3 := by linarith
  rw [e'] at h₃
  exact ⟨_, h₃.congr fun t => by rw [rest]; ring⟩

/-! ### The averages -/

/-- The factors `t/(t+4)`, `t/(t-s)` and `t/(t+s+4)`. -/
def fourth (t : ℝ) : ℝ := t * (t + 4)⁻¹
@[inherit_doc fourth]
def gap (s t : ℝ) : ℝ := t * (t + -s)⁻¹
@[inherit_doc fourth]
def sum (s t : ℝ) : ℝ := t * (t + (s + 4))⁻¹

/-- The derivative of the average of `1/(A C)`, multiplied by `t²`. -/
theorem first_rate (hs : 0 < s) (h : s < t) : t ^ 2 * compSecond 7 s t =
    (root s * (1 - root s))⁻¹ * ((-root s ^ 2 + (-3 * root s + 2 * root s ^ 2 + root s ^ 3) * t⁻¹ +
      (1 - 5 * root s + 5 * root s ^ 2 - root s ^ 3) * t⁻¹ ^ 2) * (fourth t * gap s t)) +
    (root s)⁻¹ * ((root s + (3 * root s - 1 - root s ^ 2) * t⁻¹ + 0 * t⁻¹ ^ 2) *
      (fourth t * gap s t) * comp 4 s t) +
    (root s)⁻¹ * ((5 * root s + (6 * root s - 1 - root s ^ 2) * t⁻¹ + 0 * t⁻¹ ^ 2) *
      (fourth t * gap s t) * comp 5 s t) +
    ((0 + 3 * t⁻¹ + 0 * t⁻¹ ^ 2) * (fourth t * gap s t) * comp 6 s t) +
    -2 * (fourth t * comp 7 s t) := by
  have ht := hs.trans h
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have hm := l.hm
  have h₀ := l.ht
  have h₄ := l.hf
  have hw := l.hw
  have hp := l.hp
  have g : t + -s = w / root s := by rw [← l.ts]; ring
  rw [← second_val hs h 7, fourth, gap, g]
  simp only [Tele.second, second7, Comb.val, Frac.val, prodVal, low, factors,
    f₀, f₁, f₂, f₆, f₇, f₈,
    Fin.isValue, Matrix.cons_val, pow_zero, pow_one, inv_one, one_mul, mul_one, add_zero]
  have o : comp 0 s t = 1 := rfl
  rw [o]
  simp only [Rows.val₂, Rows.val₁]
  push_cast
  generalize comp 4 s t = a₁
  generalize comp 5 s t = a₂
  generalize comp 6 s t = a₃
  generalize comp 7 s t = a₄
  have ew := l.ew
  generalize root s = x at *
  field_simp
  subst ew
  ring

/-- The derivative of the average of `1/(A B C)`, multiplied by `t³`. -/
theorem kite_rate (hs : 0 < s) (h : s < t) : t ^ 3 * compSecond 9 s t =
    (2 * (1 - root s) ^ 2 * root s ^ 2)⁻¹ * (fourth t * sum s t *
      (root s ^ 3 * (t * (stem t - 1) + -1 * (t * (gap s t - 1))) +
        (((root s ^ 2 - 13 * root s ^ 3 + 2 * root s ^ 4) + (-5 * root s ^ 2 - 19 * root s ^ 3 -
          3 * root s ^ 4 - root s ^ 5) * t⁻¹ + (4 * root s - 20 * root s ^ 2 + 16 * root s ^ 3 -
            20 * root s ^ 4 + 4 * root s ^ 5) * t⁻¹ ^ 2) * gap s t +
          (3 * root s ^ 3 + root s ^ 4) * stem t))) +
    ((1 - root s) ^ 2 * root s ^ 2)⁻¹ * (fourth t * sum s t * gap s t *
      ((-root s ^ 3 + (2 * root s ^ 2 - 7 * root s ^ 3 + 2 * root s ^ 4) * t⁻¹ +
        (-root s + 9 * root s ^ 2 - 12 * root s ^ 3 + 9 * root s ^ 4 - root s ^ 5) * t⁻¹ ^ 2) *
          (t * comp 4 s t) +
      (root s ^ 3 + (8 * root s ^ 2 - 8 * root s ^ 3 + 8 * root s ^ 4) * t⁻¹ +
        (-root s + 20 * root s ^ 2 - 22 * root s ^ 3 + 20 * root s ^ 4 - root s ^ 5) * t⁻¹ ^ 2) *
          (t * comp 5 s t))) +
    (3 * root s / (1 - root s) ^ 2) * (fourth t * gap s t * comp 6 s t) +
    -1 * (fourth t * sum s t * (comp 7 s t + comp 8 s t)) + -1 * (t * (t * comp 9 s t)) := by
  have ht := hs.trans h
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have hm := l.hm
  have h₀ := l.ht
  have h₄ := l.hf
  have hw := l.hw
  have hp := l.hp
  have g : t + -s = w / root s := by rw [← l.ts]; ring
  have g' : t + (s + 4) = p / root s := by rw [← l.tp]; ring
  rw [← second_val hs h 9, fourth, gap, sum, g, g']
  simp only [Tele.second, second9, Comb.val, Frac.val, prodVal, low, factors,
    f₀, f₁, f₂, f₆, f₇, f₈, f₉,
    Fin.isValue, Matrix.cons_val, pow_zero, pow_one, inv_one, one_mul, mul_one, add_zero]
  have o : comp 0 s t = 1 := rfl
  have o' : comp 1 s t = t * stem t := disc_eq ht
  rw [o, o']
  simp only [Rows.val₂, Rows.val₁]
  push_cast
  generalize comp 4 s t = a₁
  generalize comp 5 s t = a₂
  generalize comp 6 s t = a₃
  generalize comp 7 s t = a₄
  generalize comp 8 s t = a₅
  generalize comp 9 s t = a₆
  generalize stem t = r
  have ew := l.ew
  have ep := l.ep
  generalize root s = x at *
  field_simp
  subst ew ep
  ring

theorem fourth_two : Two fourth 1 (-4) := two_ratio 4
theorem gap_two (s : ℝ) : Two (gap s) 1 s := by
  have h := two_ratio (-s)
  rwa [neg_neg] at h
theorem sum_two (s : ℝ) : Two (sum s) 1 (-(s + 4)) := two_ratio (s + 4)

theorem gap_next (s : ℝ) : Two (fun t => t * (gap s t - 1)) s (s * s) := by
  refine ((gap_two s).scale s).congr ?_ (by ring) rfl
  filter_upwards [eventually_gt_atTop s] with t ht
  have : t + -s ≠ 0 := by linarith
  rw [gap]; field_simp; ring

/-- The second coefficient of the average of `1/(A C)`. -/
theorem coef_first_next (hs : 0 < s) : averageCoef 1 0 1 2 s = -phi s := by
  have k := (Expandable.average hs 1 (j := 0) (k := 1) (by norm_num)).limitT 2
  have c₀ : averageCoef 1 0 1 0 = 0 := averageCoef_low 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul, Nat.cast_ofNat, coef_first hs] at k
  have T := fourth_two.mul (gap_two s)
  have h := ((((((two_poly (-root s ^ 2) (-3 * root s + 2 * root s ^ 2 + root s ^ 3)
    (1 - 5 * root s + 5 * root s ^ 2 - root s ^ 3)).mul T).scale (root s * (1 - root s))⁻¹).add
    ((((two_poly (root s) (3 * root s - 1 - root s ^ 2) 0).mul T).mul
      (two_of leads_one hs)).scale (root s)⁻¹)).add
    ((((two_poly (5 * root s) (6 * root s - 1 - root s ^ 2) 0).mul T).mul
      (two_of (leads_zero 0 (j := 0) (k := 2) (by norm_num)) hs)).scale (root s)⁻¹)).add
    (((two_poly 0 3 0).mul T).mul (two_of leads_right hs))).add
        ((fourth_two.mul (two_of leads_first hs)).scale (-2))
  have k' : Two (fun t => t ^ 2 * compSecond 7 s t) (-phi s) (-(2 * averageCoef 1 0 1 2 s)) := by
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ := hs.trans ht
    have e : deriv (average 1 0 1 s) t = compSecond 7 s t :=
      (comp_second hs ht₀ ht.ne 7).deriv
    rw [e]; field_simp
  have m := h.congr (g := fun t => t ^ 2 * compSecond 7 s t) (by
    filter_upwards [eventually_gt_atTop s] with t ht using first_rate hs ht) (c := -phi s) (by
      rw [phi_root hs]
      have h₀ := (root_pos hs).ne'
      have h₁ := (sub_pos.mpr (root_lt hs)).ne'
      field_simp; ring) rfl
  have u := k'.unique m
  have h₀ := (root_pos hs).ne'
  have h₁ := (sub_pos.mpr (root_lt hs)).ne'
  have e₀ := eq_root hs
  rw [phi_root hs] at u ⊢
  generalize root s = x at *
  have v : averageCoef 1 0 1 2 s = -(1 / 2) * -(2 * averageCoef 1 0 1 2 s) := by ring
  rw [v, u, e₀]
  field_simp; ring

theorem coef_kite (hs : 0 < s) : averageCoef 1 1 1 2 s = phi s :=
  (averageCoef_lead hs 1 1 1).trans (averages.first s 1 hs one_pos)

/-- The third coefficient of the average of `1/(A B C)`. -/
def kiteNext (s : ℝ) : ℝ := -(root s * (root s + 5)) / (2 * (1 - root s))

/-- The average of `1/(A B C)`, multiplied by `t²`. -/
theorem kite_leads : Leads (fun s t => t * (t * average 1 1 1 s t)) phi
    (averageCoef 1 1 1 3) :=
  ⟨_, fun _ hs => ((Expandable.average hs 1 (j := 1) (k := 1) (by norm_num)).shift fun s => by
    rw [averageCoef_low 1 (by norm_num)]; rfl).shift fun s => by
      rw [averageCoef_low 1 (by norm_num)]; rfl, fun _ hs => ⟨coef_kite hs, rfl⟩⟩

theorem coef_kite_next (hs : 0 < s) : averageCoef 1 1 1 3 s = kiteNext s := by
  have k := (Expandable.average hs 1 (j := 1) (k := 1) (by norm_num)).limitT 3
  have c₀ : averageCoef 1 1 1 0 = 0 := averageCoef_low 1 (by norm_num)
  have c₁ : averageCoef 1 1 1 1 = 0 := averageCoef_low 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul, Nat.cast_ofNat, coef_kite hs, c₁,
    Pi.zero_apply, zero_div] at k
  have T := fourth_two.mul (gap_two s)
  have P := fourth_two.mul (sum_two s)
  have h := (((((P.mul (((stem_next.add ((gap_next s).scale (-1))).scale (root s ^ 3)).add
    (((two_poly (root s ^ 2 - 13 * root s ^ 3 + 2 * root s ^ 4) (-5 * root s ^ 2 - 19 * root s ^ 3 -
          3 * root s ^ 4 - root s ^ 5) (4 * root s - 20 * root s ^ 2 + 16 * root s ^ 3 -
            20 * root s ^ 4 + 4 * root s ^ 5)).mul (gap_two s)).add
      (stem_two.scale (3 * root s ^ 3 + root s ^ 4))))).scale
        (2 * (1 - root s) ^ 2 * root s ^ 2)⁻¹).add
    (((P.mul (gap_two s)).mul
      (((two_poly (-root s ^ 3) (2 * root s ^ 2 - 7 * root s ^ 3 + 2 * root s ^ 4)
        (-root s + 9 * root s ^ 2 - 12 * root s ^ 3 + 9 * root s ^ 4 - root s ^ 5)).mul
          (two_of leads_one_shift hs)).add
      ((two_poly (root s ^ 3) (8 * root s ^ 2 - 8 * root s ^ 3 + 8 * root s ^ 4)
        (-root s + 20 * root s ^ 2 - 22 * root s ^ 3 + 20 * root s ^ 4 - root s ^ 5)).mul
          (two_of Ends.leads_two_shift hs)))).scale ((1 - root s) ^ 2 * root s ^ 2)⁻¹)).add
    ((T.mul (two_of leads_right hs)).scale (3 * root s / (1 - root s) ^ 2))).add
    ((P.mul ((two_of leads_first hs).add
      (two_of (leads_zero 0 (j := 1) (k := 1) (by norm_num)) hs))).scale (-1))).add
        ((two_of kite_leads hs).scale (-1))
  have k' : Two (fun t => t ^ 3 * compSecond 9 s t) (-(2 * phi s))
      (-(3 * averageCoef 1 1 1 3 s)) := by
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ := hs.trans ht
    have e : deriv (average 1 1 1 s) t = compSecond 9 s t :=
      (comp_second hs ht₀ ht.ne 9).deriv
    rw [e]; field_simp
  have h₀ := (root_pos hs).ne'
  have h₁ := (sub_pos.mpr (root_lt hs)).ne'
  have e₀ := eq_root hs
  have m := h.congr (g := fun t => t ^ 3 * compSecond 9 s t) (by
    filter_upwards [eventually_gt_atTop s] with t ht using kite_rate hs ht) (c := -(2 * phi s)) (by
      rw [phi_root hs]
      generalize root s = x at *
      rw [e₀]
      field_simp; ring) rfl
  have u := k'.unique m
  rw [phi_root hs] at u
  rw [kiteNext]
  generalize root s = x at *
  generalize averageCoef 1 1 1 3 s = b at *
  rw [e₀] at u
  field_simp at u ⊢
  refine mul_left_cancel₀ (mul_ne_zero h₀ h₁) ?_
  linear_combination (-1 / 2) * u

end Pair
end
end QED.ChainPilot.Twin.Space
end
