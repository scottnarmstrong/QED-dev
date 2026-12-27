/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayNear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The massless parts and the leading terms of the four graphs

The massless part of every graph is a combination of `X² + k²`, `X Y + k.l` and `Y² + l²` with
coefficients which depend on the two momenta only, where `X = 2 i k.n` and `Y = 2 i l.n`; so it
averages to zero. The leading terms for a large second momentum are elementary functions of `k²`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section
open RotMean AverageMean

variable {s t : ℝ} {z : ℂ}

/-! ### Exchange of the two momenta -/

/-- Exchange of the letters. -/
def swapL : Fin 5 → Fin 5 := ![1, 0, 2, 4, 3]

/-- A term with the two momenta exchanged. -/
def flipT (T : Term) : Term := ⟨T.j, T.i, T.k, T.rows.map fun r => (r.1, r.2.map swapL)⟩

theorem mono_swap (l : List (Fin 5)) (x : Letters) :
    mono (l.map swapL) x = mono l (RotMean.flip x) := by
  induction l with
  | nil => rfl
  | cons i l h =>
    rw [List.map_cons, mono_cons, mono_cons, h]
    congr 1
    fin_cases i <;> rfl

theorem weight_swap (l : List (Fin 5)) : weight (l.map swapL) = weight l := by
  induction l with
  | nil => rfl
  | cons i l h =>
    simp only [weight, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    congr 1
    fin_cases i <;> rfl

theorem fam_flip (T : Term) (μ : ℂ) (x : Letters) :
    fam 0 (flipT T) μ 1 x = fam 0 T μ 1 (RotMean.flip x) := by
  have hb : bottom 0 (flipT T) μ 1 x = bottom 0 T μ 1 (RotMean.flip x) := by
    simp only [bottom, lineA', lineB', lineC', flipT, RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
  rw [fam, fam, hb]
  congr 1
  simp only [top, flipT, List.map_map, Function.comp_def, one_pow, mul_one]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [mono_swap, massPow, massPow, weight_swap, Nat.add_comm T.j T.i]

theorem Avg_flip (G : List Term) (μ : ℂ) (s t : ℝ) :
    Avg (plain (G.map flipT)) μ 1 s t = Avg (plain G) μ 1 t s := by
  rw [Avg, Avg, mean_flip]
  refine mean_congr fun w => ?_
  have e (x : Letters) : RotMean.flip (RotMean.flip x) = x := by
    ext n
    fin_cases n <;> rfl
  simp only [Fam, plain, List.map_map, Function.comp_def, fam_flip, e]

theorem level_here (G : List Term) (s t : ℝ) : level G s t = (Avg (plain G) 1 1 s t).re := by
  rw [level, Avg]
  congr 2
  exact (funext (Fam_one G)).symm

theorem level_there (G : List Term) (s t : ℝ) :
    level G t s = (Avg (plain (G.map flipT)) 1 1 s t).re := by
  rw [Avg_flip, level_here]

/-! ### Vanishing leading terms -/

/-- Every monomial has a positive power of the scale. -/
def Vanish (L : List (ℕ × Term)) : Prop := ∀ q ∈ L, ∀ r ∈ q.2.rows, scalePow q.1 q.2 r.2 ≠ 0

instance (L : List (ℕ × Term)) : Decidable (Vanish L) := by unfold Vanish; infer_instance

theorem Avg_vanish {L : List (ℕ × Term)} (h : Vanish L) (μ : ℂ) (s t : ℝ) : Avg L μ 0 s t = 0 := by
  have h₀ (x : Letters) : Fam L μ 0 x = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    rw [fam, top, List.sum_eq_zero, zero_div]
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    rw [zero_pow (h q hq r hr)]
    ring
  rw [Avg, funext h₀, mean_const]

/-! ### Massless parts -/

/-- A quadratic polynomial over a power of a linear function. -/
def ratio (α β γ δ z : ℂ) (k : ℕ) (c : ℂ) : ℂ := (α + β * c + γ * c ^ 2) * ((δ + z * c) ^ k)⁻¹

theorem ratio_inner (α β γ δ z : ℂ) (k : ℕ) (h : ∀ w, δ + z * point s t w 2 ≠ 0) :
    Inner s t (ratio α β γ δ z k) (fun c => (β + γ * (2 * c)) * ((δ + z * c) ^ k)⁻¹ +
      (α + β * c + γ * c ^ 2) * (-(k * (δ + z * c) ^ (k - 1) * z) / ((δ + z * c) ^ k) ^ 2)) := by
  have c₂ := point_cont s t 2
  have n (a : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => a := continuous_const
  have cd := (n δ).add ((n z).mul c₂)
  constructor
  · intro w
    have h₁ := ((hasDerivAt_id' (point s t w 2)).const_mul z).const_add δ
    have h₂ := (h₁.fun_pow k).fun_inv (pow_ne_zero k (h w))
    have h₃ := (((hasDerivAt_id' (point s t w 2)).const_mul β).const_add α).fun_add
      (((hasDerivAt_id' (point s t w 2)).fun_pow 2).const_mul γ)
    refine (h₃.fun_mul h₂).congr_deriv ?_
    push_cast
    ring
  · exact (((n β).add ((n γ).mul ((n 2).mul c₂))).mul ((cd.pow k).inv₀ fun w =>
      pow_ne_zero k (h w))).add ((((n α).add ((n β).mul c₂)).add ((n γ).mul (c₂.pow 2))).mul
        (((((n _).mul (cd.pow _)).mul (n z)).neg).div ((cd.pow k).pow 2) fun w =>
          pow_ne_zero 2 (pow_ne_zero k (h w))))

/-- Combinations of the three vanishing averages. -/
theorem still_of (hs : 0 < s) (ht : 0 < t) {F : Letters → ℂ} {g₁ g₂ g₃ h₁ h₂ h₃ : ℂ → ℂ}
    (i₁ : Inner s t g₁ h₁) (i₂ : Inner s t g₂ h₂) (i₃ : Inner s t g₃ h₃)
    (h : ∀ w, F (point s t w) = (point s t w 3 ^ 2 + point s t w 0) * g₁ (point s t w 2) +
      ((point s t w 3 * point s t w 4 + point s t w 2 / 2) * g₂ (point s t w 2) +
        (point s t w 4 ^ 2 + point s t w 1) * g₃ (point s t w 2))) : mean F s t = 0 := by
  have p (i : Fin 5) := point_cont s t i
  have n (a : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => a := continuous_const
  rw [mean_congr (G := fun x => (x 3 ^ 2 + x 0) * g₁ (x 2) + ((x 3 * x 4 + x 2 / 2) * g₂ (x 2) +
      (x 4 ^ 2 + x 1) * g₃ (x 2))) h,
    mean_add (F := fun x => (x 3 ^ 2 + x 0) * g₁ (x 2))
      ((((p 3).pow 2).add (p 0)).mul i₁.cont₀)
      (((((p 3).mul (p 4)).add ((p 2).div_const 2)).mul i₂.cont₀).add
        ((((p 4).pow 2).add (p 1)).mul i₃.cont₀)),
    mean_add (F := fun x => (x 3 * x 4 + x 2 / 2) * g₂ (x 2))
      ((((p 3).mul (p 4)).add ((p 2).div_const 2)).mul i₂.cont₀)
      ((((p 4).pow 2).add (p 1)).mul i₃.cont₀),
    spin_first hs i₁, spin_mixed hs i₂, spin_second ht i₃]
  ring

theorem scaled_ne (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (hz : z = 0 ∨ z = 1) (w : ℝ × ℝ × ℝ) :
    ((t : ℂ) + z ^ 2 * s) + z * point s t w 2 ≠ 0 := by
  rcases hz with rfl | rfl
  · simpa using ht.ne'
  · have := whole_ne hs ht h w
    rw [whole, point_zero, point_one] at this
    intro e
    refine this ?_
    linear_combination e

/-- The ladder graph. -/
theorem still_ladder (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (hz : z = 0 ∨ z = 1) :
    Still (plain ladderTerms) z s t := by
  have hD := scaled_ne hs ht h hz
  have r (α β γ : ℂ) := ratio_inner α β γ ((t : ℂ) + z ^ 2 * s) z 2 hD
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine still_of hs ht (r (-(2 / 3) * t / s ^ 2) 0 0) (r 0 (2 / 3 / s ^ 2) 0)
    (r (-(2 / 3) / s) 0 0) fun w => ?_
  have hw := hD w
  have e : point s t w 1 + z * point s t w 2 + z ^ 2 * point s t w 0 =
      ((t : ℂ) + z ^ 2 * s) + z * point s t w 2 := by rw [point_zero, point_one]; ring
  simp only [Fam, plain, ladderTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC', ratio,
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, mul_zero, add_zero, e]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

/-- The corner graph. -/
theorem still_corner (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (hz : z = 0 ∨ z = 1) :
    Still (plain cornerTerms) z s t := by
  have hD := scaled_ne hs ht h hz
  have r (α β γ : ℂ) := ratio_inner α β γ ((t : ℂ) + z ^ 2 * s) z 1 hD
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine still_of hs ht (r 0 (-(2 / 3) * z / (s ^ 2 * t)) 0)
    (r (2 / 3 * (z * s) / (s ^ 2 * t)) (-(2 / 3) / (s ^ 2 * t)) 0)
    (r (2 / 3 * s / (s ^ 2 * t)) 0 0) fun w => ?_
  have hw := hD w
  have e : point s t w 1 + z * point s t w 2 + z ^ 2 * point s t w 0 =
      ((t : ℂ) + z ^ 2 * s) + z * point s t w 2 := by rw [point_zero, point_one]; ring
  simp only [Fam, plain, cornerTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC', ratio,
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, mul_zero, add_zero, e]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

/-- The crossed graph. -/
theorem still_cross (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : Still (plain crossTerms) 1 s t := by
  have hD := scaled_ne hs ht h (z := 1) (.inr rfl)
  have r (α β γ : ℂ) := ratio_inner α β γ ((t : ℂ) + 1 ^ 2 * s) 1 2 hD
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine still_of hs ht (r 0 (-(2 / 3) / (s * t)) 0) (r 0 (-(4 / 3) / (s * t)) 0)
    (r 0 (-(2 / 3) / (s * t)) 0) fun w => ?_
  have hw := hD w
  have e : point s t w 1 + 1 * point s t w 2 + 1 ^ 2 * point s t w 0 =
      ((t : ℂ) + 1 ^ 2 * s) + 1 * point s t w 2 := by rw [point_zero, point_one]; ring
  simp only [Fam, plain, crossTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC', ratio,
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, mul_zero, add_zero, e]
  rw [point_zero, point_one]
  norm_num
  norm_num at hw
  field_simp
  ring

/-- The self-energy graph. -/
theorem still_self (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : Still (plain selfTerms) 1 s t := by
  have hD := scaled_ne hs ht h (z := 1) (.inr rfl)
  have r (α β γ : ℂ) := ratio_inner α β γ ((t : ℂ) + 1 ^ 2 * s) 1 1 hD
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine still_of hs ht (r (2 / 3 * s / s ^ 3) (2 / 3 / s ^ 3) 0) (r (-(2 / 3) * s / s ^ 3) 0 0)
    (r 0 0 0) fun w => ?_
  have hw := hD w
  have e : point s t w 1 + 1 * point s t w 2 + 1 ^ 2 * point s t w 0 =
      ((t : ℂ) + 1 ^ 2 * s) + 1 * point s t w 2 := by rw [point_zero, point_one]; ring
  simp only [Fam, plain, selfTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC', ratio,
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, mul_zero, add_zero, e]
  rw [point_zero, point_one]
  norm_num
  norm_num at hw
  field_simp
  ring

/-- The self-energy graph for a large second momentum. The part which is odd in the second
momentum is multiplied by `(t - C) / t`. -/
def selfFar : List (ℕ × Term) := [(0, selfEven), (1, selfOver), (0, ⟨2, 0, 2, [(1/3, [0, 4]),
  (-1/3, [1, 3]), (2/3, [1]), (-1/6, [2, 3]), (1/6, [2, 4]), (1/3, [2]), (1/6, [3, 4]),
  (1/6, [4, 4])]⟩)]

theorem still_selfFar (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (hz : z = 0 ∨ z = 1) :
    Still selfFar z s t := by
  have hD := scaled_ne hs ht h hz
  have r (α β γ : ℂ) := ratio_inner α β γ ((t : ℂ) + z ^ 2 * s) z 1 hD
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine still_of hs ht (r (2 / 3 * s / s ^ 3) (-(2 / 3) * (z * s) / (s ^ 3 * t))
      (-(2 / 3) / (s ^ 3 * t)))
    (r (2 / 3 * s * (z * s) / (s ^ 3 * t)) (2 / 3 * s / (s ^ 3 * t)) 0) (r 0 0 0) fun w => ?_
  have hw := hD w
  have e : point s t w 1 + z * point s t w 2 + z ^ 2 * point s t w 0 =
      ((t : ℂ) + z ^ 2 * s) + z * point s t w 2 := by rw [point_zero, point_one]; ring
  simp only [Fam, selfFar, selfEven, selfOver, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB',
    lineC', ratio, List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul,
    mul_zero, add_zero, e]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

/-! ### Averages of the powers of the first line -/

/-- The inverse of the first line as a continuous function of the letter `2 i k.n`. -/
def invA (s : ℝ) (z : ℂ) : ℂ := ((s : ℂ) - z) * (((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ))⁻¹

theorem invA_cont (hs : 0 < s) : Continuous (invA s) := by
  refine (continuous_const.sub continuous_id).mul (Continuous.inv₀ (by fun_prop) fun z => ?_)
  exact Complex.ofReal_ne_zero.2 (by positivity)

theorem invA_eq (hs : 0 < s) (w : ℝ × ℝ × ℝ) :
    invA s (point s t w 3) = (lineA (point s t w))⁻¹ := by
  have hA := lineA_ne hs t w
  have h3 : point s t w 3 = ((2 * (√s * cos w.1) : ℝ) : ℂ) * Complex.I := by
    simp only [point, Fin.isValue, Matrix.cons_val]; push_cast; ring
  set y := 2 * (√s * cos w.1)
  have hn : ‖point s t w 3‖ ^ 2 = y ^ 2 := by
    rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp : ((s ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [invA, hn]
  rw [lineA, point_zero, h3] at hA ⊢
  rw [← div_eq_mul_inv, eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff]
  · push_cast
    linear_combination (y : ℂ) ^ 2 * (-Complex.I_sq)
  · intro h
    have := congrArg Complex.re h
    simp at this
    exact hs.ne' this

/-- The averages of the inverse powers of the first line. -/
def pole (n : ℕ) (s t : ℝ) : ℂ := mean (fun x => (lineA x)⁻¹ ^ n) s t

theorem pole_cont (hs : 0 < s) (n : ℕ) : Continuous fun w => (lineA (point s t w))⁻¹ ^ n :=
  ((lineA_cont s t).inv₀ (lineA_ne hs t)).pow n

theorem pole_zero (s t : ℝ) : pole 0 s t = 1 := by simp only [pole, pow_zero, mean_one]

theorem pole_one (hs : 0 < s) (ht : 0 < t) : (pole 1 s t).re = phi s := by
  rw [← averages.first s t hs ht, average, pole]
  congr 2
  ext x
  simp [power]

theorem pole_combo (hs : 0 < s) (a b c d : ℂ) :
    mean (fun x => a * (lineA x)⁻¹ ^ 0 + (b * (lineA x)⁻¹ ^ 1 + (c * (lineA x)⁻¹ ^ 2 +
      d * (lineA x)⁻¹ ^ 3))) s t = a + b * pole 1 s t + c * pole 2 s t + d * pole 3 s t := by
  have p (n : ℕ) (a : ℂ) : Continuous fun w => a * (lineA (point s t w))⁻¹ ^ n :=
    continuous_const.mul (pole_cont hs n)
  rw [mean_add (F := fun x => a * (lineA x)⁻¹ ^ 0) (p 0 a) ((p 1 b).add ((p 2 c).add (p 3 d))),
    mean_add (F := fun x => b * (lineA x)⁻¹ ^ 1) (p 1 b) ((p 2 c).add (p 3 d)),
    mean_add (F := fun x => c * (lineA x)⁻¹ ^ 2) (p 2 c) (p 3 d),
    mean_mul, mean_mul, mean_mul, mean_mul]
  change a * pole 0 s t + _ = _
  rw [pole_zero]
  simp only [pole]
  ring

theorem pole_two (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : (pole 2 s t).re = phi₂ s := by
  have h₁ := rotations 1 1 0 0 s t hs ht h
  have e := pole_combo (t := t) hs 2 (-s) (-(s ^ 2 + 4 * s)) 0
  rw [mean_congr (G := rot 1 1 0 0) fun w => ?_, h₁] at e
  · have e' := congrArg Complex.re e
    have c : -((s : ℂ) ^ 2 + 4 * s) = ((-(s ^ 2 + 4 * s) : ℝ) : ℂ) := by push_cast; ring
    rw [c, ← Complex.ofReal_neg, zero_mul, add_zero, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, pole_one hs ht, Complex.zero_re,
      Complex.re_ofNat] at e'
    have hd := disc_pos hs
    have hd₂ : disc s ^ 2 = s ^ 2 + 4 * s := sq_sqrt (by positivity)
    have hq : s ^ 2 + 4 * s ≠ 0 := by positivity
    refine mul_left_cancel₀ hq ?_
    have k : (s ^ 2 + 4 * s) * phi₂ s = 2 - s * phi s := by
      rw [← hd₂, phi₂, phi]
      field_simp
      ring
    rw [k]
    linarith
  · have hA := lineA_ne hs t w
    have h3 : point s t w 3 = lineA (point s t w) - s := by rw [lineA, point_zero]; ring
    simp only [rot, power, Fin.isValue, Matrix.cons_val, zpow_neg, neg_zero, zpow_zero, zpow_one,
      Int.cast_zero, Int.cast_one, h3, point_zero]
    norm_num
    field_simp
    ring

theorem pole_three (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : (pole 3 s t).re = phi₃ s := by
  have h₁ := rotations 1 2 0 0 s t hs ht h
  have e := pole_combo (t := t) hs 0 1 s (-(2 * (s ^ 2 + 4 * s)))
  rw [mean_congr (G := rot 1 2 0 0) fun w => ?_, h₁] at e
  · have e' := congrArg Complex.re e
    have c : -(2 * ((s : ℂ) ^ 2 + 4 * s)) = ((-(2 * (s ^ 2 + 4 * s)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [c, zero_add, one_mul, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, pole_one hs ht, pole_two hs ht h,
      Complex.zero_re] at e'
    have hd := disc_pos hs
    have hd₂ : disc s ^ 2 = s ^ 2 + 4 * s := sq_sqrt (by positivity)
    have hq : 2 * (s ^ 2 + 4 * s) ≠ 0 := by positivity
    refine mul_left_cancel₀ hq ?_
    have k : 2 * (s ^ 2 + 4 * s) * phi₃ s = phi s + s * phi₂ s := by
      rw [← hd₂, phi₃, phi₂, phi]
      field_simp
      ring
    rw [k]
    linarith
  · have hA := lineA_ne hs t w
    have h3 : point s t w 3 = lineA (point s t w) - s := by rw [lineA, point_zero]; ring
    simp only [rot, power, Fin.isValue, Matrix.cons_val, zpow_neg, neg_zero, zpow_zero,
      Int.cast_zero, h3, point_zero]
    norm_num
    field_simp
    ring

/-! ### Leading terms -/

/-- A function whose average over the second momentum is elementary. -/
theorem lead_of (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) {F : Letters → ℂ} {p₁ p₂ p₃ : ℂ → ℂ}
    (h₁ : Continuous p₁) (h₂ : Continuous p₂) (h₃ : Continuous p₃) {a b c d : ℝ}
    (hF : ∀ w, F (point s t w) = (point s t w 2 ^ 2 - point s t w 0 * point s t w 1) *
        p₁ (point s t w 3) + ((point s t w 2 * point s t w 4 - point s t w 1 * point s t w 3 / 2) *
        p₂ (point s t w 3) + ((point s t w 4 ^ 2 + point s t w 1) * p₃ (point s t w 3) +
      ((a : ℂ) * (lineA (point s t w))⁻¹ ^ 0 + ((b : ℂ) * (lineA (point s t w))⁻¹ ^ 1 +
        ((c : ℂ) * (lineA (point s t w))⁻¹ ^ 2 + (d : ℂ) * (lineA (point s t w))⁻¹ ^ 3)))))) :
    (mean F s t).re = a + b * phi s + c * phi₂ s + d * phi₃ s := by
  have p (i : Fin 5) := point_cont s t i
  have q (n : ℕ) (a : ℂ) : Continuous fun w => a * (lineA (point s t w))⁻¹ ^ n :=
    continuous_const.mul (pole_cont hs n)
  have k₁ := (((p 2).pow 2).sub ((p 0).mul (p 1))).mul (h₁.comp (p 3))
  have k₂ := (((p 2).mul (p 4)).sub (((p 1).mul (p 3)).div_const 2)).mul (h₂.comp (p 3))
  have k₃ := (((p 4).pow 2).add (p 1)).mul (h₃.comp (p 3))
  have k₄ := (q 0 a).add ((q 1 b).add ((q 2 c).add (q 3 d)))
  rw [mean_congr (G := fun x => (x 2 ^ 2 - x 0 * x 1) * p₁ (x 3) +
      ((x 2 * x 4 - x 1 * x 3 / 2) * p₂ (x 3) + ((x 4 ^ 2 + x 1) * p₃ (x 3) +
        ((a : ℂ) * (lineA x)⁻¹ ^ 0 + ((b : ℂ) * (lineA x)⁻¹ ^ 1 +
          ((c : ℂ) * (lineA x)⁻¹ ^ 2 + (d : ℂ) * (lineA x)⁻¹ ^ 3)))))) hF,
    mean_add (F := fun x => (x 2 ^ 2 - x 0 * x 1) * p₁ (x 3)) k₁ (k₂.add (k₃.add k₄)),
    mean_add (F := fun x => (x 2 * x 4 - x 1 * x 3 / 2) * p₂ (x 3)) k₂ (k₃.add k₄),
    mean_add (F := fun x => (x 4 ^ 2 + x 1) * p₃ (x 3)) k₃ k₄,
    second_inner_sq hs ht h₁, second_inner_side hs ht h₂, second_side_sq ht h₃, pole_combo hs]
  simp only [zero_add, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [pole_one hs ht, pole_two hs ht h, pole_three hs ht h]

/-- The leading term of the ladder graph, and of the corner graph. -/
def leadL (s : ℝ) : ℝ := -(1 / 3) + (4 * s + 3) / 6 * phi s + -(s * (2 * s + 5) / 6) * phi₂ s
/-- The leading term of the self-energy graph. -/
def leadS (s : ℝ) : ℝ := 1 / 3 + -(2 * s / 3) * phi s + s * (s - 5) / 3 * phi₂ s +
  s * (2 * s + 5) * phi₃ s

theorem lead_ladder (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    (Avg (plain ladderTerms) 1 0 s t).re = leadL s / t := by
  have c := invA_cont hs
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := lead_of (F := Fam (plain ladderTerms) 1 0) hs ht h
    (p₁ := fun z => 1 / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (p₂ := fun z => (2 * z + 5) / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (p₃ := fun z => -2 * (s - 2) / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (a := -(1 / 3) / t) (b := (4 * s + 3) / 6 / t) (c := -(s * (2 * s + 5) / 6) / t) (d := 0)
    (by fun_prop) (by fun_prop) (by fun_prop) fun w => ?_
  · rw [Avg, h, leadL]; ring
  have hA := lineA_ne hs t w
  simp only [invA_eq hs]
  have h3 : point s t w 3 = lineA (point s t w) - s := by rw [lineA, point_zero]; ring
  simp only [Fam, plain, ladderTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC',
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, add_zero, h3]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

theorem lead_corner (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    (Avg (plain cornerTerms) 1 0 s t).re = leadL s / t := by
  have c := invA_cont hs
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := lead_of (F := Fam (plain cornerTerms) 1 0) hs ht h
    (p₁ := fun z => -1 / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (p₂ := fun z => -(2 * z - 1) / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (p₃ := fun z => 2 * s / (3 * (t : ℂ) ^ 2) * invA s z ^ 2)
    (a := -(1 / 3) / t) (b := (4 * s + 3) / 6 / t) (c := -(s * (2 * s + 5) / 6) / t) (d := 0)
    (by fun_prop) (by fun_prop) (by fun_prop) fun w => ?_
  · rw [Avg, h, leadL]; ring
  have hA := lineA_ne hs t w
  simp only [invA_eq hs]
  have h3 : point s t w 3 = lineA (point s t w) - s := by rw [lineA, point_zero]; ring
  simp only [Fam, plain, cornerTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB', lineC',
    List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul, add_zero, h3]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

theorem lead_self (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    (Avg selfFar 1 0 s t).re = leadS s / t := by
  have c := invA_cont hs
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := lead_of (F := Fam selfFar 1 0) hs ht h
    (p₁ := fun z => -(2 * z ^ 2 - 4 * z + s) / (3 * (t : ℂ) ^ 2) * invA s z ^ 3)
    (p₂ := fun z => (s + z - 4 * z ^ 2 + 4 * z * s + 11 * z - 9 * s) / (6 * (t : ℂ) ^ 2) *
      invA s z ^ 3)
    (p₃ := fun z => (s + z + 4 * z * s + 3 * z - 7 * s) / (6 * (t : ℂ) ^ 2) * invA s z ^ 3)
    (a := 1 / 3 / t) (b := -(2 * s / 3) / t) (c := s * (s - 5) / 3 / t)
    (d := s * (2 * s + 5) / t)
    (by fun_prop) (by fun_prop) (by fun_prop) fun w => ?_
  · rw [Avg, h, leadS]; ring
  have hA := lineA_ne hs t w
  simp only [invA_eq hs]
  have h3 : point s t w 3 = lineA (point s t w) - s := by rw [lineA, point_zero]; ring
  simp only [Fam, selfFar, selfEven, selfOver, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, fam, top, bottom, massPow, scalePow, weight, large, mono, lineA', lineB',
    lineC', List.prod_cons, List.prod_nil, Fin.isValue, Matrix.cons_val, zero_mul,
    add_zero, h3]
  rw [point_zero, point_one]
  norm_num
  field_simp
  ring

/-- The self-energy graph in the form for a large second momentum. -/
theorem self_far (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    Avg (plain selfTerms) 1 1 s t = Avg selfFar 1 1 s t := by
  have c := invA_cont hs
  have p (i : Fin 5) := point_cont s t i
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let p₁ : ℂ → ℂ := fun z => (s / 3 + 2 / 3 * z ^ 2 - 4 / 3 * z) / t * invA s z ^ 3
  let p₂ : ℂ → ℂ := fun z => (-(2 / 3) * (s * z) + 7 / 6 * s - z / 2) / t * invA s z ^ 3
  have c₁ : Continuous p₁ := by fun_prop
  have c₂ : Continuous p₂ := by fun_prop
  have hS (w : ℝ × ℝ × ℝ) : Sound 1 1 (point s t w) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [lineA', lineA] using lineA_ne hs t w
    · simpa [lineB', lineB] using lineB_ne ht s w
    · have := lineC_ne hs ht h w
      rw [lineC] at this
      intro e
      refine this ?_
      rw [lineC'] at e
      linear_combination e
    · rw [point_one]; exact t0
  have cf := Fam_cont selfFar hS
  have k₁ := (p 2).mul (c₁.comp (p 3))
  have k₂ := (p 4).mul (c₂.comp (p 3))
  have e : Avg (plain selfTerms) 1 1 s t = mean (fun x => Fam selfFar 1 1 x +
      (x 2 * p₁ (x 3) + x 4 * p₂ (x 3))) s t := by
    refine mean_congr fun w => ?_
    have hA := lineA_ne hs t w
    have hC := lineC_ne hs ht h w
    simp only [p₁, p₂, invA_eq hs]
    have eA : point s t w 0 + point s t w 3 = lineA (point s t w) := by rw [lineA]
    have eC : point s t w 1 + point s t w 2 + point s t w 0 + point s t w 4 + point s t w 3 =
        lineC (point s t w) := by
      rw [lineC]; ring
    have h2 : point s t w 2 = lineC (point s t w) - s - t - point s t w 3 - point s t w 4 := by
      rw [lineC, point_zero, point_one]; ring
    simp only [Fam, plain, selfTerms, selfFar, selfEven, selfOver, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, fam, top, bottom, massPow, scalePow, weight, large, mono,
      lineA', lineB', lineC', List.prod_cons, List.prod_nil, Fin.isValue,
      add_zero, eA, eC, one_pow, one_mul, mul_one, pow_zero, pow_one]
    rw [point_zero, point_one]
    generalize point s t w 3 = X at *
    generalize point s t w 4 = Y at *
    generalize lineA (point s t w) = A at *
    rw [h2]
    generalize lineC (point s t w) = C at *
    field_simp
    push_cast
    ring
  rw [e, mean_add cf (k₁.add k₂), mean_add (F := fun x => x 2 * p₁ (x 3)) k₁ k₂,
    second_inner hs ht c₁, second_side ht c₂, add_zero, add_zero]
  rfl

end
end QED.ChainPilot.Twin.Space.Decay
end
