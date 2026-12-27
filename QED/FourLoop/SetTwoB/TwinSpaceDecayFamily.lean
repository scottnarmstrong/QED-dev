/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The integrands as functions of the electron mass and of the scale of the second momentum

Every monomial of a numerator receives the power of the electron mass `μ` which makes the
integrand homogeneous, and the power of `z` which results if the second momentum is divided by `z`
and the integrand by `z²`. At `μ = z = 1` one has the original integrand. The signs of `μ` and
`z` are the reflections of the fixed direction and of the second momentum.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section

/-- Twice the degree of a monomial in the momenta, with the last two letters counted once. -/
def weight (l : List (Fin 5)) : ℕ := (l.map ![2, 2, 2, 1, 1]).sum
/-- The degree in the second momentum. -/
def large (l : List (Fin 5)) : ℕ := (l.map ![0, 2, 1, 0, 1]).sum
/-- The degree in the first momentum. -/
def small (l : List (Fin 5)) : ℕ := (l.map ![2, 0, 1, 1, 0]).sum
/-- The number of letters bounded with a factor two. -/
def twos (l : List (Fin 5)) : ℕ := (l.map ![0, 0, 1, 1, 1]).sum

/-- The power of the mass. An additional factor `t⁻ᵖ` is allowed. -/
def massPow (p : ℕ) (T : Term) (l : List (Fin 5)) : ℕ := 2 * (T.i + T.j + T.k + p) - 4 - weight l
/-- The power of the scale. -/
def scalePow (p : ℕ) (T : Term) (l : List (Fin 5)) : ℕ := 2 * (T.j + T.k + p) - 2 - large l

/-- The first line with mass `μ`. -/
def lineA' (μ : ℂ) (x : Letters) : ℂ := x 0 + μ * x 3
/-- The second line with mass `μ` at scale `z`. -/
def lineB' (μ z : ℂ) (x : Letters) : ℂ := x 1 + z * μ * x 4
/-- The common line with mass `μ` at scale `z`. -/
def lineC' (μ z : ℂ) (x : Letters) : ℂ :=
  x 1 + z * x 2 + z ^ 2 * x 0 + z * μ * x 4 + z ^ 2 * μ * x 3

/-- The numerator with mass and scale. -/
def top (p : ℕ) (T : Term) (μ z : ℂ) (x : Letters) : ℂ :=
  (T.rows.map fun r => (r.1 : ℂ) * (μ ^ massPow p T r.2 * z ^ scalePow p T r.2 * mono r.2 x)).sum

/-- The denominator with mass and scale. -/
def bottom (p : ℕ) (T : Term) (μ z : ℂ) (x : Letters) : ℂ :=
  lineA' μ x ^ T.i * lineB' μ z x ^ T.j * lineC' μ z x ^ T.k * x 1 ^ p

/-- One term with mass and scale. -/
def fam (p : ℕ) (T : Term) (μ z : ℂ) (x : Letters) : ℂ := top p T μ z x / bottom p T μ z x

/-- A sum of terms with mass and scale. -/
def Fam (L : List (ℕ × Term)) (μ z : ℂ) (x : Letters) : ℂ :=
  (L.map fun q => fam q.1 q.2 μ z x).sum

/-- All exponents are natural numbers without truncation. -/
def Fits (p : ℕ) (T : Term) : Prop := ∀ r ∈ T.rows,
  weight r.2 + 4 ≤ 2 * (T.i + T.j + T.k + p) ∧ large r.2 + 2 ≤ 2 * (T.j + T.k + p)

instance (p : ℕ) (T : Term) : Decidable (Fits p T) := by unfold Fits; infer_instance

/-- All terms of a list have natural exponents. -/
def FitsAll (L : List (ℕ × Term)) : Prop := ∀ q ∈ L, Fits q.1 q.2

instance (L : List (ℕ × Term)) : Decidable (FitsAll L) := by unfold FitsAll; infer_instance

/-- The exponents of the mass are natural numbers without truncation. -/
def MassFits (L : List (ℕ × Term)) : Prop := ∀ q ∈ L, ∀ r ∈ q.2.rows,
  weight r.2 + 4 ≤ 2 * (q.2.i + q.2.j + q.2.k + q.1)

instance (L : List (ℕ × Term)) : Decidable (MassFits L) := by unfold MassFits; infer_instance

theorem FitsAll.mass {L : List (ℕ × Term)} (h : FitsAll L) : MassFits L :=
  fun q hq r hr => (h q hq r hr).1

variable {s t : ℝ} {p : ℕ} {T : Term} {L : List (ℕ × Term)} {μ z : ℂ} {x : Letters}

theorem fam_one (T : Term) (x : Letters) : fam 0 T 1 1 x =
    (T.rows.map fun r => (r.1 : ℂ) * (mono r.2 x / T.den x)).sum := by
  have hb : bottom 0 T 1 1 x = T.den x := by
    simp only [bottom, lineA', lineB', lineC', Term.den, lineA, lineB, lineC]
    ring
  rw [fam, hb, top, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  simp only [one_pow, one_mul]
  rw [mul_assoc, div_eq_mul_inv]

theorem Fam_one (G : List Term) (x : Letters) : Fam (G.map fun T => (0, T)) 1 1 x = amp G x := by
  simp only [Fam, amp, List.map_map, Function.comp_def, fam_one]

/-! ### Reflections -/

theorem mono_cons (i : Fin 5) (l : List (Fin 5)) (x : Letters) :
    mono (i :: l) x = x i * mono l x := by simp [mono]

theorem mono_negN (l : List (Fin 5)) (x : Letters) :
    mono l (negN x) = (-1) ^ weight l * mono l x := by
  induction l with
  | nil => simp [mono, weight]
  | cons i l h =>
    have e : weight (i :: l) = ![2, 2, 2, 1, 1] i + weight l := by simp [weight]
    rw [mono_cons, mono_cons, h, e, pow_add]
    fin_cases i <;> simp [negN] <;> ring

theorem mono_negL (l : List (Fin 5)) (x : Letters) :
    mono l (negL x) = (-1) ^ large l * mono l x := by
  induction l with
  | nil => simp [mono, large]
  | cons i l h =>
    have e : large (i :: l) = ![0, 2, 1, 0, 1] i + large l := by simp [large]
    rw [mono_cons, mono_cons, h, e, pow_add]
    fin_cases i <;> simp [negL] <;> ring

theorem neg_pow_even {e a n : ℕ} (h : e + a = 2 * n) (z : ℂ) : (-z) ^ e = (-1) ^ a * z ^ e := by
  rw [neg_pow]
  congr 1
  have h₁ : (-1 : ℂ) ^ (e + a) = 1 := by rw [h, pow_mul]; norm_num
  have h₂ : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_pow]; norm_num
  rw [pow_add] at h₁
  linear_combination (-1 : ℂ) ^ a * h₁ - (-1 : ℂ) ^ e * h₂

theorem fam_negN (h : ∀ r ∈ T.rows, weight r.2 + 4 ≤ 2 * (T.i + T.j + T.k + p)) (μ z : ℂ)
    (x : Letters) :
    fam p T μ z (negN x) = fam p T (-μ) z x := by
  have hb : bottom p T μ z (negN x) = bottom p T (-μ) z x := by
    simp [bottom, lineA', lineB', lineC', negN]
  rw [fam, fam, hb]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hw := h r hr
  rw [mono_negN, neg_pow_even (n := T.i + T.j + T.k + p - 2) (e := massPow p T r.2)
    (a := weight r.2) (by unfold massPow; omega)]
  ring

theorem fam_negL (h : Fits p T) (μ z : ℂ) (x : Letters) :
    fam p T μ z (negL x) = fam p T μ (-z) x := by
  have hb : bottom p T μ z (negL x) = bottom p T μ (-z) x := by
    simp [bottom, lineA', lineB', lineC', negL]
  rw [fam, fam, hb]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hw := (h r hr).2
  rw [mono_negL, neg_pow_even (n := T.j + T.k + p - 1) (e := scalePow p T r.2)
    (a := large r.2) (by unfold scalePow; omega)]
  ring

theorem Fam_negN (h : MassFits L) (μ z : ℂ) (x : Letters) :
    Fam L μ z (negN x) = Fam L (-μ) z x :=
  congrArg List.sum (List.map_congr_left fun q hq => fam_negN (h q hq) μ z x)

theorem Fam_negL (h : FitsAll L) (μ z : ℂ) (x : Letters) :
    Fam L μ z (negL x) = Fam L μ (-z) x :=
  congrArg List.sum (List.map_congr_left fun q hq => fam_negL (h q hq) μ z x)

/-! ### Regularity -/

theorem list_continuous {α ι : Type*} [TopologicalSpace α] (M : List ι) (f : ι → α → ℂ)
    (h : ∀ i ∈ M, Continuous (f i)) : Continuous fun a => (M.map fun i => f i a).sum := by
  induction M with
  | nil => simpa using continuous_const
  | cons i M hM =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (hM fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem list_differentiableOn {ι : Type*} (M : List ι) (f : ι → ℂ → ℂ) (S : Set ℂ)
    (h : ∀ i ∈ M, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun a => (M.map fun i => f i a).sum) S := by
  induction M with
  | nil => simp
  | cons i M hM =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (hM fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem mono_point_cont (l : List (Fin 5)) (s t : ℝ) :
    Continuous fun w => mono l (point s t w) := by
  induction l with
  | nil => simpa [mono] using continuous_const
  | cons i l h =>
    simp only [mono_cons]
    exact (point_cont s t i).mul h

/-- The three lines and `t` do not vanish. -/
def Sound (μ z : ℂ) (x : Letters) : Prop :=
  lineA' μ x ≠ 0 ∧ lineB' μ z x ≠ 0 ∧ lineC' μ z x ≠ 0 ∧ x 1 ≠ 0

theorem Sound.bottom (h : Sound μ z x) (p : ℕ) (T : Term) : bottom p T μ z x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2.1))
    (pow_ne_zero _ h.2.2.1)) (pow_ne_zero _ h.2.2.2)

theorem Fam_cont (L : List (ℕ × Term)) (h : ∀ w, Sound μ z (point s t w)) :
    Continuous fun w => Fam L μ z (point s t w) := by
  refine list_continuous L _ fun q _ => Continuous.div ?_ ?_ fun w => (h w).bottom _ _
  · exact list_continuous _ _ fun r _ =>
      continuous_const.mul (continuous_const.mul (mono_point_cont _ s t))
  · have c (i : Fin 5) := point_cont s t i
    have n (k : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => k := continuous_const
    exact (((((c 0).add ((n _).mul (c 3))).pow _).mul (((c 1).add ((n _).mul (c 4))).pow _)).mul
      ((((((c 1).add ((n _).mul (c 2))).add ((n _).mul (c 0))).add ((n _).mul (c 4))).add
        ((n _).mul (c 3))).pow _)).mul ((c 1).pow _)

theorem Fam_mass (L : List (ℕ × Term)) (S : Set ℂ) (h : ∀ μ ∈ S, Sound μ z x) :
    DifferentiableOn ℂ (fun μ => Fam L μ z x) S := by
  refine list_differentiableOn L _ S fun q _ => DifferentiableOn.div ?_ ?_
    fun μ hμ => (h μ hμ).bottom _ _
  · refine list_differentiableOn _ _ S fun r _ => Differentiable.differentiableOn ?_
    fun_prop
  · refine Differentiable.differentiableOn ?_
    unfold bottom lineA' lineB' lineC'
    fun_prop

theorem Fam_scale (L : List (ℕ × Term)) (S : Set ℂ) (h : ∀ z ∈ S, Sound μ z x) :
    DifferentiableOn ℂ (fun z => Fam L μ z x) S := by
  refine list_differentiableOn L _ S fun q _ => DifferentiableOn.div ?_ ?_
    fun μ hμ => (h μ hμ).bottom _ _
  · refine list_differentiableOn _ _ S fun r _ => Differentiable.differentiableOn ?_
    fun_prop
  · refine Differentiable.differentiableOn ?_
    unfold bottom lineA' lineB' lineC'
    fun_prop

/-! ### Sizes -/

/-- The letters are of the natural size for squares `σ²` and `τ²`. -/
structure Sized (σ τ : ℝ) (x : Letters) : Prop where
  zero : ‖x 0‖ ≤ σ ^ 2
  one : ‖x 1‖ ≤ τ ^ 2
  two : ‖x 2‖ ≤ 2 * (σ * τ)
  three : ‖x 3‖ ≤ 2 * σ
  four : ‖x 4‖ ≤ 2 * τ

theorem abs_direction (w : ℝ × ℝ × ℝ) :
    |cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2| ≤ 1 := AverageMean.direction_abs w

theorem norm_side {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    ‖2 * Complex.I * ((σ * cos a : ℝ) : ℂ)‖ ≤ 2 * σ := by
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hσ (abs_cos_le_one a)) zero_le_two

theorem point_sized (hs : 0 < s) (ht : 0 < t) (w : ℝ × ℝ × ℝ) : Sized √s √t (point s t w) where
  zero := by rw [point_zero, Complex.norm_real, sq_sqrt hs.le, Real.norm_of_nonneg hs.le]
  one := by rw [point_one, Complex.norm_real, sq_sqrt ht.le, Real.norm_of_nonneg ht.le]
  two := by
    simp only [point, Fin.isValue, Matrix.cons_val]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_direction w)
  three := norm_side (sqrt_nonneg s) w.1
  four := norm_side (sqrt_nonneg t) w.2.1

variable {σ τ m η α β γ : ℝ}

theorem mono_size (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (h : Sized σ τ x) (l : List (Fin 5)) :
    ‖mono l x‖ ≤ 2 ^ twos l * (σ ^ small l * τ ^ large l) := by
  induction l with
  | nil => simp [mono, twos, small, large]
  | cons i l hl =>
    have e₁ : twos (i :: l) = ![0, 0, 1, 1, 1] i + twos l := by simp [twos]
    have e₂ : small (i :: l) = ![2, 0, 1, 1, 0] i + small l := by simp [small]
    have e₃ : large (i :: l) = ![0, 2, 1, 0, 1] i + large l := by simp [large]
    have hi : ‖x i‖ ≤ 2 ^ (![0, 0, 1, 1, 1] i : ℕ) *
        (σ ^ (![2, 0, 1, 1, 0] i : ℕ) * τ ^ (![0, 2, 1, 0, 1] i : ℕ)) := by
      fin_cases i
      · simpa using h.zero
      · simpa using h.one
      · simpa using h.two
      · simpa using h.three
      · simpa using h.four
    rw [mono_cons, norm_mul, e₁, e₂, e₃, pow_add, pow_add, pow_add]
    refine (mul_le_mul hi hl (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem weight_split (l : List (Fin 5)) : weight l = small l + large l := by
  induction l with
  | nil => rfl
  | cons i l h =>
    simp only [weight, small, large, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    fin_cases i <;> simp <;> omega

/-- The bound of a numerator, for a mass up to `m σ` and a scale up to `η τ / σ`. -/
def cost (p : ℕ) (T : Term) (m η : ℚ) : ℚ :=
  (T.rows.map fun r => |r.1| * (m ^ massPow p T r.2 * η ^ scalePow p T r.2 * 2 ^ twos r.2)).sum

/-- The bound of a list of terms if the lines are at least `σ²/α`, `τ²/β`, `τ²/γ`. -/
def Cost (L : List (ℕ × Term)) (m η α β γ : ℚ) : ℚ :=
  (L.map fun q => cost q.1 q.2 m η * (α ^ q.2.i * β ^ q.2.j * γ ^ q.2.k)).sum

theorem norm_sum_le {ι : Type*} (M : List ι) (f : ι → ℂ) (g : ι → ℝ)
    (h : ∀ i ∈ M, ‖f i‖ ≤ g i) : ‖(M.map f).sum‖ ≤ (M.map g).sum := by
  induction M with
  | nil => simp
  | cons i M hM =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h i List.mem_cons_self)
      (hM fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem cast_sum {ι : Type*} (M : List ι) (f : ι → ℚ) :
    (((M.map f).sum : ℚ) : ℝ) = (M.map fun i => (f i : ℝ)).sum := by
  induction M with
  | nil => simp
  | cons i M hM => simp [hM]

theorem norm_rat (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem top_size {m η : ℚ} (hσ : 0 < σ) (hτ : 0 < τ) (hx : Sized σ τ x)
    (hT : Fits p T) (hμ : ‖μ‖ ≤ m * σ) (hz : ‖z‖ * σ ≤ η * τ) :
    ‖top p T μ z x‖ * (σ ^ 2 * τ ^ 2) ≤
      cost p T m η * ((σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p)) := by
  have hm : (0 : ℝ) ≤ m := by
    by_contra h
    push Not at h
    exact absurd ((norm_nonneg μ).trans hμ) (not_le.2 (mul_neg_of_neg_of_pos h hσ))
  have hη : (0 : ℝ) ≤ η := by
    by_contra h
    push Not at h
    have : 0 ≤ ‖z‖ * σ := by positivity
    exact absurd (this.trans hz) (not_le.2 (mul_neg_of_neg_of_pos h hτ))
  have h := norm_sum_le T.rows
    (fun r => (r.1 : ℂ) * (μ ^ massPow p T r.2 * z ^ scalePow p T r.2 * mono r.2 x))
    (fun r => |(r.1 : ℝ)| * ((m : ℝ) ^ massPow p T r.2 * (η : ℝ) ^ scalePow p T r.2 * 2 ^ twos
      r.2) *
      ((σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p) / (σ ^ 2 * τ ^ 2))) fun r hr => ?_
  · have hc : ((cost p T m η : ℚ) : ℝ) = (T.rows.map fun r => |(r.1 : ℝ)| *
        ((m : ℝ) ^ massPow p T r.2 * (η : ℝ) ^ scalePow p T r.2 * 2 ^ twos r.2)).sum := by
      rw [cost, cast_sum]
      push_cast
      rfl
    rw [List.sum_map_mul_right, ← hc] at h
    calc ‖top p T μ z x‖ * (σ ^ 2 * τ ^ 2) ≤ cost p T m η *
          ((σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p) / (σ ^ 2 * τ ^ 2)) * (σ ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  obtain ⟨h₁, h₂⟩ := hT r hr
  have h₃ := weight_split r.2
  set e := massPow p T r.2 with he
  set f := scalePow p T r.2 with hf
  have e₁ : e + small r.2 + 2 = 2 * T.i + f := by
    simp only [he, hf, massPow, scalePow]; omega
  have e₂ : f + large r.2 + 2 = 2 * (T.j + T.k + p) := by simp only [hf, scalePow]; omega
  rw [norm_mul, norm_rat, mul_assoc |(r.1 : ℝ)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have k₁ : ‖μ‖ ^ e ≤ m ^ e * σ ^ e := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hμ _
  have k₂ : ‖z‖ ^ f * σ ^ f ≤ η ^ f * τ ^ f := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hz _
  have k₃ := mono_size hσ.le hτ.le hx r.2
  calc ‖μ‖ ^ e * ‖z‖ ^ f * ‖mono r.2 x‖ * (σ ^ 2 * τ ^ 2)
      ≤ (m ^ e * σ ^ e) * ‖z‖ ^ f * (2 ^ twos r.2 * (σ ^ small r.2 * τ ^ large r.2)) *
        (σ ^ 2 * τ ^ 2) := by gcongr
    _ = m ^ e * 2 ^ twos r.2 * (‖z‖ ^ f * σ ^ (e + small r.2 + 2)) * τ ^ (large r.2 + 2) := by
        ring
    _ = m ^ e * 2 ^ twos r.2 * ((‖z‖ ^ f * σ ^ f) * σ ^ (2 * T.i)) * τ ^ (large r.2 + 2) := by
        rw [e₁]; ring
    _ ≤ m ^ e * 2 ^ twos r.2 * ((η ^ f * τ ^ f) * σ ^ (2 * T.i)) * τ ^ (large r.2 + 2) := by
        gcongr
    _ = m ^ e * η ^ f * 2 ^ twos r.2 * (σ ^ (2 * T.i) * τ ^ (f + large r.2 + 2)) := by ring
    _ = m ^ e * η ^ f * 2 ^ twos r.2 * ((σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p)) := by
        rw [e₂, pow_mul, pow_mul]

/-- The lines are comparable with the squares. -/
structure Wide (σ τ α β γ : ℝ) (μ z : ℂ) (x : Letters) : Prop where
  first : σ ^ 2 ≤ α * ‖lineA' μ x‖
  second : τ ^ 2 ≤ β * ‖lineB' μ z x‖
  third : τ ^ 2 ≤ γ * ‖lineC' μ z x‖
  last : ‖x 1‖ = τ ^ 2

theorem Wide.sound (h : Wide σ τ α β γ μ z x) (hσ : 0 < σ) (hτ : 0 < τ) : Sound μ z x := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.first; rw [e, norm_zero, mul_zero] at this
    exact absurd this (not_le.2 (by positivity))
  · have := h.second; rw [e, norm_zero, mul_zero] at this
    exact absurd this (not_le.2 (by positivity))
  · have := h.third; rw [e, norm_zero, mul_zero] at this
    exact absurd this (not_le.2 (by positivity))
  · have := h.last; rw [e, norm_zero] at this; exact absurd this.symm (by positivity)

theorem cost_nn {m η : ℚ} (hm : 0 ≤ m) (hη : 0 ≤ η) (p : ℕ) (T : Term) : 0 ≤ cost p T m η := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
  positivity

theorem fam_size {m η α β γ : ℚ} (hm : 0 ≤ m) (hη : 0 ≤ η) (hσ : 0 < σ) (hτ : 0 < τ)
    (hx : Sized σ τ x) (hT : Fits p T) (hμ : ‖μ‖ ≤ m * σ) (hz : ‖z‖ * σ ≤ η * τ)
    (h : Wide σ τ α β γ μ z x) : ‖fam p T μ z x‖ ≤
      ((cost p T m η * (α ^ T.i * β ^ T.j * γ ^ T.k) : ℚ) : ℝ) / (σ ^ 2 * τ ^ 2) := by
  have h₁ := top_size hσ hτ hx hT hμ hz
  have hb : 0 < ‖bottom p T μ z x‖ := norm_pos_iff.2 ((h.sound hσ hτ).bottom p T)
  have hc : (0 : ℝ) ≤ cost p T m η := by exact_mod_cast cost_nn hm hη p T
  have h₂ : (σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p) ≤
      (α : ℝ) ^ T.i * β ^ T.j * γ ^ T.k * ‖bottom p T μ z x‖ := by
    have a₁ := pow_le_pow_left₀ (by positivity) h.first T.i
    have a₂ := pow_le_pow_left₀ (by positivity) h.second T.j
    have a₃ := pow_le_pow_left₀ (by positivity) h.third T.k
    rw [bottom, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, h.last]
    calc (σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p)
        = (σ ^ 2) ^ T.i * ((τ ^ 2) ^ T.j * (τ ^ 2) ^ T.k) * (τ ^ 2) ^ p := by ring
      _ ≤ (α * ‖lineA' μ x‖) ^ T.i * ((β * ‖lineB' μ z x‖) ^ T.j *
          (γ * ‖lineC' μ z x‖) ^ T.k) * (τ ^ 2) ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul a₁ (mul_le_mul a₂ a₃ (by positivity)
            ((by positivity : (0 : ℝ) ≤ (τ ^ 2) ^ T.j).trans a₂)) (by positivity)
              ((by positivity : (0 : ℝ) ≤ (σ ^ 2) ^ T.i).trans a₁)) (by positivity)
      _ = _ := by ring
  rw [fam, norm_div, div_le_div_iff₀ hb (by positivity)]
  push_cast
  calc ‖top p T μ z x‖ * (σ ^ 2 * τ ^ 2)
      ≤ cost p T m η * ((σ ^ 2) ^ T.i * (τ ^ 2) ^ (T.j + T.k + p)) := h₁
    _ ≤ cost p T m η * ((α : ℝ) ^ T.i * β ^ T.j * γ ^ T.k * ‖bottom p T μ z x‖) :=
        mul_le_mul_of_nonneg_left h₂ hc
    _ = _ := by ring

theorem Fam_size {m η α β γ : ℚ} (hm : 0 ≤ m) (hη : 0 ≤ η) (hσ : 0 < σ) (hτ : 0 < τ)
    (hx : Sized σ τ x) (hL : FitsAll L) (hμ : ‖μ‖ ≤ m * σ) (hz : ‖z‖ * σ ≤ η * τ)
    (h : Wide σ τ α β γ μ z x) :
    ‖Fam L μ z x‖ ≤ (Cost L m η α β γ : ℝ) / (σ ^ 2 * τ ^ 2) := by
  have h₁ := norm_sum_le L (fun q => fam q.1 q.2 μ z x) _
    fun q hq => fam_size hm hη hσ hτ hx (hL q hq) hμ hz h
  refine h₁.trans_eq ?_
  rw [Cost, cast_sum, div_eq_mul_inv, ← List.sum_map_mul_right]
  simp only [div_eq_mul_inv]

end
end QED.ChainPilot.Twin.Space.Decay
end
