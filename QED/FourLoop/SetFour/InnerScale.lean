/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTame
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Group IV(d): the size of the loop integrand at fixed Feynman parameters

At fixed Feynman parameters `x` the denominator of the loop is comparable with the square of
`scale = 1 + ∑ √(x_i x_j) |w_i - w_j|`. A function of the momenta is divided by the power of the
scale by which it grows. The quotients are bounded, and their differences are small when the
distance of the momenta is small against the scale. This property is kept by sums, products and
the inverse of the denominator.

* `scale`, `move`: the scale, and the distance of two momenta relative to it;
* `Reg`, `Grow`: bounded functions with small differences, and functions which grow with a power;
* `grow_line`, `grow_ringDen`, `grow_ringDen_inv`: the building blocks of the integrand.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.InnerLight

/-- The Feynman parameters inside the simplex. -/
def inside : Set (Fin 3 → ℝ) := {x | ∀ j, 0 < weights x j}

theorem inside_subset : inside ⊆ simplex := by
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa [weights] using (hx i.succ).le
  · simpa [weights] using (hx 0).le

/-- The scale of the loop momenta at the Feynman parameters `x`. -/
noncomputable def scale (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → ℂ) : ℝ :=
  1 + ∑ i, ∑ j, √(weights x i * weights x j) *
    ‖ringMom (order σ) k i - ringMom (order σ) k j‖

/-- The distance of two momenta relative to their scales. -/
noncomputable def move (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (k k' : Fin 4 → Fin 4 → ℂ) : ℝ :=
  ‖k - k'‖ * ((scale σ x k)⁻¹ + (scale σ x k')⁻¹)

theorem one_le_scale (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → ℂ) :
    1 ≤ scale σ x k := by
  unfold scale
  have : 0 ≤ ∑ i, ∑ j, √(weights x i * weights x j) *
    ‖ringMom (order σ) k i - ringMom (order σ) k j‖ := by positivity
  linarith

theorem scale_pos (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → ℂ) :
    0 < scale σ x k := zero_lt_one.trans_le (one_le_scale σ x k)

theorem move_nonneg (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (k k' : Fin 4 → Fin 4 → ℂ) :
    0 ≤ move σ x k k' := by
  have h := scale_pos σ x k
  have h' := scale_pos σ x k'
  unfold move
  positivity

theorem ringMom_diff (o : Fin 4 → Fin 4) (k k' : Fin 4 → Fin 4 → ℂ) (j : Fin 4) :
    ringMom o (k - k') j = ringMom o k j - ringMom o k' j := by
  simp only [ringMom, Pi.sub_apply, Finset.sum_sub_distrib]
  abel

theorem norm_ringMom_le (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (j : Fin 4) :
    ‖ringMom o k j‖ ≤ 4 * ‖k‖ := by
  rw [ringMom, norm_neg]
  refine (norm_sum_le_of_le _ fun s _ => norm_le_pi_norm k (o s)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)

private theorem weights_le_one {x : Fin 3 → ℝ} (hx : x ∈ inside) (j : Fin 4) :
    weights x j ≤ 1 := by
  rw [← weights_sum x]
  exact Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ j)

private theorem prod_le_one {x : Fin 3 → ℝ} (hx : x ∈ inside) (i j : Fin 4) :
    weights x i * weights x j ≤ 1 :=
  (mul_le_of_le_one_right (hx i).le (weights_le_one hx j)).trans (weights_le_one hx i)

theorem abs_scale_sub_le (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : x ∈ inside)
    (k k' : Fin 4 → Fin 4 → ℂ) : |scale σ x k - scale σ x k'| ≤ 128 * ‖k - k'‖ := by
  have e : scale σ x k - scale σ x k' = ∑ i, ∑ j, √(weights x i * weights x j) *
      (‖ringMom (order σ) k i - ringMom (order σ) k j‖ -
        ‖ringMom (order σ) k' i - ringMom (order σ) k' j‖) := by
    simp only [scale, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  have h (i j : Fin 4) : |√(weights x i * weights x j) *
      (‖ringMom (order σ) k i - ringMom (order σ) k j‖ -
        ‖ringMom (order σ) k' i - ringMom (order σ) k' j‖)| ≤ 8 * ‖k - k'‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : √(weights x i * weights x j) ≤ 1 :=
      Real.sqrt_le_one.2 (prod_le_one hx i j)
    have h2 := abs_norm_sub_norm_le (ringMom (order σ) k i - ringMom (order σ) k j)
      (ringMom (order σ) k' i - ringMom (order σ) k' j)
    have h3 : ringMom (order σ) k i - ringMom (order σ) k j -
        (ringMom (order σ) k' i - ringMom (order σ) k' j) =
        ringMom (order σ) (k - k') i - ringMom (order σ) (k - k') j := by
      rw [ringMom_diff, ringMom_diff]
      abel
    rw [h3] at h2
    have h4 := h2.trans (norm_sub_le _ _)
    have h5 := norm_ringMom_le (order σ) (k - k') i
    have h6 := norm_ringMom_le (order σ) (k - k') j
    calc _ ≤ 1 * (8 * ‖k - k'‖) :=
          mul_le_mul h1 (by linarith) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Functions which are bounded and vary slowly -/

variable {σ : Equiv.Perm (Fin 3)} {w w' : (Fin 3 → ℝ) → ℝ}
  {f g : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ}

/-- The function `f` is bounded by a constant times the weight `w`, and its differences by this
bound times the relative distance of the momenta. -/
def Reg (σ : Equiv.Perm (Fin 3)) (w : (Fin 3 → ℝ) → ℝ)
    (f : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ inside, (∀ k, Wide k → ‖f x k‖ ≤ C * w x) ∧
    ∀ k k', Wide k → Wide k' → ‖f x k - f x k'‖ ≤ C * w x * move σ x k k'

theorem Reg.mul (hf : Reg σ w f) (hg : Reg σ w' g) :
    Reg σ (fun x => w x * w' x) fun x k => f x k * g x k := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨2 * (A * B), by positivity, fun x hx => ?_⟩
  obtain ⟨hf1, hf2⟩ := hf x hx
  obtain ⟨hg1, hg2⟩ := hg x hx
  have ha : 0 ≤ A * w x := (norm_nonneg _).trans (hf1 0 wide_zero)
  have hb : 0 ≤ B * w' x := (norm_nonneg _).trans (hg1 0 wide_zero)
  refine ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩
  · rw [norm_mul]
    have := mul_le_mul (hf1 k hk) (hg1 k hk) (norm_nonneg _) ha
    nlinarith [mul_nonneg ha hb]
  · have hm := move_nonneg σ x k k'
    have e : f x k * g x k - f x k' * g x k' =
        (f x k - f x k') * g x k + f x k' * (g x k - g x k') := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hf2 k k' hk hk') (hg1 k hk) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hf1 k' hk') (hg2 k k' hk hk') (norm_nonneg _) ha
    refine (add_le_add h1 h2).trans_eq ?_
    ring

theorem Reg.add (hf : Reg σ w f) (hg : Reg σ w g) : Reg σ w fun x k => f x k + g x k := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, by positivity, fun x hx => ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    have := (hf x hx).1 k hk
    have := (hg x hx).1 k hk
    linarith
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have := (hf x hx).2 k k' hk hk'
    have := (hg x hx).2 k k' hk hk'
    linarith

theorem reg_const (c : ℂ) : Reg σ (fun _ => 1) fun _ _ => c := by
  refine ⟨‖c‖, norm_nonneg _, fun x _ => ⟨fun _ _ => by simp, fun k k' _ _ => ?_⟩⟩
  have := move_nonneg σ x k k'
  simp only [sub_self, norm_zero]
  positivity

theorem Reg.mono (hf : Reg σ w f) (h : ∀ x ∈ inside, w x ≤ w' x) : Reg σ w' f := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨A, hA, fun x hx => ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
  · exact ((hf x hx).1 k hk).trans (mul_le_mul_of_nonneg_left (h x hx) hA)
  · exact ((hf x hx).2 k k' hk hk').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h x hx) hA) (move_nonneg _ _ _ _))

theorem Reg.congr (hf : Reg σ w f) (h : ∀ x ∈ inside, ∀ k, Wide k → g x k = f x k) :
    Reg σ w g := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨A, hA, fun x hx => ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
  · rw [h x hx k hk]; exact (hf x hx).1 k hk
  · rw [h x hx k hk, h x hx k' hk']; exact (hf x hx).2 k k' hk hk'

theorem reg_zero : Reg σ w fun _ _ => 0 := by
  refine ⟨0, le_rfl, fun x _ => ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩⟩

theorem Reg.inv (hf : Reg σ (fun _ => 1) f) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ inside, ∀ k, Wide k → c ≤ ‖f x k‖) :
    Reg σ (fun _ => 1) fun x k => (f x k)⁻¹ := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨c⁻¹ + A * (c⁻¹ * c⁻¹), by positivity, fun x hx =>
    ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
  · rw [norm_inv]
    have h1 := inv_anti₀ hc (h x hx k hk)
    have h2 : 0 ≤ A * (c⁻¹ * c⁻¹) := by positivity
    linarith
  · have hm := move_nonneg σ x k k'
    have n1 : f x k ≠ 0 := norm_pos_iff.1 (hc.trans_le (h x hx k hk))
    have n2 : f x k' ≠ 0 := norm_pos_iff.1 (hc.trans_le (h x hx k' hk'))
    have e : (f x k)⁻¹ - (f x k')⁻¹ = -((f x k - f x k') * ((f x k)⁻¹ * (f x k')⁻¹)) := by
      field_simp
      ring
    rw [e, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv]
    have h1 := inv_anti₀ hc (h x hx k hk)
    have h2 := inv_anti₀ hc (h x hx k' hk')
    have h3 := (hf x hx).2 k k' hk hk'
    have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 : 0 ≤ c⁻¹ * move σ x k k' := by positivity
    refine h5.trans ?_
    nlinarith

/-- The function `f` grows with the power `n` of the scale. -/
def Grow (σ : Equiv.Perm (Fin 3)) (n : ℤ) (w : (Fin 3 → ℝ) → ℝ)
    (f : (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ) : Prop :=
  Reg σ w fun x k => f x k * (scale σ x k : ℂ) ^ (-n)

private theorem scale_ne (x : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → ℂ) : (scale σ x k : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (scale_pos σ x k).ne'

variable {m n : ℤ}

theorem Grow.mul (hf : Grow σ m w f) (hg : Grow σ n w' g) :
    Grow σ (m + n) (fun x => w x * w' x) fun x k => f x k * g x k := by
  refine (Reg.mul hf hg).congr fun x _ k _ => ?_
  rw [neg_add, zpow_add₀ (scale_ne x k)]
  ring

theorem Grow.add (hf : Grow σ n w f) (hg : Grow σ n w g) :
    Grow σ n w fun x k => f x k + g x k :=
  (Reg.add hf hg).congr fun x _ k _ => by ring

theorem Grow.mono (hf : Grow σ n w f) (h : ∀ x ∈ inside, w x ≤ w' x) : Grow σ n w' f :=
  Reg.mono hf h

theorem Grow.congr (hf : Grow σ n w f) (h : ∀ x ∈ inside, ∀ k, Wide k → g x k = f x k) :
    Grow σ n w g :=
  Reg.congr hf fun x hx k hk => by rw [h x hx k hk]

theorem grow_const (c : ℂ) : Grow σ 0 (fun _ => 1) fun _ _ => c :=
  (reg_const c).congr fun x _ k _ => by simp

theorem grow_zero : Grow σ n w fun _ _ => 0 :=
  reg_zero.congr fun x _ k _ => by simp

theorem Grow.const_mul (hf : Grow σ n w f) (c : ℂ) : Grow σ n w fun x k => c * f x k := by
  have h := (grow_const c).mul hf
  rw [zero_add] at h
  exact h.mono fun x _ => (one_mul _).le

theorem Grow.neg (hf : Grow σ n w f) : Grow σ n w fun x k => -f x k :=
  (hf.const_mul (-1)).congr fun x _ k _ => by ring

theorem Grow.sub (hf : Grow σ n w f) (hg : Grow σ n w g) :
    Grow σ n w fun x k => f x k - g x k :=
  (hf.add hg.neg).congr fun x _ k _ => by ring

theorem Grow.sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin 3 → ℝ) → (Fin 4 → Fin 4 → ℂ) → ℂ}
    (h : ∀ i ∈ s, Grow σ n w (F i)) : Grow σ n w fun x k => ∑ i ∈ s, F i x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using grow_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Functions bounded by the scale, with differences bounded by the distance. -/
theorem grow_one {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x ∈ inside, ∀ k, Wide k → ‖f x k‖ ≤ c * w x * scale σ x k)
    (h2 : ∀ x ∈ inside, ∀ k k', Wide k → Wide k' → ‖f x k - f x k'‖ ≤ c * w x * ‖k - k'‖)
    (hw : ∀ x ∈ inside, 0 ≤ w x) : Grow σ 1 w f := by
  refine ⟨129 * c, by positivity, fun x hx => ⟨fun k hk => ?_, fun k k' hk hk' => ?_⟩⟩
  · have hs := scale_pos σ x k
    have hb : 0 ≤ c * w x := mul_nonneg hc (hw x hx)
    rw [norm_mul, zpow_neg_one, norm_inv, norm_real, Real.norm_of_nonneg hs.le,
      ← div_eq_mul_inv, div_le_iff₀ hs]
    refine (h1 x hx k hk).trans ?_
    nlinarith [mul_nonneg hb hs.le]
  · have hs := scale_pos σ x k
    have hs' := scale_pos σ x k'
    have hb : 0 ≤ c * w x := mul_nonneg hc (hw x hx)
    have n1 := scale_ne (σ := σ) x k
    have n2 := scale_ne (σ := σ) x k'
    simp only [zpow_neg_one]
    have e : f x k * (scale σ x k : ℂ)⁻¹ - f x k' * (scale σ x k' : ℂ)⁻¹ =
        (f x k - f x k') * (scale σ x k : ℂ)⁻¹ +
          f x k' * ((scale σ x k' : ℂ)⁻¹ * (((scale σ x k' - scale σ x k : ℝ) : ℂ) *
            (scale σ x k : ℂ)⁻¹)) := by
      push_cast
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hs'.le, Real.norm_eq_abs]
    have a1 := mul_le_mul_of_nonneg_right (h2 x hx k k' hk hk') (inv_nonneg.2 hs.le)
    have a2 : ‖f x k'‖ * (scale σ x k')⁻¹ ≤ c * w x := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs']
      exact h1 x hx k' hk'
    have a3 := abs_scale_sub_le σ hx k' k
    rw [norm_sub_rev] at a3
    have a4 := mul_le_mul_of_nonneg_right a3 (inv_nonneg.2 hs.le)
    have a5 := mul_le_mul a2 a4 (by positivity) hb
    have a6 : 0 ≤ c * w x * (‖k - k'‖ * (scale σ x k')⁻¹) := by positivity
    rw [← mul_assoc ‖f x k'‖]
    refine (add_le_add a1 a5).trans ?_
    unfold move
    nlinarith

/-! ### The building blocks -/

/-- The weight of one line. -/
noncomputable def lineWeight (j : Fin 4) (x : Fin 3 → ℝ) : ℝ := (√(weights x j))⁻¹

theorem one_le_lineWeight (j : Fin 4) {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    1 ≤ lineWeight j x :=
  (one_le_inv₀ (Real.sqrt_pos.2 (hx j))).2 (Real.sqrt_le_one.2 (weights_le_one hx j))

private theorem term_le_scale (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ)
    (k : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : √(weights x i * weights x j) *
      ‖ringMom (order σ) k i - ringMom (order σ) k j‖ ≤ scale σ x k := by
  unfold scale
  have h1 := Finset.single_le_sum (f := fun j => √(weights x i * weights x j) *
    ‖ringMom (order σ) k i - ringMom (order σ) k j‖) (fun j _ => by positivity)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, √(weights x i * weights x j) *
    ‖ringMom (order σ) k i - ringMom (order σ) k j‖) (fun j _ => by positivity)
    (Finset.mem_univ i)
  linarith

/-- The line momentum without its mean. -/
theorem ringMom_sub_mean (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 4) : ringMom o k j - ringMean o k (weights x) =
      ∑ i, (weights x i : ℂ) • (ringMom o k j - ringMom o k i) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← ofReal_sum, weights_sum,
    ofReal_one, one_smul, ringMean]

theorem grow_line (j μ : Fin 4) : Grow σ 1 (lineWeight j) fun x k =>
    ringMom (order σ) k j μ - ringMean (order σ) k (weights x) μ := by
  refine grow_one (c := 8) (by norm_num) (fun x hx k _ => ?_) (fun x hx k k' _ _ => ?_)
    fun x hx => zero_le_one.trans (one_le_lineWeight j hx)
  · rw [← Pi.sub_apply, ringMom_sub_mean]
    refine (norm_le_pi_norm _ μ).trans ?_
    have hj := Real.sqrt_pos.2 (hx j)
    have h (i : Fin 4) : ‖(weights x i : ℂ) • (ringMom (order σ) k j - ringMom (order σ) k i)‖ ≤
        lineWeight j x * scale σ x k := by
      rw [norm_smul, norm_real, Real.norm_of_nonneg (hx i).le, lineWeight, inv_mul_eq_div,
        le_div_iff₀ hj]
      refine le_trans ?_ (term_le_scale σ x k j i)
      rw [Real.sqrt_mul (hx j).le]
      have h1 : weights x i ≤ √(weights x i) := by
        have := Real.sqrt_le_one.2 (weights_le_one hx i)
        nlinarith [Real.sq_sqrt (hx i).le, Real.sqrt_nonneg (weights x i)]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (norm_nonneg (ringMom (order σ) k j - ringMom (order σ) k i)) hj.le)
      linarith
    refine (norm_sum_le_of_le _ fun i _ => h i).trans ?_
    have := mul_nonneg (zero_le_one.trans (one_le_lineWeight j hx)) (scale_pos σ x k).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · have e : ringMom (order σ) k j μ - ringMean (order σ) k (weights x) μ -
        (ringMom (order σ) k' j μ - ringMean (order σ) k' (weights x) μ) =
        (∑ i, (weights x i : ℂ) •
          (ringMom (order σ) (k - k') j - ringMom (order σ) (k - k') i)) μ := by
      rw [← ringMom_sub_mean]
      simp only [ringMean, ringMom_diff, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (norm_le_pi_norm _ μ).trans ?_
    have h (i : Fin 4) : ‖(weights x i : ℂ) •
        (ringMom (order σ) (k - k') j - ringMom (order σ) (k - k') i)‖ ≤
        weights x i * (8 * ‖k - k'‖) := by
      rw [norm_smul, norm_real, Real.norm_of_nonneg (hx i).le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hx i).le
      have := norm_ringMom_le (order σ) (k - k') j
      have := norm_ringMom_le (order σ) (k - k') i
      linarith
    refine (norm_sum_le_of_le _ fun i _ => h i).trans ?_
    rw [← Finset.sum_mul, weights_sum, one_mul]
    have := mul_le_mul_of_nonneg_right (one_le_lineWeight j hx)
      (by positivity : 0 ≤ 8 * ‖k - k'‖)
    linarith

theorem grow_one_const (c : ℂ) : Grow σ 1 (fun _ => 1) fun _ _ => c := by
  refine grow_one (c := ‖c‖) (norm_nonneg _) (fun x _ k _ => ?_) (fun x _ k k' _ _ => ?_)
    fun _ _ => zero_le_one
  · have := mul_le_mul_of_nonneg_left (one_le_scale σ x k) (norm_nonneg c)
    linarith
  · simp only [sub_self, norm_zero]
    positivity

private theorem grow_diff (i j μ : Fin 4) : Grow σ 1 (fun _ => 1) fun x k =>
    (√(weights x i * weights x j) : ℂ) *
      (ringMom (order σ) k i μ - ringMom (order σ) k j μ) := by
  refine grow_one (c := 8) (by norm_num) (fun x hx k _ => ?_) (fun x hx k k' _ _ => ?_)
    fun _ _ => zero_le_one
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := norm_le_pi_norm (ringMom (order σ) k i - ringMom (order σ) k j) μ
    have h2 := (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans
      (term_le_scale σ x k i j)
    rw [Pi.sub_apply] at h2
    have := scale_pos σ x k
    linarith
  · rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : √(weights x i * weights x j) ≤ 1 :=
      Real.sqrt_le_one.2 (prod_le_one hx i j)
    have e : ringMom (order σ) k i μ - ringMom (order σ) k j μ -
        (ringMom (order σ) k' i μ - ringMom (order σ) k' j μ) =
        (ringMom (order σ) (k - k') i - ringMom (order σ) (k - k') j) μ := by
      simp only [ringMom_diff, Pi.sub_apply]
      ring
    rw [e]
    have h2 := (norm_le_pi_norm (ringMom (order σ) (k - k') i - ringMom (order σ) (k - k') j)
      μ).trans (norm_sub_le _ _)
    have h3 := norm_ringMom_le (order σ) (k - k') i
    have h4 := norm_ringMom_le (order σ) (k - k') j
    have := mul_le_mul h1 (h2.trans (add_le_add h3 h4)) (norm_nonneg _) zero_le_one
    linarith

/-- The denominator grows with the square of the scale. -/
theorem grow_ringDen : Grow σ 2 (fun _ => 1) fun x k => ringDen (order σ) k (weights x) := by
  have one : ∀ x ∈ inside, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have h1 := (grow_one_const (σ := σ) 1).mul (grow_one_const 1)
  have h2 := Grow.sum (σ := σ) (n := 1 + 1) (w := fun _ => 1 * 1) Finset.univ
    fun i _ => Grow.sum (σ := σ) Finset.univ fun j _ =>
      Grow.sum (σ := σ) Finset.univ fun μ _ => (grow_diff i j μ).mul (grow_diff i j μ)
  refine ((h1.add (h2.const_mul (1 / 2))).mono (w' := fun _ => 1) (by simp)).congr
    fun x hx k _ => ?_
  rw [ringDen_eq _ _ (weights_sum x), mul_one]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sqC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : ((√(weights x i * weights x j) : ℝ) : ℂ) * (√(weights x i * weights x j) : ℝ) =
      ((weights x i * weights x j : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hx i).le (hx j).le)]
  rw [← h, Pi.sub_apply]
  ring

private theorem diff_im {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 4) : |(ringMom (order σ) k i 0 - ringMom (order σ) k j 0).im| ≤ 3 / 2 := by
  have inj : Function.Injective (order σ) := by
    refine Fin.cons_injective_iff.2 ⟨by simp [Fin.succ_ne_zero], ?_⟩
    exact (Fin.succ_injective 3).comp σ.injective
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ringMom_sub σ h.1
  have key : ∀ i j : Fin 4, i < j →
      |(ringMom (order σ) k i 0 - ringMom (order σ) k j 0).im| ≤ 3 / 2 := by
    intro i j hij
    rw [← Pi.sub_apply]
    have p12 := h.2.2.2 _ _ (inj.ne (by decide : (1 : Fin 4) ≠ 2))
    have p23 := h.2.2.2 _ _ (inj.ne (by decide : (2 : Fin 4) ≠ 3))
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, h4, h5, h6,
          Pi.neg_apply, neg_im, abs_neg, Pi.add_apply]
         first
         | exact h.2.2.1 _
         | exact p12
         | exact p23)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact key i j hij
  · rw [hij, sub_self, zero_im, abs_zero]
    norm_num
  · rw [← abs_neg, ← neg_im, neg_sub]
    exact key j i hij

/-- The denominator is comparable with the square of the scale. -/
theorem scale_sq_le {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (σ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (hx : x ∈ inside) :
    scale σ x k ^ 2 ≤ 357 * (ringDen (order σ) k (weights x)).re := by
  have hD := h.ringDen_re σ (inside_subset hx)
  set R := ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx i).le (hx j).le) (by positivity)
  have hone : ∑ i, ∑ j, weights x i * weights x j = 1 := by
    simp only [← Finset.mul_sum, weights_sum, mul_one]
  have hsq (i j : Fin 4) : (√(weights x i * weights x j) *
      ‖ringMom (order σ) k i - ringMom (order σ) k j‖) ^ 2 ≤ weights x i * weights x j *
        (∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 + 9 / 4) := by
    have h0 := mul_nonneg (hx i).le (hx j).le
    rw [mul_pow, Real.sq_sqrt h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have h1 : ∑ μ, ‖(ringMom (order σ) k i - ringMom (order σ) k j) μ‖ ^ 2 ≤
        ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 + 9 / 4 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (diff_im h σ i j) 2
      rw [sq_abs] at h2
      simp only [Complex.sq_norm, normSq_apply, Pi.sub_apply]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun μ =>
        (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2)]
      have h3 (l : Fin 3) :
          (ringMom (order σ) k i l.succ - ringMom (order σ) k j l.succ).im = 0 := by
        rw [sub_im, ringMom_im h.2.1, ringMom_im h.2.1, sub_zero]
      simp only [h3, add_zero, ← sq, zero_pow two_ne_zero]
      linarith
    refine le_trans ?_ h1
    have h4 : ‖ringMom (order σ) k i - ringMom (order σ) k j‖ ≤
        √(∑ μ, ‖(ringMom (order σ) k i - ringMom (order σ) k j) μ‖ ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ => ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun μ =>
        ‖(ringMom (order σ) k i - ringMom (order σ) k j) μ‖ ^ 2) (fun μ _ => by positivity)
        (Finset.mem_univ μ)
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hsum : (∑ i, ∑ j, √(weights x i * weights x j) *
      ‖ringMom (order σ) k i - ringMom (order σ) k j‖) ^ 2 ≤ 16 * (R + 9 / 4) := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    have : ∑ i, (∑ j, √(weights x i * weights x j) *
        ‖ringMom (order σ) k i - ringMom (order σ) k j‖) ^ 2 ≤ ∑ i : Fin 4, 4 * ∑ j,
          weights x i * weights x j *
        (∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 + 9 / 4) := by
      refine Finset.sum_le_sum fun i _ => (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsq i j) (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have e : ∑ i : Fin 4, 4 * ∑ j, weights x i * weights x j *
        (∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 + 9 / 4) =
        4 * (R + 9 / 4) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hone ⊢
      rw [hone, hR]
      simp only [Finset.mul_sum]
      ring
    linarith
  unfold scale
  set T := ∑ i, ∑ j, √(weights x i * weights x j) *
      ‖ringMom (order σ) k i - ringMom (order σ) k j‖
  nlinarith [sq_nonneg (T - 16)]

/-- The inverse of the denominator. -/
theorem grow_ringDen_inv :
    Grow σ (-2) (fun _ => 1) fun x k => (ringDen (order σ) k (weights x))⁻¹ := by
  refine (Reg.inv (grow_ringDen (σ := σ)) (c := 1 / 357) (by norm_num) fun x hx k hk => ?_).congr
    fun x hx k _ => ?_
  · have hs := scale_pos σ x k
    have h1 := scale_sq_le hk σ hx
    have h2 := re_le_norm (ringDen (order σ) k (weights x))
    rw [norm_mul, norm_zpow, norm_real, Real.norm_of_nonneg hs.le, zpow_neg,
      show scale σ x k ^ (2 : ℤ) = scale σ x k ^ 2 by norm_cast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    linarith
  · simp only [mul_inv, zpow_neg, inv_inv]

end QED.FourLoop.InnerLight

end
