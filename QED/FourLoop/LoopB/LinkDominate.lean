/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkMajorant
public import QED.FourLoop.LoopB.ModelInt
public import QED.FourLoop.LoopB.PathPos
public import QED.FourLoop.SetThree.Num.Statement

/-!
# Group IV(b): each product has a majorant

* `model_eq`: the function `model` as a product of powers and of the additional growth;
* `quotient_le`: at each point the bound of the numerator divided by the powers of the lines is at
  most a constant times a sum of functions `model`;
* `bound_of_lineBounds`: the bound of a product at each point by one integrable function;
* `majorant_of_lineBounds`: **bounds of the single lines give a majorant of the product**, uniform
  in the dimension and in the loop mass.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)} {ph : Bool}
  {e : (Fin 4 → ℝ) → ℝ}

/-! ### The model -/

/-- The factor of an outer photon with its electron, without the additional growth. -/
noncomputable def outerCore (e : (Fin 4 → ℝ) → ℝ) (a : ℕ) (v : Fin 4 → ℝ) : ℝ :=
  ‖v‖ ^ a * ‖v‖ ^ (-2 : ℤ) * e v

/-- The factors of the inner photon and of the loop, without the additional growth. -/
noncomputable def loopCore (E : Fin 3) (ph : Bool) (u : Fin 6 → ℕ) (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (if ph then ‖lineMom E 3 k‖ ^ (-2 : ℤ) else 1) *
    ∏ i : Fin 6, ((1 + ‖lineMom E (Fin.natAdd 6 i) k‖) ^ u i)⁻¹

theorem loopFac_eq (u : ℕ) (v : Fin 4 → ℝ) :
    loopFac u v = ((1 + ‖v‖) ^ u)⁻¹ * if u = 0 then 1 else (1 + ‖v‖) ^ slack := by
  unfold loopFac
  split_ifs with h
  · simp [h]
  · have : 0 < 1 + ‖v‖ := by positivity
    rw [Real.rpow_sub this, Real.rpow_natCast, div_eq_mul_inv, mul_comm]

theorem model_eq (e : (Fin 4 → ℝ) → ℝ) (E : Fin 3) (a b : ℕ) (ph : Bool) (u : Fin 6 → ℕ)
    (k : Fin 4 → Fin 4 → ℝ) : model e E a b ph u k =
      outerCore e a (lineMom E 0 k) * ‖lineMom E 1 k‖ ^ (-2 : ℤ) * outerCore e b (lineMom E 2 k) *
        loopCore E ph u k * growth E ph u k := by
  simp only [model, loopFac_eq, Finset.prod_mul_distrib, growth, loopCore, outerFac, outerCore]
  cases ph
  · simp only [Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true]
    ring

theorem outerCore_nonneg (he : ElecWeight e) (a : ℕ) (v : Fin 4 → ℝ) : 0 ≤ outerCore e a v := by
  have := he.nonneg v
  unfold outerCore
  positivity

theorem loopCore_nonneg (E : Fin 3) (ph : Bool) (u : Fin 6 → ℕ) (k : Fin 4 → Fin 4 → ℝ) :
    0 ≤ loopCore E ph u k := by
  unfold loopCore
  have : 0 ≤ ∏ i : Fin 6, ((1 + ‖lineMom E (Fin.natAdd 6 i) k‖) ^ u i)⁻¹ :=
    Finset.prod_nonneg fun i _ => by positivity
  split_ifs <;> positivity

theorem growth_nonneg (E : Fin 3) (ph : Bool) (u : Fin 6 → ℕ) (k : Fin 4 → Fin 4 → ℝ) :
    0 ≤ growth E ph u k := by
  unfold growth
  have : 0 ≤ ∏ i : Fin 6, if u i = 0 then 1 else (1 + ‖lineMom E (Fin.natAdd 6 i) k‖) ^ slack :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
  split_ifs <;> positivity

/-! ### The bounds at a point -/

section Point

variable {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} {C m : ℝ} {R : Fin 12 → Point → ℝ} {x : Point}

/-- An outer photon with its electron and the powers of the momentum in the numerator. -/
theorem outer_le (he : ElecWeight e) (hC : 1 ≤ C) (H : LineBounds C E σ e R x) {h j : Fin 12}
    (h4 : h.val < 4) (h2 : lineCoef E h 2 = 0) (h0 : lineMom E h x.1 ≠ 0)
    (hj : 0 < R j x) (hR : (R j x)⁻¹ ≤ C * e (lineMom E h x.1)) {a : ℕ} (ha : a ≤ 2) :
    lenAt σ x (coefs E h) ^ a * ((R h x)⁻¹ * (R j x)⁻¹) ≤
      4 * C ^ 4 * outerCore e a (lineMom E h x.1) := by
  have h1 := lenAt_outer hC H h4 h2
  have h3 := photon_inv_le H h4 h0
  have h5 := lenAt_nonneg σ x (coefs E h)
  have h6 := H.pos h
  have h7 := he.nonneg (lineMom E h x.1)
  have h8 : (2 * C) ^ a ≤ (2 * C) ^ 2 := pow_le_pow_right₀ (by linarith) ha
  calc _ ≤ (2 * C * ‖lineMom E h x.1‖) ^ a *
        ((C * ‖lineMom E h x.1‖ ^ (-2 : ℤ)) * (C * e (lineMom E h x.1))) := by gcongr
    _ = (2 * C) ^ a * (C ^ 2 * outerCore e a (lineMom E h x.1)) := by
        rw [mul_pow, outerCore]
        ring
    _ ≤ (2 * C) ^ 2 * (C ^ 2 * outerCore e a (lineMom E h x.1)) := by
        have := outerCore_nonneg he a (lineMom E h x.1)
        gcongr
    _ = _ := by ring

/-- The constant of a line of the loop. -/
noncomputable def loopConst (C m : ℝ) (E : Fin 3) (n : Fin 15 → ℕ) (s : List (Factor Mom))
    (i : Fin 6) : ℝ :=
  (m + C) ^ slotCount E s (6 + i) * C ^ n (linesX (Fin.natAdd 6 i)) * 2 ^ leftPow E n s i

theorem loopConst_nonneg (hC : 1 ≤ C) (hm : 0 ≤ m) (i : Fin 6) : 0 ≤ loopConst C m E n s i := by
  unfold loopConst
  positivity

/-- The inner photon and the lines of the loop, with the numerators. -/
theorem loop_part_le (hf : Fit E w ph n s) (hC : 1 ≤ C) (hm : 0 ≤ m) (H : LineBounds C E σ e R x)
    (ht : 0 ≤ x.2) (h0 : lineMom E 3 x.1 ≠ 0) :
    (if ph then (R 3 x)⁻¹ else 1) * ∏ i : Fin 6, (slotVal σ x E m (6 + i) ^ slotCount E s (6 + i) *
      (R (Fin.natAdd 6 i) x ^ n (linesX (Fin.natAdd 6 i)))⁻¹) ≤
    C * (∏ i, loopConst C m E n s i) * loopCore E ph (leftPow E n s) x.1 *
      ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny)) := by
  obtain ⟨-, -, m3, m11⟩ := lineMom_single E x.1
  have c3 : ∀ E : Fin 3, lineCoef E 3 2 ^ 2 = 1 ∧ lineCoef E 11 2 ^ 2 = 1 := by decide +kernel
  have hd : 0 ≤ tiny ∧ tiny ≤ 1 := by norm_num [tiny]
  set f : Fin 6 → ℝ := fun i => slotVal σ x E m (6 + i) ^ slotCount E s (6 + i) *
    (R (Fin.natAdd 6 i) x ^ n (linesX (Fin.natAdd 6 i)))⁻¹ with hfd
  set g : Fin 6 → ℝ := fun i => loopConst C m E n s i *
    ((1 + ‖lineMom E (Fin.natAdd 6 i) x.1‖) ^ leftPow E n s i)⁻¹ with hg
  have f0 (i) : 0 ≤ f i := mul_nonneg (pow_nonneg (slotVal_nonneg σ x E hm _) _)
    (inv_nonneg.2 (pow_nonneg (H.pos _).le _))
  have g0 (i) : 0 ≤ g i := mul_nonneg (loopConst_nonneg hC hm i) (by positivity)
  have fg (i) : f i ≤ g i :=
    line_le hC hm H (h := Fin.natAdd 6 i) (Nat.le_add_right 6 i) (hf.le i)
  have hT : 0 ≤ (1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny) := by positivity
  cases ph
  · have h5 : 0 < leftPow E n s 5 := by
      have h1 := hf.left
      simp only [Bool.false_eq_true, ite_false] at h1
      split_ifs at h1
      · have : ∀ u ∈ massPows, 0 < u 5 := by decide +kernel
        exact this _ h1
      · simp at h1
    have e11 : (Fin.natAdd 6 (5 : Fin 6) : Fin 12) = 11 := by decide
    have h6 : f 5 ≤ g 5 * ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny)) := by
      have h7 := line_le' (σ := σ) (e := e) (R := R) hC hm H (h := 11) (by decide) (c3 E).2 ht
        hd.1 hd.2 (k := slotCount E s (6 + (5 : Fin 6)))
        (n := n (linesX (Fin.natAdd 6 (5 : Fin 6))))
        (Nat.lt_of_sub_pos h5)
      rw [m11] at h7
      simp only [hfd, hg, e11, m11]
      rw [e11] at h7
      refine h7.trans_eq ?_
      simp only [loopConst, leftPow, e11]
      ring
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [Fin.prod_univ_castSucc]
    calc _ ≤ (∏ i : Fin 5, g i.castSucc) *
          (g 5 * ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny))) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun i _ => f0 _) fun i _ => fg _) h6 (f0 _)
            (Finset.prod_nonneg fun i _ => g0 _)
      _ = 1 * ((∏ i, g i) * ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny))) := by
          rw [Fin.prod_univ_castSucc g, show Fin.last 5 = (5 : Fin 6) from rfl]
          ring
      _ ≤ C * ((∏ i, g i) * ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny))) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (Finset.prod_nonneg fun i _ => g0 i) hT)
      _ = _ := by
          simp only [hg, Finset.prod_mul_distrib, loopCore, Bool.false_eq_true, ite_false]
          ring
  · have h1 := photon_inv_le' hC H (h := 3) (by decide) h0 (c3 E).1 ht hd.1 (hd.2.trans one_le_two)
    simp only [ite_true]
    calc _ ≤ (C * (‖lineMom E 3 x.1‖ ^ (-2 : ℤ) *
          ((1 + ‖lineMom E 3 x.1‖) ^ tiny * (1 + x.2) ^ (-tiny)))) * ∏ i, g i :=
          mul_le_mul h1 (Finset.prod_le_prod₀ (fun i _ => f0 _) fun i _ => fg _)
            (Finset.prod_nonneg fun i _ => f0 _) (by positivity)
      _ = _ := by
          simp only [hg, Finset.prod_mul_distrib, loopCore, ite_true, m3]
          ring

theorem inv_prod_lines (hf : Fit E w ph n s) (R : Fin 12 → ℝ) : (∏ i, R i ^ n (linesX i))⁻¹ =
    ((R 0)⁻¹ * (R 4)⁻¹) * (R 1)⁻¹ * ((R 2)⁻¹ * (R 5)⁻¹) * ((if ph then (R 3)⁻¹ else 1) *
      ∏ i : Fin 6, (R (Fin.natAdd 6 i) ^ n (linesX (Fin.natAdd 6 i)))⁻¹) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf.outer
  have e0 : linesX (Fin.castAdd 6 (0 : Fin 6)) = 0 := by decide
  have e1 : linesX (Fin.castAdd 6 (1 : Fin 6)) = 1 := by decide
  have e2 : linesX (Fin.castAdd 6 (2 : Fin 6)) = 2 := by decide
  have e3 : linesX (Fin.castAdd 6 (3 : Fin 6)) = 3 := by decide
  have e4 : linesX (Fin.castAdd 6 (4 : Fin 6)) = 4 := by decide
  have e5 : linesX (Fin.castAdd 6 (5 : Fin 6)) = 5 := by decide
  have h := Fin.prod_univ_add (a := 6) (b := 6) fun i : Fin 12 => R i ^ n (linesX i)
  rw [show ∏ i : Fin 12, R i ^ n (linesX i) = _ from h, mul_inv, ← mul_assoc]
  refine congrArg₂ _ ?_ (Finset.prod_inv_distrib _).symm
  rw [Fin.prod_univ_six, e0, e1, e2, e3, e4, e5, h0, h1, h2, h3, h4, h5]
  cases ph
  · simp only [Bool.false_eq_true, ite_false, pow_one, pow_zero, mul_inv, inv_one]
    change (R 0)⁻¹ * (R 1)⁻¹ * (R 2)⁻¹ * 1 * (R 4)⁻¹ * (R 5)⁻¹ = _
    ring
  · simp only [ite_true, pow_one, mul_inv]
    change (R 0)⁻¹ * (R 1)⁻¹ * (R 2)⁻¹ * (R 3)⁻¹ * (R 4)⁻¹ * (R 5)⁻¹ = _
    ring

/-- **The bound at a point** for one term of the coefficient. -/
theorem quotient_le (he : ElecWeight e) (hf : Fit E w ph n s) (hC : 1 ≤ C) (hm : 0 ≤ m)
    (H : LineBounds C E σ e R x) (ht : 0 ≤ x.2) (h0 : ∀ h : Fin 12, lineMom E h x.1 ≠ 0)
    {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    lenAt σ x (coefs E 0) ^ a * lenAt σ x (coefs E 2) ^ b *
      (∏ i : Fin 6, slotVal σ x E m (6 + i) ^ slotCount E s (6 + i)) *
        (∏ i, R i x ^ n (linesX i))⁻¹ ≤
    (16 * C ^ 10 * ∏ i, loopConst C m E n s i) * (model e E a b ph (leftPow E n s) x.1 *
      (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹ * (1 + x.2) ^ (-tiny)) := by
  have c2 : ∀ E : Fin 3, lineCoef E 0 2 = 0 ∧ lineCoef E 2 2 = 0 := by decide +kernel
  have hK : 0 ≤ ∏ i, loopConst C m E n s i :=
    Finset.prod_nonneg fun i _ => loopConst_nonneg hC hm i
  have p0 := outer_le he hC H (h := 0) (j := 4) (by decide) (c2 E).1 (h0 0) (H.pos 4)
    H.electron.1 ha
  have p2 := outer_le he hC H (h := 2) (j := 5) (by decide) (c2 E).2 (h0 2) (H.pos 5)
    H.electron.2 hb
  have p1 := photon_inv_le H (h := 1) (by decide) (h0 1)
  have p3 := loop_part_le hf hC hm H ht (h0 3)
  have hg : (∏ i, (1 + ‖x.1 i‖) ^ tiny) * (1 + ‖x.1 2‖) ^ tiny ≤
      growth E ph (leftPow E n s) x.1 := by
    refine growth_le ?_ ?_ x.1
    · have h1 : ∀ E, ∀ u ∈ loopPows E, ∃ i, i ≠ 5 ∧ u i ≠ 0 := by decide +kernel
      have h2 : ∀ u ∈ massPows, ∃ i, i ≠ 5 ∧ u i ≠ 0 := by decide +kernel
      have h3 := hf.left
      split_ifs at h3
      · exact h1 E _ h3
      · exact h2 _ h3
      · simp at h3
    · rintro rfl
      have h1 : ∀ u ∈ massPows, u 5 ≠ 0 := by decide +kernel
      have h3 := hf.left
      simp only [Bool.false_eq_true, ite_false] at h3
      split_ifs at h3
      · exact h1 _ h3
      · simp at h3
  have q0 := lenAt_nonneg σ x (coefs E 0)
  have q2 := lenAt_nonneg σ x (coefs E 2)
  have r (h) : 0 ≤ (R h x)⁻¹ := inv_nonneg.2 (H.pos h).le
  have o0 := outerCore_nonneg he a (lineMom E 0 x.1)
  have o2 := outerCore_nonneg he b (lineMom E 2 x.1)
  have ol := loopCore_nonneg E ph (leftPow E n s) x.1
  have hP : 0 < ∏ i, (1 + ‖x.1 i‖) ^ tiny := Finset.prod_pos fun i _ => by positivity
  set Q := (if ph then (R 3 x)⁻¹ else 1) * ∏ i : Fin 6, (slotVal σ x E m (6 + i) ^
    slotCount E s (6 + i) * (R (Fin.natAdd 6 i) x ^ n (linesX (Fin.natAdd 6 i)))⁻¹) with hQ
  have hQ0 : 0 ≤ Q := by
    refine mul_nonneg (by split_ifs <;> [exact r 3; exact zero_le_one]) ?_
    exact Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg (slotVal_nonneg σ x E hm _) _)
      (inv_nonneg.2 (pow_nonneg (H.pos _).le _))
  have hT : (1 + ‖x.1 2‖) ^ tiny ≤
      growth E ph (leftPow E n s) x.1 * (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hP, mul_comm]
    exact hg
  calc _ = (lenAt σ x (coefs E 0) ^ a * ((R 0 x)⁻¹ * (R 4 x)⁻¹)) * (R 1 x)⁻¹ *
        (lenAt σ x (coefs E 2) ^ b * ((R 2 x)⁻¹ * (R 5 x)⁻¹)) * Q := by
        rw [inv_prod_lines hf fun i => R i x, hQ, Finset.prod_mul_distrib]
        ring
    _ ≤ (4 * C ^ 4 * outerCore e a (lineMom E 0 x.1)) * (C * ‖lineMom E 1 x.1‖ ^ (-2 : ℤ)) *
        (4 * C ^ 4 * outerCore e b (lineMom E 2 x.1)) *
          (C * (∏ i, loopConst C m E n s i) * loopCore E ph (leftPow E n s) x.1 *
            ((1 + ‖x.1 2‖) ^ tiny * (1 + x.2) ^ (-tiny))) := by
        have := r 0; have := r 1; have := r 2; have := r 4; have := r 5
        gcongr
    _ ≤ (4 * C ^ 4 * outerCore e a (lineMom E 0 x.1)) * (C * ‖lineMom E 1 x.1‖ ^ (-2 : ℤ)) *
        (4 * C ^ 4 * outerCore e b (lineMom E 2 x.1)) *
          (C * (∏ i, loopConst C m E n s i) * loopCore E ph (leftPow E n s) x.1 *
            ((growth E ph (leftPow E n s) x.1 * (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹) *
              (1 + x.2) ^ (-tiny))) := by
        gcongr
    _ = _ := by
        rw [model_eq]
        ring

end Point

/-! ### The majorant -/

theorem LineBounds.mono {C C' : ℝ} (h : C ≤ C') {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}
    {R : Fin 12 → Point → ℝ} {x : Point} (he : ElecWeight e) (H : LineBounds C E σ e R x) :
    LineBounds C' E σ e R x := by
  have hl (h : Fin 12) : 0 ≤ lineSq E h x := by
    unfold lineSq
    positivity
  exact
    { photon := fun j hj => (H.photon j hj).trans (mul_le_mul_of_nonneg_right h (H.pos j).le)
      electron := ⟨H.electron.1.trans (mul_le_mul_of_nonneg_right h (he.nonneg _)),
        H.electron.2.trans (mul_le_mul_of_nonneg_right h (he.nonneg _))⟩
      loop := fun j hj => (H.loop j hj).trans (mul_le_mul_of_nonneg_right h (H.pos j).le)
      pos := H.pos
      outer := fun j hj => (H.outer j hj).trans (mul_le_mul_of_nonneg_right h (hl j))
      inner := fun j hj => (H.inner j hj).trans
        (mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one (hl j))) }

theorem outerPows_le : ∀ E, ∀ c ∈ outerPows E, c.1 ≤ 2 ∧ c.2 ≤ 2 := by decide +kernel

theorem isPattern_of_fit (hf : Fit E w ph n s) {a b : ℕ} (h : (a, b) ∈ outerPows E) :
    IsPattern E a b ph (leftPow E n s) := by
  refine ⟨h, ?_⟩
  have h1 := hf.left
  split_ifs at h1 ⊢ with h2 h3
  · exact h1
  · exact ⟨h3, h1⟩
  · simp at h1

theorem integrable_list_sum {α β : Type*} [MeasurableSpace β] {μ : Measure β} {f : α → β → ℝ} :
    ∀ l : List α, (∀ c ∈ l, Integrable (f c) μ) → Integrable (fun k => (l.map fun c => f c k).sum) μ
  | [], _ => by simp
  | c :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h c (by simp)).add (integrable_list_sum l fun c' hc' => h c' (by simp [hc']))

theorem list_sum_le {β : Type*} {A N : ℤ × β → ℝ} {B B' L D D' : ℝ} :
    ∀ l : List (ℤ × β), (∀ c ∈ l, A c * B * B' ≤ L * (N c * D * D')) →
      (l.map fun c => |(c.1 : ℝ)| * A c).sum * B * B' ≤
        L * ((l.map fun c => |(c.1 : ℝ)| * N c).sum * D * D')
  | [], _ => by simp
  | c :: l, h => by
    have h1 := list_sum_le l fun c' hc' => h c' (by simp [hc'])
    have h2 := mul_le_mul_of_nonneg_left (h c (by simp)) (abs_nonneg (c.1 : ℝ))
    simp only [List.map_cons, List.sum_cons]
    calc _ = |(c.1 : ℝ)| * (A c * B * B') + (l.map fun c => |(c.1 : ℝ)| * A c).sum * B * B' := by
          ring
      _ ≤ _ := add_le_add h2 h1
      _ = _ := by ring

/-- **The bound of a product at every point** by one integrable function, for bounds of the lines
with the number `C`. -/
theorem bound_of_lineBounds (he : ElecWeight e) (C M : ℝ) (h : IsTerm E w n s) :
    ∃ G : (Fin 4 → Fin 4 → ℝ) → ℝ, (∀ k, 0 ≤ G k) ∧
      Integrable (fun k => G k * ∏ i, (1 + ‖k i‖) ^ tiny) ∧
      ∀ (d m : ℝ), |d| ≤ 5 → |m| ≤ |M| + 1 → ∀ (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ)
        (R : Fin 12 → Point → ℝ) (x : Point), LineBounds C E σ e R x → 0 ≤ x.2 →
          (∀ h, lineMom E h x.1 ≠ 0) → ‖numer E w (d : ℂ) (m : ℂ) (gramAt σ 2 x) s‖ /
            ∏ i, R i x ^ n (linesX i) ≤ G x.1 * (1 + x.2) ^ (-tiny) := by
  obtain ⟨ph, hf⟩ := fit_of_isTerm h
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set m := |M| + 1 with hmd
  have hm0 : 0 ≤ m := by positivity
  obtain ⟨K, hK, hN⟩ := norm_numer_le hf (D := 5) hm0
  set l := (electronWords.getD w ([], [])).2 with hl
  set P := fun c : ℤ × List ℕ => outPow E (slotCount E s 0) (slotCount E s 2) c.2 with hP
  set L := 16 * C' ^ 10 * ∏ i, loopConst C' m E n s i with hL
  have hL0 : 0 ≤ L := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => loopConst_nonneg hC1 hm0 i)
  set S : (Fin 4 → Fin 4 → ℝ) → ℝ := fun k =>
    (l.map fun c => |(c.1 : ℝ)| * model e E (P c).1 (P c).2 ph (leftPow E n s) k).sum with hS
  have hS0 (k) : 0 ≤ S k := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    refine mul_nonneg (abs_nonneg _) ?_
    rw [model_eq]
    have h1 : 0 ≤ growth E ph (leftPow E n s) k := growth_nonneg _ _ _ _
    have := outerCore_nonneg he (P c).1 (lineMom E 0 k)
    have := outerCore_nonneg he (P c).2 (lineMom E 2 k)
    have := loopCore_nonneg E ph (leftPow E n s) k
    positivity
  have hp (k : Fin 4 → Fin 4 → ℝ) : 0 < ∏ i, (1 + ‖k i‖) ^ tiny :=
    Finset.prod_pos fun i _ => by positivity
  refine ⟨fun k => K * L * S k * (∏ i, (1 + ‖k i‖) ^ tiny)⁻¹, fun k => ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg hK hL0) (hS0 k)) (inv_nonneg.2 (hp k).le)
  · have h1 : Integrable S := by
      have h2 : ∀ c ∈ l, Integrable fun k =>
          |(c.1 : ℝ)| * model e E (P c).1 (P c).2 ph (leftPow E n s) k := fun c hc =>
        (integrable_model he (isPattern_of_fit hf (hf.out c hc))).const_mul _
      exact integrable_list_sum l h2
    refine (h1.const_mul (K * L)).congr (ae_of_all _ fun k => ?_)
    simp only
    rw [mul_assoc _ _ (∏ i, (1 + ‖k i‖) ^ tiny), inv_mul_cancel₀ (hp k).ne', mul_one]
  · intro d m' hd hm' σ R x h6 ht h7
    have H := h6.mono (le_max_left C 1) he
    have h8 : (0 : ℝ) ≤ (∏ i, R i x ^ n (linesX i))⁻¹ :=
      inv_nonneg.2 (Finset.prod_nonneg fun i _ => pow_nonneg (H.pos i).le _)
    have h1 : ‖(d : ℂ)‖ ≤ 5 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(m' : ℂ)‖ ≤ m := by rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (hN d m' σ x h1 h2) h8).trans ?_
    rw [mul_assoc K, show K * L * S x.1 * (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹ * (1 + x.2) ^ (-tiny) =
      K * (L * (S x.1 * (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹ * (1 + x.2) ^ (-tiny))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have key : ∀ c ∈ l, lenAt σ x (coefs E 0) ^ (P c).1 * lenAt σ x (coefs E 2) ^ (P c).2 *
        (∏ i : Fin 6, slotVal σ x E m (6 + i) ^ slotCount E s (6 + i)) *
          (∏ i, R i x ^ n (linesX i))⁻¹ ≤
        L * (model e E (P c).1 (P c).2 ph (leftPow E n s) x.1 *
          (∏ i, (1 + ‖x.1 i‖) ^ tiny)⁻¹ * (1 + x.2) ^ (-tiny)) := fun c hc =>
      quotient_le he hf hC1 hm0 H ht h7 (outerPows_le E _ (hf.out c hc)).1
        (outerPows_le E _ (hf.out c hc)).2
    exact list_sum_le l key

/-- **The majorant of a product.** `R` are lower bounds of the lines, which may depend on the loop
mass, and `n` are the powers of the lines. -/
theorem majorant_of_lineBounds {M : ℝ} (he : ElecWeight e)
    {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} {R : ℝ → Fin 12 → Point → ℝ} {C : ℝ}
    (h : IsTerm E w n s) (hR : ∀ᶠ m in 𝓝 M, ∀ᵐ x ∂halfSpace, LineBounds C E σ e (R m) x)
    {F : ℝ × ℝ → Point → ℂ}
    (hm : ∀ᶠ z in toFour ×ˢ 𝓝 M, AEStronglyMeasurable (F z) halfSpace)
    (hF : ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, ∀ᵐ x ∂halfSpace, ‖F z x‖ ≤
      ‖numer E w (z.1 : ℂ) (z.2 : ℂ) (gramAt σ 2 x) s‖ / ∏ i, R z.2 i x ^ n (linesX i)) :
    ∃ G δ, Majorant (toFour ×ˢ 𝓝 M) F G δ := by
  obtain ⟨G, -, hG, hb⟩ := bound_of_lineBounds he C M h
  refine ⟨G, tiny, by norm_num [tiny], hm, hG, ?_⟩
  have hd : ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, |z.1| < 5 := by
    have h1 : ∀ᶠ d : ℝ in 𝓝 4, |d| < 5 :=
      (continuous_abs.tendsto' 4 4 (by norm_num)).eventually_lt_const (by norm_num)
    exact tendsto_fst.eventually (h1.filter_mono nhdsWithin_le_nhds)
  have hM : ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, |z.2| < |M| + 1 :=
    tendsto_snd.eventually ((continuous_abs.tendsto M).eventually_lt_const (by linarith))
  filter_upwards [hd, hM, hF, tendsto_snd.eventually hR] with z h1 h2 h3 h4
  filter_upwards [h3, h4, ae_halfSpace (ae_all_iff.2 (ae_lineMom_ne_zero E))] with x h5 h6 h7
  exact h5.trans (hb z.1 z.2 h1.le h2.le σ (R z.2) x h6 h7.2.le h7.1)

end QED.FourLoop.LoopB.Link

end
