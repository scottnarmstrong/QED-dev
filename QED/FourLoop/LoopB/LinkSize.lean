/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimLimit
public import QED.DimReg.FormalTraceBound
public import QED.FourLoop.LoopB.LinkPattern
public import QED.FourLoop.LoopB.PathElectron

/-!
# Group IV(b): the sizes of the numerators and of the lines

* `lenAt`: the length of a combination of the momenta; `norm_dotOf_le`: the scalar products are at
  most the product of the lengths;
* `weightF_le`: the product of the sizes of the factors of a word is at most the product of the
  sizes of the lines, with the numbers of factors as powers;
* `photon_inv_le`, `photon_inv_le'`, `line_le`, `line_le'`: the bounds of a photon and of a line of
  the closed loop with its numerators, from `LineBounds`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopB.Link

/-! ### Real numbers -/

/-- The gain of a small power of `t`. -/
theorem div_sq_add_le {a t s : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    (a ^ 2 + t ^ 2)⁻¹ ≤ a ^ (-2 : ℤ) * ((1 + a) ^ s * (1 + t) ^ (-s)) := by
  have h1 : a ^ 2 / (a ^ 2 + t ^ 2) ≤ ((1 + a) / (1 + t)) ^ s := by
    rcases le_total t a with h | h
    · refine (div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)).trans ?_
      exact Real.one_le_rpow ((one_le_div (by positivity)).2 (by linarith)) hs
    · have h2 : 0 < t := ha.trans_le h
      have h3 : a / t ≤ (1 + a) / (1 + t) := by
        rw [div_le_div_iff₀ h2 (by positivity)]; nlinarith
      have h4 : a / t ≤ 1 := (div_le_one h2).2 h
      calc a ^ 2 / (a ^ 2 + t ^ 2) ≤ a ^ 2 / t ^ 2 := by gcongr; nlinarith [sq_nonneg a]
        _ = (a / t) ^ (2 : ℝ) := by rw [Real.rpow_two, div_pow]
        _ ≤ (a / t) ^ s := Real.rpow_le_rpow_of_exponent_ge (by positivity) h4 hs2
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 hs
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by positivity)
    (by positivity)]
  calc (a ^ 2 + t ^ 2)⁻¹ = a ^ (-2 : ℤ) * (a ^ 2 / (a ^ 2 + t ^ 2)) := by
        rw [zpow_neg, show a ^ (2 : ℤ) = a ^ 2 from zpow_ofNat _ 2]; field_simp
    _ ≤ _ := by gcongr

/-- A line of the closed loop with its numerators. -/
theorem loop_le {C m r R y a : ℝ} {k n : ℕ} (hC : 1 ≤ C) (hm : 0 ≤ m) (hr0 : 0 ≤ r) (hy : 1 ≤ y)
    (hr : r ^ 2 ≤ C * y ^ 2) (hR : y ^ 2 ≤ C * R) (ha : 0 ≤ a) (hay : 1 + a ≤ 2 * y)
    (hk : k ≤ 2 * n) : (m + r) ^ k * (R ^ n)⁻¹ ≤
      (m + C) ^ k * C ^ n * 2 ^ (2 * n - k) * ((1 + a) ^ (2 * n - k))⁻¹ := by
  have hy0 : 0 < y := by linarith
  have hR0 : 0 < R := by
    by_contra h
    nlinarith [mul_nonneg (by linarith : 0 ≤ C) (neg_nonneg.2 (not_lt.1 h)), sq_pos_of_pos hy0]
  have h1 : r ≤ C * y := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg y, mul_le_mul_of_nonneg_right (show C ≤ C ^ 2 by nlinarith)
      (sq_nonneg y)]
  have h2 : m + r ≤ (m + C) * y := by nlinarith
  have h3 : (R ^ n)⁻¹ ≤ C ^ n * (y ^ (2 * n))⁻¹ := by
    rw [pow_mul, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hR n
  calc _ ≤ ((m + C) * y) ^ k * (C ^ n * (y ^ (2 * n))⁻¹) := by gcongr
    _ = (m + C) ^ k * C ^ n * (y ^ (2 * n - k))⁻¹ := by
        rw [mul_pow, show y ^ (2 * n) = y ^ k * y ^ (2 * n - k) by rw [← pow_add]; congr 1; omega]
        field_simp
    _ ≤ (m + C) ^ k * C ^ n * (2 ^ (2 * n - k) * ((1 + a) ^ (2 * n - k))⁻¹) := by
        gcongr
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hay _
    _ = _ := by ring

/-! ### The numerator -/

section Numer

variable (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (x : Point)

/-- The component of a combination of the momenta. -/
noncomputable def compAt (v : Mom) (μ : Fin 5) : ℂ := ∑ a, (v a : ℂ) * momAt σ 2 x a μ

/-- The length of a combination of the momenta. -/
noncomputable def lenAt (v : Mom) : ℝ := √(∑ μ, ‖compAt σ x v μ‖ ^ 2)

theorem lenAt_nonneg (v : Mom) : 0 ≤ lenAt σ x v := Real.sqrt_nonneg _

theorem lenAt_sq (v : Mom) : lenAt σ x v ^ 2 = ∑ μ, ‖compAt σ x v μ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem lenAt_neg (v : Mom) : lenAt σ x (-v) = lenAt σ x v := by
  simp [lenAt, compAt, Finset.sum_neg_distrib]

theorem dotOf_gramAt (v w : Mom) :
    dotOf (gramAt σ 2 x) v w = ∑ μ, compAt σ x v μ * compAt σ x w μ := by
  simp only [dotOf, gramAt, compAt, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem norm_dotOf_le (v w : Mom) :
    ‖dotOf (gramAt σ 2 x) v w‖ ≤ lenAt σ x v * lenAt σ x w := by
  rw [dotOf_gramAt]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem lenAt_ext : lenAt σ x ext = 1 := by
  have h : momAt σ 2 x 4 = ![-Complex.I, 0, 0, 0, 0] :=
    Fin.snoc_last (α := fun _ => Fin 5 → ℂ) _ _
  simp [lenAt, compAt, ext, Fin.sum_univ_five, h]

theorem lenAt_coefs (E : Fin 3) (h : Fin 12) :
    lenAt σ x (coefs E h) ^ 2 = ∑ μ, ‖lineVal σ E h x μ‖ ^ 2 := lenAt_sq _ _ _

/-- The size of the factors of a line. -/
noncomputable def slotVal (E : Fin 3) (m : ℝ) (h : ℕ) : ℝ :=
  if h' : h < 12 then (if h < 6 then 0 else m) + lenAt σ x (coefs E ⟨h, h'⟩) else 1

theorem slotVal_nonneg (E : Fin 3) {m : ℝ} (hm : 0 ≤ m) (h : ℕ) : 0 ≤ slotVal σ x E m h := by
  unfold slotVal
  split_ifs
  · exact add_nonneg le_rfl (lenAt_nonneg _ _ _)
  · exact add_nonneg hm (lenAt_nonneg _ _ _)
  · exact zero_le_one

theorem lenAt_of_lineOf {E : Fin 3} {v : Mom} (h : lineOf E v ≠ 13) :
    ∃ i : Fin 12, lineOf E v = i ∧ lenAt σ x v = lenAt σ x (coefs E i) := by
  obtain ⟨i, h1, h2⟩ := lineOf_spec h
  refine ⟨i, h1, ?_⟩
  rcases h2 with h2 | h2
  · rw [h2]
  · rw [h2, lenAt_neg]

theorem sizeF_le_slotVal {E : Fin 3} {m : ℝ} (hm : 0 ≤ m) {z : Factor Mom} (h : slot E z ≠ 13) :
    sizeF m (lenAt σ x) z ≤ slotVal σ x E m (slot E z) := by
  rcases z with (v | q) | v
  · by_cases h1 : v = ext
    · subst h1
      simp [sizeF, slot, slotVal, lenAt_ext]
    · simp only [slot, h1, ite_false] at h ⊢
      obtain ⟨i, h2, h3⟩ := lenAt_of_lineOf σ x h
      rw [h2, slotVal, dite_eq_left i.2, sizeF, h3]
      split_ifs <;> linarith
  · simp [sizeF, slot, slotVal]
  · have h6 : 6 ≤ lineOf E v := by by_contra h6; simp [slot, h6] at h
    simp only [slot, h6, ite_true] at h ⊢
    obtain ⟨i, h2, h3⟩ := lenAt_of_lineOf σ x h
    rw [h2] at h6 ⊢
    rw [slotVal, dite_eq_left i.2, sizeF, h3, ite_eq_right (by omega)]

theorem weightF_le {E : Fin 3} {m : ℝ} (hm : 0 ≤ m) :
    ∀ s : List (Factor Mom), (∀ z ∈ s, slot E z ≠ 13) → weightF m (lenAt σ x) s ≤
      ∏ h ∈ Finset.range 13, slotVal σ x E m h ^ slotCount E s h
  | [], _ => by simp [weightF, slotCount]
  | z :: s, h => by
    have h1 := weightF_le hm s fun y hy => h y (by simp [hy])
    have h2 := sizeF_le_slotVal σ x hm (h z (by simp))
    have h3 : slot E z ∈ Finset.range 13 := by
      have : slot E z ≤ 13 := by
        have hl (v : Mom) : lineOf E v ≤ 13 := by
          by_cases h4 : lineOf E v = 13
          · exact h4.le
          · obtain ⟨i, h5, -⟩ := lenAt_of_lineOf σ x h4; omega
        rcases z with (v | q) | v
        · simp only [slot]; split_ifs <;> [omega; exact hl v]
        · simp [slot]
        · simp only [slot]; split_ifs <;> [exact hl v; omega]
      have := h z (by simp)
      simp; omega
    have h4 : ∏ h ∈ Finset.range 13, slotVal σ x E m h ^ slotCount E (z :: s) h =
        slotVal σ x E m (slot E z) * ∏ h ∈ Finset.range 13,
          slotVal σ x E m h ^ slotCount E s h := by
      rw [← Finset.mul_prod_erase _ _ h3, ← Finset.mul_prod_erase _ _ h3, ← mul_assoc]
      congr 1
      · simp [slotCount, pow_succ, mul_comm]
      · refine Finset.prod_congr rfl fun h hh => ?_
        have := (Finset.mem_erase.1 hh).1
        simp [slotCount, this.symm]
    rw [h4, weightF, List.map_cons, List.prod_cons]
    exact mul_le_mul h2 h1 (weightF_nonneg hm (lenAt_nonneg σ x) s) (slotVal_nonneg σ x E hm _)

end Numer



/-! ### The product of the bounds -/

section Product

variable {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} {E : Fin 3} {C : ℝ} {e : (Fin 4 → ℝ) → ℝ}
  {R : Fin 12 → Point → ℝ} {x : Point}

theorem sum_sq_le (v : Fin 4 → ℝ) : ∑ μ, v μ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h (μ : Fin 4) : v μ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v μ) 2
  calc _ ≤ ∑ _μ : Fin 4, ‖v‖ ^ 2 := Finset.sum_le_sum fun μ _ => h μ
    _ = _ := by simp

theorem lineSq_ge (E : Fin 3) (h : Fin 12) (x : Point) :
    ‖lineMom E h x.1‖ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 ≤ lineSq E h x :=
  add_le_add_left (sq_norm_le_sum _) _

/-- The sizes of the two outer momenta. -/
theorem lenAt_outer (hC : 1 ≤ C) (H : LineBounds C E σ e R x) {h : Fin 12} (h4 : h.val < 4)
    (h2 : lineCoef E h 2 = 0) : lenAt σ x (coefs E h) ≤ 2 * C * ‖lineMom E h x.1‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [lenAt_coefs]
  refine (H.outer h h4).trans ?_
  have h1 : lineSq E h x ≤ 4 * ‖lineMom E h x.1‖ ^ 2 := by
    simpa [lineSq, h2] using sum_sq_le (lineMom E h x.1)
  nlinarith [sq_nonneg ‖lineMom E h x.1‖, mul_le_mul_of_nonneg_right
    (show C ≤ C ^ 2 by nlinarith) (sq_nonneg ‖lineMom E h x.1‖)]

/-- The photons without the additional component. -/
theorem photon_inv_le (H : LineBounds C E σ e R x) {h : Fin 12} (h4 : h.val < 4)
    (h0 : lineMom E h x.1 ≠ 0) : (R h x)⁻¹ ≤ C * ‖lineMom E h x.1‖ ^ (-2 : ℤ) := by
  have h1 : 0 < ‖lineMom E h x.1‖ := norm_pos_iff.2 h0
  have h2 := H.pos h
  have h3 := (lineSq_ge E h x).trans (H.photon h h4)
  rw [zpow_neg, show ‖lineMom E h x.1‖ ^ (2 : ℤ) = ‖lineMom E h x.1‖ ^ 2 from zpow_ofNat _ 2,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2 (by positivity)]
  nlinarith [sq_nonneg (lineCoef E h 2 * x.2 : ℝ)]

/-- The inner photon, with a small power of the additional component. -/
theorem photon_inv_le' (hC : 1 ≤ C) (H : LineBounds C E σ e R x) {h : Fin 12} (h4 : h.val < 4)
    (h0 : lineMom E h x.1 ≠ 0) (h2 : lineCoef E h 2 ^ 2 = 1) (ht : 0 ≤ x.2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ2 : δ ≤ 2) : (R h x)⁻¹ ≤ C * (‖lineMom E h x.1‖ ^ (-2 : ℤ) *
      ((1 + ‖lineMom E h x.1‖) ^ δ * (1 + x.2) ^ (-δ))) := by
  have h1 : 0 < ‖lineMom E h x.1‖ := norm_pos_iff.2 h0
  have hr := H.pos h
  have h3 := (lineSq_ge E h x).trans (H.photon h h4)
  have h5 : (lineCoef E h 2 * x.2 : ℝ) ^ 2 = x.2 ^ 2 := by
    rw [mul_pow, show ((lineCoef E h 2 : ℤ) : ℝ) ^ 2 = 1 by exact_mod_cast h2, one_mul]
  rw [h5] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_sq_add_le h1 ht hδ hδ2) (by linarith))
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hr (by positivity)]
  linarith

/-- The size of a line of the closed loop. -/
noncomputable def loopSize (E : Fin 3) (h : Fin 12) (x : Point) : ℝ := √(1 + lineSq E h x)

theorem loopSize_sq (E : Fin 3) (h : Fin 12) (x : Point) :
    loopSize E h x ^ 2 = 1 + lineSq E h x :=
  Real.sq_sqrt (by
    have := lineSq_ge E h x
    nlinarith [sq_nonneg ‖lineMom E h x.1‖, sq_nonneg (lineCoef E h 2 * x.2 : ℝ)])

theorem one_le_loopSize (E : Fin 3) (h : Fin 12) (x : Point) : 1 ≤ loopSize E h x := by
  refine Real.one_le_sqrt.2 ?_
  have := lineSq_ge E h x
  nlinarith [sq_nonneg ‖lineMom E h x.1‖, sq_nonneg (lineCoef E h 2 * x.2 : ℝ)]

theorem le_loopSize (E : Fin 3) (h : Fin 12) (x : Point) :
    1 + ‖lineMom E h x.1‖ ≤ 2 * loopSize E h x := by
  have h1 := loopSize_sq E h x
  have h2 := one_le_loopSize E h x
  have h3 := lineSq_ge E h x
  have : ‖lineMom E h x.1‖ ≤ loopSize E h x := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg (lineCoef E h 2 * x.2 : ℝ)]
  linarith

/-- The size of a line with the additional component. -/
theorem le_loopSize' {E : Fin 3} {h : Fin 12} (h2 : lineCoef E h 2 ^ 2 = 1) (x : Point) :
    1 + x.2 ≤ 2 * loopSize E h x := by
  have h1 := loopSize_sq E h x
  have h4 := one_le_loopSize E h x
  have h3 := lineSq_ge E h x
  have h5 : (lineCoef E h 2 * x.2 : ℝ) ^ 2 = x.2 ^ 2 := by
    rw [mul_pow, show ((lineCoef E h 2 : ℤ) : ℝ) ^ 2 = 1 by exact_mod_cast h2, one_mul]
  have : x.2 ≤ loopSize E h x := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg ‖lineMom E h x.1‖]
  linarith

/-- A line of the closed loop with its numerators. -/
theorem line_le (hC : 1 ≤ C) {m : ℝ} (hm : 0 ≤ m) (H : LineBounds C E σ e R x) {h : Fin 12}
    (h6 : 6 ≤ h.val) {k n : ℕ} (hk : k ≤ 2 * n) :
    slotVal σ x E m h ^ k * (R h x ^ n)⁻¹ ≤
      (m + C) ^ k * C ^ n * 2 ^ (2 * n - k) * ((1 + ‖lineMom E h x.1‖) ^ (2 * n - k))⁻¹ := by
  have h1 : slotVal σ x E m h = m + lenAt σ x (coefs E h) := by
    rw [slotVal, dite_eq_left h.2, ite_eq_right (by omega)]
  rw [h1]
  refine loop_le hC hm (lenAt_nonneg _ _ _) (one_le_loopSize E h x) ?_ ?_ (norm_nonneg _)
    (le_loopSize E h x) hk
  · rw [lenAt_coefs, loopSize_sq]; exact H.inner h h6
  · rw [loopSize_sq]; exact H.loop h h6

/-- The same, with a small power of the additional component. -/
theorem line_le' (hC : 1 ≤ C) {m : ℝ} (hm : 0 ≤ m) (H : LineBounds C E σ e R x) {h : Fin 12}
    (h6 : 6 ≤ h.val) (h2 : lineCoef E h 2 ^ 2 = 1) (ht : 0 ≤ x.2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {k n : ℕ} (hk : k < 2 * n) :
    slotVal σ x E m h ^ k * (R h x ^ n)⁻¹ ≤ (m + C) ^ k * C ^ n * 2 ^ (2 * n - k) *
      (((1 + ‖lineMom E h x.1‖) ^ (2 * n - k))⁻¹ *
        ((1 + ‖lineMom E h x.1‖) ^ δ * (1 + x.2) ^ (-δ))) := by
  set a := ‖lineMom E h x.1‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set y := loopSize E h x with hy
  have hy1 : 1 ≤ y := one_le_loopSize E h x
  have hy0 : 0 < y := by linarith
  have h1 : slotVal σ x E m h = m + lenAt σ x (coefs E h) := by
    rw [slotVal, dite_eq_left h.2, ite_eq_right (by omega)]
  have h3 := loop_le (a := 2 * y - 1) (k := k) (n := n) (y := y) (R := R h x) hC hm
    (lenAt_nonneg σ x (coefs E h)) hy1 (by rw [lenAt_coefs, loopSize_sq]; exact H.inner h h6)
    (by rw [loopSize_sq]; exact H.loop h h6) (by linarith) (by linarith) hk.le
  rw [← h1, show 1 + (2 * y - 1) = 2 * y by ring] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set u := 2 * n - k with hu
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have e1 {b : ℝ} (hb : 0 < b) : (b ^ u)⁻¹ = b ^ (δ - u) * b ^ (-δ) := by
    rw [← Real.rpow_add hb, show δ - u + -δ = -(u : ℝ) by ring, Real.rpow_neg hb.le,
      Real.rpow_natCast]
  have e2 : ((1 + a) ^ u)⁻¹ * (1 + a) ^ δ = (1 + a) ^ (δ - u) := by
    rw [e1 (by positivity), mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel,
      Real.rpow_zero, mul_one]
  rw [e1 (by positivity), ← mul_assoc, e2]
  have b1 : (2 * y) ^ (δ - u) ≤ (1 + a) ^ (δ - u) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (le_loopSize E h x) (by linarith)
  have b2 : (2 * y) ^ (-δ) ≤ (1 + x.2) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (le_loopSize' h2 x) (by linarith)
  gcongr

end Product

end QED.FourLoop.LoopB.Link

end
