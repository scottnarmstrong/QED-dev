/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanSlot

/-!
# Group IV(c): the open line of a product

* `outMom`: the momenta `k₁, k₃, k₃ - k₁, r, k₁ + r, k₃ + r`;
* `weightF_le_cls`: the sizes of the factors of the open line;
* `outInv`: the inverse lines of a product without those of the closed loop;
* `outer_le`: **the open line and its lines are bounded by the factors of the six momenta**.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (lenAt lenAt_nonneg pathElec pathElec_nonneg sum_sq_le sq_norm_le_sum)

/-- The six momenta without the loop momentum. -/
def outMom (h : Fin 6) (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![k 0, k 1, k 1 - k 0, k 3, k 0 + k 3, k 1 + k 3] h

/-! ### The numerator -/

theorem len_photon_mom (h : Fin 13) (hh : h.val < 4) (x : Point) :
    lenAt path x (coefC h) ≤ 3 * ‖momOf (coefC h) x.1‖ := by
  have h1 := shift_photon_le h hh x.1
  have h3 : (coefC h 2 : ℝ) = 0 := by
    rw [coefC_two]
    have hl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  have h4 := sum_sq_le (momOf (coefC h) x.1)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [lenAt_sq_eq, h3]
  nlinarith [sq_nonneg ‖momOf (coefC h) x.1‖]

theorem len_electron_mom (h : Fin 13) (h4 : 4 ≤ h.val) (h8 : h.val ≤ 8) (x : Point) :
    lenAt path x (coefC h) ≤ 1 + 2 * ‖momOf (coefC h) x.1‖ := by
  have h1 := len_electron_le h h4 h8 x
  have h2 := sum_sq_le (momOf (coefC h) x.1)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [norm_nonneg (momOf (coefC h) x.1)]

/-- The size of a factor from the number of its momentum. -/
noncomputable def clsVal (k : Fin 4 → Fin 4 → ℝ) (c : ℕ) : ℝ :=
  if c < 6 then 1 + ‖outMom (Fin.ofNat 6 c) k‖
  else if c < 12 then ‖outMom (Fin.ofNat 6 (c - 6)) k‖ else 1

theorem clsVal_nonneg (k : Fin 4 → Fin 4 → ℝ) (c : ℕ) : 0 ≤ clsVal k c := by
  unfold clsVal
  split_ifs <;> positivity

theorem lens (x : Point) :
    (lenAt path x k₁ ≤ 3 * ‖x.1 0‖ ∧ lenAt path x k₃ ≤ 3 * ‖x.1 1‖ ∧
      lenAt path x rU ≤ 3 * ‖x.1 3‖) ∧ lenAt path x ext = 1 ∧
    (lenAt path x (ext + k₁) ≤ 1 + 2 * ‖x.1 0‖ ∧ lenAt path x (ext + k₃) ≤ 1 + 2 * ‖x.1 1‖ ∧
      lenAt path x (ext + rU) ≤ 1 + 2 * ‖x.1 3‖) ∧
    lenAt path x (ext + (k₁ + rU)) ≤ 1 + 2 * ‖x.1 0 + x.1 3‖ ∧
      lenAt path x (ext + (k₃ + rU)) ≤ 1 + 2 * ‖x.1 1 + x.1 3‖ := by
  have e : coefC 0 = k₁ ∧ coefC 2 = k₃ ∧ coefC 3 = rU ∧ coefC 4 = ext + k₁ ∧
      coefC 5 = ext + k₃ ∧ coefC 6 = ext + rU ∧ coefC 7 = ext + (k₁ + rU) ∧
      coefC 8 = ext + (k₃ + rU) := by decide
  obtain ⟨e0, e2, e3, e4, e5, e6, e7, e8⟩ := e
  have p (h : Fin 13) (hh : h.val < 4) := len_photon_mom h hh x
  have q (h : Fin 13) (h4 : 4 ≤ h.val) (h8 : h.val ≤ 8) := len_electron_mom h h4 h8 x
  simp only [momOf_coefC] at p q
  refine ⟨⟨e0 ▸ p 0 (by decide), e2 ▸ p 2 (by decide), e3 ▸ p 3 (by decide)⟩,
    LoopB.Link.lenAt_ext path x, ⟨e4 ▸ q 4 (by decide) (by decide),
      e5 ▸ q 5 (by decide) (by decide), e6 ▸ q 6 (by decide) (by decide)⟩,
    e7 ▸ q 7 (by decide) (by decide), e8 ▸ q 8 (by decide) (by decide)⟩

/-- The size of a factor. -/
theorem sizeF_le_cls (x : Point) {z : Factor Mom} (hz : cls z ≤ 12) :
    sizeF 1 (lenAt path x) z ≤ 3 * clsVal x.1 (cls z) := by
  obtain ⟨⟨a0, a1, a3⟩, ae, ⟨b0, b1, b3⟩, b4, b5⟩ := lens x
  have n0 := norm_nonneg (x.1 0)
  have n1 := norm_nonneg (x.1 1)
  have n3 := norm_nonneg (x.1 3)
  have n4 := norm_nonneg (x.1 0 + x.1 3)
  have n5 := norm_nonneg (x.1 1 + x.1 3)
  have c0 : clsVal x.1 0 = 1 + ‖x.1 0‖ := rfl
  have c1 : clsVal x.1 1 = 1 + ‖x.1 1‖ := rfl
  have c3 : clsVal x.1 3 = 1 + ‖x.1 3‖ := rfl
  have c4 : clsVal x.1 4 = 1 + ‖x.1 0 + x.1 3‖ := rfl
  have c5 : clsVal x.1 5 = 1 + ‖x.1 1 + x.1 3‖ := rfl
  have c6 : clsVal x.1 6 = ‖x.1 0‖ := rfl
  have c7 : clsVal x.1 7 = ‖x.1 1‖ := rfl
  have c9 : clsVal x.1 9 = ‖x.1 3‖ := rfl
  have c12 : clsVal x.1 12 = 1 := rfl
  rcases z with (v | q) | v
  · simp only [cls] at hz ⊢
    simp only [sizeF]
    split_ifs at hz ⊢ with h1 h2 h3 h4 h5 h6
    · rw [h1, c6]; exact a0
    · rw [h2, c7]; exact a1
    · rw [h3, c9]; exact a3
    · rw [h4, c12, ae]; norm_num
    · rw [h5, c0]; linarith
    · rw [h6, c1]; linarith
    · omega
  · simp only [cls, sizeF, c12]
    norm_num
  · simp only [cls] at hz ⊢
    simp only [sizeF]
    split_ifs at hz ⊢ with h1 h2 h3 h4 h5 h6 h7
    · rw [h1, c0]; linarith
    · rw [h2, c1]; linarith
    · rw [h3, c3]; linarith
    · rw [h4, c4]; linarith
    · rw [h5, c5]; linarith
    · rw [h6, c3]; linarith
    · rw [h7, c12, ae]; norm_num
    · omega

theorem weightF_le_cls (x : Point) : ∀ {w : List (Factor Mom)}, (∀ z ∈ w, cls z ≤ 12) →
    weightF 1 (lenAt path x) w ≤ 3 ^ w.length * ((w.map cls).map (clsVal x.1)).prod
  | [], _ => by simp [weightF]
  | z :: w, h => by
    have h1 := weightF_le_cls x (w := w) fun y hy => h y (by simp [hy])
    have h2 := sizeF_le_cls x (h z (by simp))
    have h3 := weightF_nonneg zero_le_one (lenAt_nonneg path x) w
    have h4 := clsVal_nonneg x.1 (cls z)
    have e : weightF 1 (lenAt path x) (z :: w) =
        sizeF 1 (lenAt path x) z * weightF 1 (lenAt path x) w := by simp [weightF]
    rw [e, List.map_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    refine (mul_le_mul h2 h1 h3 (by positivity)).trans_eq ?_
    ring

/-- The product of the sizes from the numbers of the momenta. -/
theorem prod_cls (k : Fin 4 → Fin 4 → ℝ) {l : List ℕ} (hl : ∀ c ∈ l, c ≤ 12) :
    (l.map (clsVal k)).prod = ∏ h : Fin 6, (1 + ‖outMom h k‖) ^ l.count h.val *
      ‖outMom h k‖ ^ l.count (6 + h.val) := by
  rw [Finset.prod_list_map_count, Finset.prod_subset (s₂ := Finset.range 13)
    (fun c hc => Finset.mem_range.2 (Nat.lt_succ_of_le (hl c (List.mem_toFinset.1 hc))))
    fun c _ hc => by
      rw [List.count_eq_zero.2 fun h => hc (List.mem_toFinset.2 h), pow_zero]]
  have c (h : Fin 6) : clsVal k h.val = 1 + ‖outMom h k‖ ∧ clsVal k (6 + h.val) = ‖outMom h k‖ := by
    fin_cases h <;> exact ⟨rfl, rfl⟩
  have c12 : clsVal k 12 = 1 := rfl
  have e : Finset.range 13 = Finset.range (6 + 6 + 1) := rfl
  rw [e, Finset.prod_range_succ, show 6 + 6 = 12 from rfl, c12, one_pow, mul_one,
    show Finset.range 12 = Finset.range (6 + 6) from rfl, Finset.prod_range_add,
    Finset.prod_range, Finset.prod_range, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ => by rw [(c h).1, (c h).2]

/-! ### The lines -/

/-- The lines without those of the closed loop. -/
def outLine : Fin 10 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12]

/-- The inverse lines of a product without those of the closed loop. -/
noncomputable def outInv (M : ℝ) (x : Point) (τ : List (Factor Mom) × Term) : ℝ :=
  ∏ i, ‖lineS M x 1 (outLine i)‖⁻¹ ^ τ.2.den.count (outLine i).val

theorem inv_line_photon (M : ℝ) (x : Point) (h : Fin 13) (hh : h.val < 4)
    (hx : momOf (coefC h) x.1 ≠ 0) :
    ‖lineS M x 1 h‖⁻¹ ≤ 3 * (‖momOf (coefC h) x.1‖ ^ 2)⁻¹ := by
  have h0 : 0 < ‖momOf (coefC h) x.1‖ := norm_pos_iff.2 hx
  have h1 := (le_re_photon (M := M) h hh x).trans (Complex.re_le_norm _)
  have h2 := sq_norm_le_sum (momOf (coefC h) x.1)
  rw [← lineS_one] at h1
  have h3 : ‖momOf (coefC h) x.1‖ ^ 2 / 3 ≤ ‖lineS M x 1 h‖ := by
    nlinarith [sq_nonneg ‖momOf (coefC h) x.1‖]
  refine (inv_anti₀ (by positivity) h3).trans_eq ?_
  rw [inv_div, div_eq_mul_inv]

theorem inv_line_of_re {M : ℝ} {x : Point} {h : Fin 13} {b : ℝ}
    (hp : 0 < ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re)
    (hb : (((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re)⁻¹ ≤ 2 * b) (h0 : 0 ≤ b) :
    ‖lineS M x 1 h‖⁻¹ ≤ 3 * b := by
  rw [lineS_one]
  have := (inv_anti₀ hp (Complex.re_le_norm _)).trans hb
  linarith

theorem inv_line_low (M : ℝ) (x : Point) :
    ‖lineS M x 1 12‖⁻¹ ≤ 3 * ((1 + ‖x.1 3‖) ^ 2)⁻¹ := by
  have h1 := (le_re_low (M := M) x).trans (Complex.re_le_norm _)
  have h2 := sq_norm_le_sum (x.1 3)
  rw [← lineS_one] at h1
  have h3 : (1 + ‖x.1 3‖) ^ 2 / 3 ≤ ‖lineS M x 1 12‖ := by nlinarith [sq_nonneg (‖x.1 3‖ - 1)]
  refine (inv_anti₀ (by positivity) h3).trans_eq ?_
  rw [inv_div, div_eq_mul_inv]

/-- **The bounds of the inverse lines** of the open line. -/
theorem inv_lines (M : ℝ) (x : Point) (hx : ∀ h, outMom h x.1 ≠ 0) :
    (‖lineS M x 1 0‖⁻¹ ≤ 3 * (‖outMom 0 x.1‖ ^ 2)⁻¹ ∧
      ‖lineS M x 1 1‖⁻¹ ≤ 3 * (‖outMom 2 x.1‖ ^ 2)⁻¹ ∧
      ‖lineS M x 1 2‖⁻¹ ≤ 3 * (‖outMom 1 x.1‖ ^ 2)⁻¹ ∧
      ‖lineS M x 1 3‖⁻¹ ≤ 3 * (‖outMom 3 x.1‖ ^ 2)⁻¹) ∧
    (‖lineS M x 1 4‖⁻¹ ≤ 3 * pathElec (outMom 0 x.1) ∧
      ‖lineS M x 1 5‖⁻¹ ≤ 3 * pathElec (outMom 1 x.1) ∧
      ‖lineS M x 1 6‖⁻¹ ≤ 3 * pathElec (outMom 3 x.1) ∧
      ‖lineS M x 1 7‖⁻¹ ≤ 3 * pathElec (outMom 4 x.1) ∧
      ‖lineS M x 1 8‖⁻¹ ≤ 3 * pathElec (outMom 5 x.1)) ∧
    ‖lineS M x 1 12‖⁻¹ ≤ 3 * ((1 + ‖outMom 3 x.1‖) ^ 2)⁻¹ := by
  have p (h : Fin 13) (hh : h.val < 4) := inv_line_photon M x h hh
  simp only [momOf_coefC] at p
  have pos (h : Fin 3) (hh : x.1 (elecIx h) ≠ 0) :
      0 < ((formU M).lineAt (gramAt pathC 2 x) (linesU (elecLine h))).re :=
    (add_pos_of_pos_of_nonneg (LoopB.Link.sum_sq_pos hh)
      (half_nonneg (LoopB.Link.len_nonneg _))).trans_le (le_re_electron h x)
  have pos' (h : Fin 2) (hh : x.1 (pairIx h) + x.1 3 ≠ 0) :
      0 < ((formU M).lineAt (gramAt pathC 2 x) (linesU (pairLine h))).re :=
    (add_pos_of_pos_of_nonneg (LoopB.Link.sum_sq_pos hh)
      (add_nonneg (half_nonneg (LoopB.Link.len_nonneg _))
        (half_nonneg (LoopB.Link.len_nonneg _)))).trans_le (le_re_pair h x)
  have q (h : Fin 3) (hh : x.1 (elecIx h) ≠ 0) :=
    inv_line_of_re (pos h hh) (inv_re_electron_le h x hh) (pathElec_nonneg _)
  have q' (h : Fin 2) (hh : x.1 (pairIx h) + x.1 3 ≠ 0) :=
    inv_line_of_re (pos' h hh) (inv_re_pair_le h x hh) (pathElec_nonneg _)
  exact ⟨⟨p 0 (by decide) (hx 0), p 1 (by decide) (hx 2), p 2 (by decide) (hx 1),
    p 3 (by decide) (hx 3)⟩, ⟨q 0 (hx 0), q 1 (hx 1), q 2 (hx 3), q' 0 (hx 4), q' 1 (hx 5)⟩,
    inv_line_low M x⟩

/-- **The open line of a product** is bounded by the factors of the six momenta. -/
theorem outer_le {τ : List (Factor Mom) × Term} (F : Facts τ) : ∃ C, 0 ≤ C ∧
    ∀ (M : ℝ) (x : Point), (∀ h, outMom h x.1 ≠ 0) →
      weightF 1 (lenAt path x) τ.2.word * outInv M x τ ≤
        C * ∏ h, slotVal (rawOf τ h) (outMom h x.1) := by
  set N : ℕ := ∑ i, τ.2.den.count (outLine i).val with hN
  refine ⟨3 ^ τ.2.word.length * 3 ^ N, by positivity, fun M x hx => ?_⟩
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7, a8⟩, a12⟩ := inv_lines M x hx
  have h13 : τ.2.den.count 13 = 0 := List.count_eq_zero.2 fun h => by
    have := F.den 13 h
    omega
  have h1 := weightF_le_cls x F.cls_ne
  rw [prod_cls x.1 (fun c hc => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
    exact F.cls_ne z hz)] at h1
  set b : Fin 10 → ℝ := ![(‖outMom 0 x.1‖ ^ 2)⁻¹, (‖outMom 2 x.1‖ ^ 2)⁻¹,
    (‖outMom 1 x.1‖ ^ 2)⁻¹, (‖outMom 3 x.1‖ ^ 2)⁻¹, pathElec (outMom 0 x.1),
    pathElec (outMom 1 x.1), pathElec (outMom 3 x.1), pathElec (outMom 4 x.1),
    pathElec (outMom 5 x.1), ((1 + ‖outMom 3 x.1‖) ^ 2)⁻¹] with hb
  have h2 : ∀ i, ‖lineS M x 1 (outLine i)‖⁻¹ ≤ 3 * b i := by
    intro i
    fin_cases i
    exacts [a0, a1, a2, a3, a4, a5, a6, a7, a8, a12]
  have h3 : outInv M x τ ≤ 3 ^ N * ∏ i, b i ^ τ.2.den.count (outLine i).val := by
    rw [hN, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h2 i) _
  have h4 : 0 ≤ outInv M x τ := Finset.prod_nonneg fun i _ => by positivity
  refine (mul_le_mul h1 h3 h4 (by positivity)).trans_eq ?_
  have e : (∏ h : Fin 6, (1 + ‖outMom h x.1‖) ^ (τ.2.word.map cls).count h.val *
      ‖outMom h x.1‖ ^ (τ.2.word.map cls).count (6 + h.val)) *
        ∏ i, b i ^ τ.2.den.count (outLine i).val =
      ∏ h, slotVal (rawOf τ h) (outMom h x.1) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, slotVal, rawOf]
    simp only [hb, outLine, photonNo, elecNo, lowNo, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_one, Fin.val_zero, Fin.val_succ]
    norm_num [h13]
    ring
  rw [← e]
  ring

end QED.FourLoop.LoopC

end
