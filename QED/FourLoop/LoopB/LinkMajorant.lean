/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkCheck0
public import QED.FourLoop.LoopB.LinkCheck1
public import QED.FourLoop.LoopB.LinkCheck2
public import QED.FourLoop.LoopB.LinkFacts
public import QED.FourLoop.LoopB.LinkSize

/-!
# Group IV(b): the bound of a product by the products of the powers of the lines

* `fit_of_isTerm`: every product of the integrand satisfies the conditions `Fit`;
* `growth_le`: small powers of the loop momenta and of the additional component are at most the
  additional growth of the lines in `model`;
* `norm_numer_le`: the numerator is at most a constant times the sizes of the lines.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)}

theorem subCheck_all : ∀ (E : Fin 3) (w : Fin 27), subCheck E w = true
  | 0 => subCheck_zero
  | 1 => subCheck_one
  | 2 => subCheck_two

/-- Every product of the integrand satisfies the conditions. -/
theorem fit_of_isTerm (h : IsTerm E w n s) : ∃ ph, Fit E w ph n s := by
  rcases h with ⟨p, hp, hs, rfl⟩ | ⟨rfl, p, hp, rfl, rfl⟩
  · refine ⟨true, ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have h1 := of_decide_eq_true (subCheck_all E w) p.vert p.fst p.snd p.swap
      (Finset.mem_filter.1 hp).2
    exact fit_of_checkOne (ph := true) (List.all_eq_true.1 h1 t ht)
  · refine ⟨false, ?_⟩
    have h1 := of_decide_eq_true (massCheck_all w) p.fst p.snd p.ins p.swap
      (Finset.mem_filter.1 hp).2
    exact fit_of_checkOne (ph := false) h1

/-! ### The growth -/

/-- The momenta of the lines `0`, `2`, `3`, `11` are `k₀`, `k₁`, `k₂`, `k₂`. -/
theorem lineMom_single (E : Fin 3) (k : Fin 4 → Fin 4 → ℝ) : lineMom E 0 k = k 0 ∧
    lineMom E 2 k = k 1 ∧ lineMom E 3 k = k 2 ∧ lineMom E 11 k = k 2 := by
  have h : ∀ E : Fin 3, (∀ i : Fin 4, lineCoef E 0 i.castSucc = if i = 0 then 1 else 0) ∧
      (∀ i : Fin 4, lineCoef E 2 i.castSucc = if i = 1 then 1 else 0) ∧
      (∀ i : Fin 4, lineCoef E 3 i.castSucc = if i = 2 then 1 else 0) ∧
      ∀ i : Fin 4, lineCoef E 11 i.castSucc = if i = 2 then 1 else 0 := by
    decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := h E
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lineMom, h0]
  · simp [lineMom, h1]
  · simp [lineMom, h2]
  · simp [lineMom, h3]

/-- The momentum `k₃` from a line of the loop. -/
theorem norm_three_le (E : Fin 3) (i : Fin 6) (hi : i ≠ 5) (k : Fin 4 → Fin 4 → ℝ) :
    ‖k 3‖ ≤ ‖lineMom E (Fin.natAdd 6 i) k‖ + ‖k 0‖ + ‖k 1‖ + ‖k 2‖ := by
  have h : ∀ (E : Fin 3) (i : Fin 6), i ≠ 5 →
      (lineCoef E (Fin.natAdd 6 i) (Fin.castSucc 3)).natAbs = 1 ∧
      (lineCoef E (Fin.natAdd 6 i) (Fin.castSucc 0)).natAbs ≤ 1 ∧
      (lineCoef E (Fin.natAdd 6 i) (Fin.castSucc 1)).natAbs ≤ 1 ∧
      (lineCoef E (Fin.natAdd 6 i) (Fin.castSucc 2)).natAbs ≤ 1 := by
    decide +kernel
  obtain ⟨h3, h0, h1, h2⟩ := h E i hi
  set c := fun j : Fin 4 => lineCoef E (Fin.natAdd 6 i) j.castSucc with hc
  have hn (j : Fin 4) (hj : (c j).natAbs ≤ 1) : ‖(c j : ℝ) • k j‖ ≤ ‖k j‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
    have : (((c j).natAbs : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hj
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have h4 : ‖k 3‖ = ‖(c 3 : ℝ) • k 3‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
      show (c 3).natAbs = 1 from h3]
    simp
  have h5 : (c 3 : ℝ) • k 3 = lineMom E (Fin.natAdd 6 i) k - (c 0 : ℝ) • k 0 - (c 1 : ℝ) • k 1 -
      (c 2 : ℝ) • k 2 := by
    rw [lineMom, Fin.sum_univ_four]
    simp only [hc]
    abel
  rw [h4, h5]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl (hn 0 h0))) (hn 1 h1))) (hn 2 h2))

/-- The additional growth of the lines in `model`. -/
noncomputable def growth (E : Fin 3) (ph : Bool) (u : Fin 6 → ℕ) (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 + ‖lineMom E 0 k‖) ^ slack * (1 + ‖lineMom E 2 k‖) ^ slack *
    (if ph then (1 + ‖lineMom E 3 k‖) ^ slack else 1) *
      ∏ i : Fin 6, if u i = 0 then 1 else (1 + ‖lineMom E (Fin.natAdd 6 i) k‖) ^ slack

/-- The small power. -/
noncomputable def tiny : ℝ := 1 / 400

theorem prod_le_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ} (hf : ∀ j, 1 ≤ f j)
    (T : Finset ι) : ∏ j ∈ T, f j ≤ ∏ j, f j := by
  have h1 : 1 ≤ ∏ j ∈ Finset.univ \ T, f j := Finset.prod_induction f (1 ≤ ·)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun j _ => hf j
  rw [← Finset.prod_sdiff (Finset.subset_univ T)]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => zero_le_one.trans (hf j)) h1

theorem growth_aux {a b c d v A B C V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : a * a ≤ A) (h1 : b * b ≤ B) (h2 : c * c * c ≤ C) (h3 : v ≤ V)
    (h : d ≤ v * a * b * c) : a * b * c * d * c ≤ A * B * V * C := by
  calc _ ≤ a * b * c * (v * a * b * c) * c := by gcongr
    _ = (a * a) * (b * b) * v * (c * c * c) := by ring
    _ ≤ _ := by
      have hV : 0 ≤ V := hv.trans h3
      have : 0 ≤ A * B * V := by positivity
      gcongr

theorem growth_le {ph : Bool} {u : Fin 6 → ℕ} (h1 : ∃ i, i ≠ 5 ∧ u i ≠ 0)
    (h2 : ph = false → u 5 ≠ 0) (k : Fin 4 → Fin 4 → ℝ) :
    (∏ i, (1 + ‖k i‖) ^ tiny) * (1 + ‖k 2‖) ^ tiny ≤ growth E ph u k := by
  obtain ⟨i, hi, hu⟩ := h1
  obtain ⟨m0, m1, m2, m3⟩ := lineMom_single E k
  set v := ‖lineMom E (Fin.natAdd 6 i) k‖ with hv
  have p0 : 0 ≤ ‖k 0‖ := norm_nonneg _
  have p1 : 0 ≤ ‖k 1‖ := norm_nonneg _
  have p2 : 0 ≤ ‖k 2‖ := norm_nonneg _
  have p3 : 0 ≤ ‖k 3‖ := norm_nonneg _
  have pv : 0 ≤ v := norm_nonneg _
  have b3 : (1 + ‖k 3‖) ^ tiny ≤
      (1 + v) ^ tiny * (1 + ‖k 0‖) ^ tiny * (1 + ‖k 1‖) ^ tiny * (1 + ‖k 2‖) ^ tiny := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
      (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num [tiny])
    have := norm_three_le E i hi k
    have q1 : 1 + (v + ‖k 0‖ + ‖k 1‖ + ‖k 2‖) ≤ (1 + v) * (1 + ‖k 0‖) * (1 + ‖k 1‖) *
        (1 + ‖k 2‖) := by
      have a1 : 1 + (v + ‖k 0‖) ≤ (1 + v) * (1 + ‖k 0‖) := by nlinarith
      have a2 : 1 + (v + ‖k 0‖ + ‖k 1‖) ≤ (1 + v) * (1 + ‖k 0‖) * (1 + ‖k 1‖) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ v + ‖k 0‖) p1]
      nlinarith [mul_nonneg (by positivity : 0 ≤ v + ‖k 0‖ + ‖k 1‖) p2]
    linarith
  have two {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ tiny * (1 + a) ^ tiny ≤ (1 + a) ^ slack := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [tiny, slack])
  have three {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ tiny * (1 + a) ^ tiny * (1 + a) ^ tiny ≤
      (1 + a) ^ slack := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [tiny, slack])
  have one {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ tiny ≤ (1 + a) ^ slack :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [tiny, slack])
  set f : Fin 6 → ℝ := fun j => if u j = 0 then 1 else (1 + ‖lineMom E (Fin.natAdd 6 j) k‖) ^ slack
    with hf
  have hf1 (j) : 1 ≤ f j := by
    simp only [hf]
    split_ifs
    · exact le_rfl
    · exact Real.one_le_rpow (by have := norm_nonneg (lineMom E (Fin.natAdd 6 j) k); linarith)
        (by norm_num [slack])
  have hfi : f i = (1 + v) ^ slack := by simp [hf, hu, hv]
  have key : (1 + v) ^ slack * (1 + ‖k 2‖) ^ slack ≤
      (if ph then (1 + ‖lineMom E 3 k‖) ^ slack else 1) * ∏ j, f j := by
    cases ph
    · have h5 : f 5 = (1 + ‖k 2‖) ^ slack := by
        have e : (Fin.natAdd 6 (5 : Fin 6) : Fin 12) = 11 := by decide
        simp only [hf, h2 rfl, ite_false, e, m3]
      rw [← hfi, ← h5, ← Finset.prod_pair hi]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      exact prod_le_univ hf1 _
    · rw [← hfi, m2, mul_comm]
      simp only [ite_true]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using prod_le_univ hf1 {i}
  rw [Fin.prod_univ_four, growth, m0, m1]
  refine (growth_aux (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (two p0) (two p1) (three p2) (one pv) b3).trans ?_
  calc _ = (1 + ‖k 0‖) ^ slack * (1 + ‖k 1‖) ^ slack * ((1 + v) ^ slack * (1 + ‖k 2‖) ^ slack) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by rw [mul_assoc _ _ (∏ j, f j)]

/-! ### The numerator -/

section Numer

variable (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (x : Point)

theorem weightF_mono {V : Type*} {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') {r : V → ℝ}
    (hr : ∀ v, 0 ≤ r v) : ∀ s : List (Factor V), weightF m r s ≤ weightF m' r s
  | [] => le_rfl
  | z :: s => by
    have h1 : sizeF m r z ≤ sizeF m' r z := by
      rcases z with (v | q) | v
      · exact le_rfl
      · exact le_rfl
      · exact add_le_add_left h _
    exact mul_le_mul h1 (weightF_mono hm h hr s) (weightF_nonneg hm hr s)
      ((sizeF_nonneg hm hr z).trans h1)

/-- The lines `1`, `3`, `4`, `5` have no factors. -/
theorem slotCount_zero (E : Fin 3) (s : List (Factor Mom)) {h : ℕ}
    (hh : h = 1 ∨ h = 3 ∨ h = 4 ∨ h = 5) : slotCount E s h = 0 := by
  have key (v : Mom) : lineOf E v ≠ h := by
    have k1 : ∀ E : Fin 3, ∀ c ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18],
        codeLine E c ∉ [1, 3, 4, 5] := by decide +kernel
    have k2 : lineOf E v ∉ [1, 3, 4, 5] := by
      unfold lineOf
      split_ifs
      · by_cases hc : (code v).natAbs ∈ [27, 24, 9, 1, 3, 17, 26, 15, 18]
        · exact k1 E _ hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
          simp [codeLine, hc]
      · decide
    rintro rfl
    exact k2 (by simpa using hh)
  refine List.count_eq_zero.2 fun h1 => ?_
  obtain ⟨z, -, hz⟩ := List.mem_map.1 h1
  rcases z with (v | q) | v
  · simp only [slot] at hz
    split_ifs at hz
    · omega
    · exact key v hz
  · simp only [slot] at hz
    omega
  · simp only [slot] at hz
    split_ifs at hz
    · exact key v hz
    · omega

theorem prod_slotVal (E : Fin 3) (m : ℝ) (s : List (Factor Mom)) :
    ∏ h ∈ Finset.range 13, slotVal σ x E m h ^ slotCount E s h =
      lenAt σ x (coefs E 0) ^ slotCount E s 0 * lenAt σ x (coefs E 2) ^ slotCount E s 2 *
        ∏ i : Fin 6, slotVal σ x E m (6 + i) ^ slotCount E s (6 + i) := by
  have h12 : slotVal σ x E m 12 = 1 := by simp [slotVal]
  have h0 : slotVal σ x E m 0 = lenAt σ x (coefs E 0) := by simp [slotVal]
  have h2 : slotVal σ x E m 2 = lenAt σ x (coefs E 2) := by simp [slotVal]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Fin.prod_univ_six, h12, h0, h2,
    slotCount_zero E s (.inl rfl), slotCount_zero E s (.inr (.inl rfl)),
    slotCount_zero E s (.inr (.inr (.inl rfl))), slotCount_zero E s (.inr (.inr (.inr rfl)))]
  simp only [pow_zero, one_pow, mul_one, one_mul]
  simp [mul_assoc]

theorem photonMom_len (E : Fin 3) : lenAt σ x (photonMom E).1 =
      (if E = 2 then lenAt σ x (coefs E 2) else lenAt σ x (coefs E 0)) ∧
    lenAt σ x (photonMom E).2 =
      if E = 2 then lenAt σ x (coefs E 0) else lenAt σ x (coefs E 2) := by
  have h : ∀ E : Fin 3, (photonMom E).1 = -(if E = 2 then coefs E 2 else coefs E 0) ∧
      (photonMom E).2 = -(if E = 2 then coefs E 0 else coefs E 2) := by decide +kernel
  rw [(h E).1, (h E).2, lenAt_neg, lenAt_neg]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- A term of the coefficient, together with the factors of the outer lines in the word. -/
theorem coef_term_le (E : Fin 3) (e : List ℕ) (a b : ℕ) :
    ‖dotOf (gramAt σ 2 x) (photonMom E).1 (photonMom E).1 ^ e.getD 0 0 *
      dotOf (gramAt σ 2 x) (photonMom E).1 (photonMom E).2 ^ e.getD 1 0 *
      dotOf (gramAt σ 2 x) (photonMom E).2 (photonMom E).2 ^ e.getD 2 0 *
      dotOf (gramAt σ 2 x) (photonMom E).1 ext ^ e.getD 3 0 *
      dotOf (gramAt σ 2 x) (photonMom E).2 ext ^ e.getD 4 0‖ *
      (lenAt σ x (coefs E 0) ^ a * lenAt σ x (coefs E 2) ^ b) ≤
    lenAt σ x (coefs E 0) ^ (outPow E a b e).1 * lenAt σ x (coefs E 2) ^ (outPow E a b e).2 := by
  obtain ⟨h1, h2⟩ := photonMom_len σ x E
  set r1 := lenAt σ x (photonMom E).1 with hr1
  set r2 := lenAt σ x (photonMom E).2 with hr2
  have p1 : 0 ≤ r1 := lenAt_nonneg _ _ _
  have p2 : 0 ≤ r2 := lenAt_nonneg _ _ _
  have q0 : 0 ≤ lenAt σ x (coefs E 0) := lenAt_nonneg _ _ _
  have q2 : 0 ≤ lenAt σ x (coefs E 2) := lenAt_nonneg _ _ _
  have k1 : ‖dotOf (gramAt σ 2 x) (photonMom E).1 ext‖ ≤ r1 := by
    simpa [lenAt_ext] using norm_dotOf_le σ x (photonMom E).1 ext
  have k2 : ‖dotOf (gramAt σ 2 x) (photonMom E).2 ext‖ ≤ r2 := by
    simpa [lenAt_ext] using norm_dotOf_le σ x (photonMom E).2 ext
  have k11 := norm_dotOf_le σ x (photonMom E).1 (photonMom E).1
  have k12 := norm_dotOf_le σ x (photonMom E).1 (photonMom E).2
  have k22 := norm_dotOf_le σ x (photonMom E).2 (photonMom E).2
  simp only [norm_mul, norm_pow]
  calc _ ≤ (r1 * r1) ^ e.getD 0 0 * (r1 * r2) ^ e.getD 1 0 * (r2 * r2) ^ e.getD 2 0 *
        r1 ^ e.getD 3 0 * r2 ^ e.getD 4 0 *
          (lenAt σ x (coefs E 0) ^ a * lenAt σ x (coefs E 2) ^ b) := by gcongr
    _ = r1 ^ (2 * e.getD 0 0 + e.getD 1 0 + e.getD 3 0) *
        r2 ^ (2 * e.getD 2 0 + e.getD 1 0 + e.getD 4 0) *
          (lenAt σ x (coefs E 0) ^ a * lenAt σ x (coefs E 2) ^ b) := by ring
    _ = _ := by
        rw [h1, h2, outPow]
        split_ifs
        · simp only [pow_add]; ring
        · simp only [pow_add]; ring

/-- **The bound of the numerator**: a constant times the sizes of the outer momenta, with the powers
of the terms of the coefficient, times the sizes of the lines of the loop. -/
theorem norm_numer_le {ph : Bool} (hf : Fit E w ph n s) {D m : ℝ} (hm : 0 ≤ m) :
    ∃ K, 0 ≤ K ∧ ∀ (d M : ℂ) (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (x : Point), ‖d‖ ≤ D →
      ‖M‖ ≤ m → ‖numer E w d M (gramAt σ 2 x) s‖ ≤
        K * ((((electronWords.getD w ([], [])).2).map fun c => |(c.1 : ℝ)| *
          (lenAt σ x (coefs E 0) ^ (outPow E (slotCount E s 0) (slotCount E s 2) c.2).1 *
            lenAt σ x (coefs E 2) ^ (outPow E (slotCount E s 0) (slotCount E s 2) c.2).2)).sum *
          ∏ i : Fin 6, slotVal σ x E m (6 + i) ^ slotCount E s (6 + i)) := by
  obtain ⟨K, hK, h⟩ := norm_wordTrace_le (V := Mom) 60 D
  refine ⟨K, hK, fun d M σ x hd hM => ?_⟩
  have h1 := (h d M (dotOf (gramAt σ 2 x)) (lenAt σ x) hd (norm_dotOf_le σ x) (lenAt_nonneg σ x) s
    hf.len hf.paired).trans (mul_le_mul_of_nonneg_left ((weightF_mono (norm_nonneg M) hM
      (lenAt_nonneg σ x) s).trans ((weightF_le σ x hm s hf.slots).trans_eq
        (prod_slotVal σ x E m s))) hK)
  set P := ∏ i : Fin 6, slotVal σ x E m (6 + i) ^ slotCount E s (6 + i) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => pow_nonneg (slotVal_nonneg σ x E hm _) _
  rw [numer, norm_mul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
  rw [show ∀ a b c : ℝ, a * (K * (b * c)) = K * (a * b * c) by intros; ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hP0) hK
  have p0 : 0 ≤ lenAt σ x (coefs E 0) ^ slotCount E s 0 *
      lenAt σ x (coefs E 2) ^ slotCount E s 2 :=
    mul_nonneg (pow_nonneg (lenAt_nonneg _ _ _) _) (pow_nonneg (lenAt_nonneg _ _ _) _)
  unfold wordCoef
  induction (electronWords.getD w ([], [])).2 with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) p0).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ih
    rw [norm_mul, mul_assoc, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (coef_term_le σ x E c.2 _ _) (abs_nonneg _)

end Numer

end QED.FourLoop.LoopB.Link

end
