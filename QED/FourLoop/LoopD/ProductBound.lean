/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.ProductCheck
public import QED.FourLoop.LoopC.MeanModelSum

/-!
# Group IV(d): an integrable bound of each product

* `invLine`: a bound of the inverse of each line, up to a factor;
* `inv_re_le`: the inverse of the real part of a line is at most `6 * invLine`;
* `norm_regular_le`: a photon with a photon mass and a cutoff is at most `12 * invLine`,
  uniformly in both;
* `exists_majorant`: **for each product the size of the numerator times the product of `invLine`
  has an integrable bound**, with a power of the momenta and of the additional component to spare;
* `norm_numer_le`: the numerator is at most a constant times its size;
* `productBound`: **the integrable bound of each product** on the path, for `|d| ≤ 5`.
-/

@[expose] public section

noncomputable section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.FourLoop.LoopB.Link (pathElec pathElec_nonneg pathElec_large loopFac loopFac_nonneg slack
  len len_nonneg)
open QED.FourLoop.LoopC (Mom Term Raw slotVal slotVal_nonneg weight_pathElec numer Size spare
  one_le_loopFac pow_spare)

namespace QED.FourLoop.LoopD

/-! ### The lines -/

/-- One plus the size of a momentum of the closed loop. -/
def sizeL (F : Fin 3) (i : Fin 4) (q : Fin 4 → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  1 + ‖momQ F (Fin.natAdd 5 i) q‖ + t

theorem one_le_sizeL (F : Fin 3) (i : Fin 4) (q : Fin 4 → Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ sizeL F i q t := by
  unfold sizeL
  linarith [norm_nonneg (momQ F (Fin.natAdd 5 i) q)]

/-- The bound of the inverse of the line `n`, up to a factor. -/
def invLine (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) (t : ℝ) : Fin 14 → ℝ :=
  ![(‖q 0‖ ^ 2)⁻¹, (‖momQ F 3 q‖ ^ 2)⁻¹, (‖momQ F 4 q‖ ^ 2)⁻¹, (‖q 2‖ ^ 2)⁻¹,
    pathElec (q 0), pathElec (q 1), pathElec (q 2),
    (sizeL F 0 q t ^ 2)⁻¹, (sizeL F 1 q t ^ 2)⁻¹, (sizeL F 2 q t ^ 2)⁻¹, (sizeL F 3 q t ^ 2)⁻¹,
    ((1 + ‖q 0‖) ^ 2)⁻¹, ((1 + ‖q 1‖) ^ 2)⁻¹, ((1 + ‖q 2‖) ^ 2)⁻¹]

theorem invLine_nonneg (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) (t : ℝ) (n : Fin 14) :
    0 ≤ invLine F q t n := by
  have h0 := pathElec_nonneg (q 0)
  have h1 := pathElec_nonneg (q 1)
  have h2 := pathElec_nonneg (q 2)
  fin_cases n <;> simp only [invLine] <;> 
    first | exact h0 | exact h1 | exact h2 | exact inv_nonneg.2 (sq_nonneg _)

theorem momQ_outer (F : Fin 3) (j : Fin 3) (q : Fin 4 → Fin 4 → ℝ) :
    momQ F (j.castLE (by norm_num)) q = q j.castSucc := by
  fin_cases j <;> simp [momQ, rowQ, Fin.sum_univ_four]

theorem momQ_loop_zero (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) :
    momQ F (Fin.natAdd 5 (0 : Fin 4)) q = q 3 := by
  have h : rowQ F (Fin.natAdd 5 (0 : Fin 4)) = ![0, 0, 0, 1] := by revert F; decide
  rw [momQ, h]
  simp [Fin.sum_univ_four]

/-- The outer momenta do not vanish. -/
def Good (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) : Prop := ∀ h : Fin 5, momQ F (Fin.castAdd 4 h) q ≠ 0

theorem ae_good (F : Fin 3) : ∀ᵐ q : Fin 4 → Fin 4 → ℝ, Good F q := by
  refine ae_all_iff.2 fun h => ?_
  refine LoopB.Link.ae_comb_ne_zero (v := fun i => (rowQ F (Fin.castAdd 4 h) i : ℝ)) fun h0 => ?_
  have h1 : ∀ (F : Fin 3) (h : Fin 5), ∃ i, rowQ F (Fin.castAdd 4 h) i ≠ 0 := by decide
  obtain ⟨i, hi⟩ := h1 F h
  exact hi (Int.cast_eq_zero.1 (congrFun h0 i))

theorem Good.outer {F : Fin 3} {q : Fin 4 → Fin 4 → ℝ} (h : Good F q) (j : Fin 3) :
    q j.castSucc ≠ 0 := by
  rw [← momQ_outer F j q]
  exact h (j.castLE (by norm_num))

/-- The lower bound of a line without its mass. -/
theorem norm_sq_le_sizeSq (F : Fin 3) (n : ℕ) (x : Point) :
    ‖LoopC.momOf (rowU F n) x.1‖ ^ 2 ≤ sizeSq F n x := by
  rw [sizeSq_eq]
  exact (LoopB.Link.sq_norm_le_sum _).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- **The inverse of the real part of a line.** -/
theorem inv_re_le {F : Fin 3} {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q) {t : ℝ} (ht : 0 ≤ t)
    (n : Fin 14) : (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ≤ 6 * invLine F q t n := by
  have key {A b c : ℝ} (hA : 0 < A) (hc : A ≤ 6 * b) (hb : b ≤ c) : c⁻¹ ≤ 6 * A⁻¹ := by
    have h1 : 0 < b := by linarith
    calc c⁻¹ ≤ b⁻¹ := inv_anti₀ h1 hb
      _ ≤ (A / 6)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = _ := by rw [inv_div]; ring
  have hL := lineBound F n (q, t)
  have hS := norm_sq_le_sizeSq F n (q, t)
  have photon (v : Fin 4 → ℝ) (hv : v ≠ 0) (h0 : LoopC.momOf (rowU F n) q = v)
      (hr : lineRest n (q, t) = 0) :
      (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ≤ 6 * (‖v‖ ^ 2)⁻¹ := by
    have := norm_pos_iff.2 hv
    refine key (by positivity) ?_ hL
    rw [hr]
    simp only [h0] at hS
    nlinarith
  have low (v : Fin 4 → ℝ) (h0 : LoopC.momOf (rowU F n) q = v)
      (hr : lineRest n (q, t) = 1) :
      (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ≤ 6 * ((1 + ‖v‖) ^ 2)⁻¹ := by
    have := norm_nonneg v
    refine key (by positivity) ?_ hL
    rw [hr]
    simp only [h0] at hS
    nlinarith [sq_nonneg (‖v‖ - 1)]
  have elec (v : Fin 4 → ℝ) (hv : v ≠ 0) (h0 : LoopC.momOf (rowU F n) q = v)
      (hr : lineRest n (q, t) = len (fun b => v b.succ) / (1 + len fun b => v b.succ)) :
      (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ≤ 6 * pathElec v := by
    have h1 := LoopB.Link.sum_sq_pos hv
    have h2 : 0 ≤ len (fun b => v b.succ) / (1 + len fun b => v b.succ) := by
      have := len_nonneg fun b => v b.succ
      positivity
    refine key (by positivity) ?_ hL
    have h3 : ∑ μ, v μ ^ 2 ≤ sizeSq F n (q, t) := by
      rw [sizeSq_eq, ← h0]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [hr]
    linarith
  have loop (i : Fin 4) (hn : n.val = 7 + i.val) :
      (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ≤ 6 * (sizeL F i q t ^ 2)⁻¹ := by
    have h1 := one_le_sizeL F i q ht
    refine key (by positivity) ?_ hL
    have hr : lineRest n (q, t) = 1 := by
      have a : ¬ n.val < 4 := by omega
      have b : n.val ≠ 4 := by omega
      have c : n.val ≠ 5 := by omega
      have d : n.val ≠ 6 := by omega
      simp only [lineRest, a, b, c, d, ite_false]
    have e : lineQ (Fin.natAdd 5 i) = n.val := by rw [hn]; fin_cases i <;> rfl
    have h2 : ‖momQ F (Fin.natAdd 5 i) q‖ ^ 2 + t ^ 2 ≤ sizeSq F n (q, t) := by
      rw [sizeSq_eq, momQ_eq, e, rowU_loop F n (by omega) (by omega)]
      simp only [Int.cast_one, one_mul]
      linarith [LoopB.Link.sq_norm_le_sum (LoopC.momOf (rowU F n) q)]
    rw [hr, sizeL]
    have h3 := norm_nonneg (momQ F (Fin.natAdd 5 i) q)
    set a := ‖momQ F (Fin.natAdd 5 i) q‖
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - t), sq_nonneg (a - t)]
  have ek (j : Fin 3) : LoopC.momOf (k j) q = q j.castSucc := momOf_k j q
  have ee (j : Fin 3) : LoopC.momOf (LoopC.ext + k j) q = q j.castSucc := momOf_el j q
  fin_cases n
  · exact photon _ (hq.outer 0) (ek 0) rfl
  · exact photon _ (hq 3) (momQ_eq F 3 q).symm rfl
  · exact photon _ (hq 4) (momQ_eq F 4 q).symm rfl
  · exact photon _ (hq.outer 2) (ek 2) rfl
  · exact elec _ (hq.outer 0) (ee 0) rfl
  · exact elec _ (hq.outer 1) (ee 1) rfl
  · exact elec _ (hq.outer 2) (ee 2) rfl
  · exact loop 0 rfl
  · exact loop 1 rfl
  · exact loop 2 rfl
  · exact loop 3 rfl
  · exact low _ (ek 0) rfl
  · exact low _ (ek 1) rfl
  · exact low _ (ek 2) rfl

/-- **A photon with a photon mass and a cutoff**, for a line with a positive real part, uniformly
in both. -/
theorem norm_regular_le {s : ℂ} {b : ℝ} (hs : 0 < s.re) (h : s.re⁻¹ ≤ 6 * b) (μ Λ : ℝ) :
    ‖(s + (μ : ℂ) ^ 2)⁻¹ - (s + (Λ : ℂ) ^ 2)⁻¹‖ ≤ 12 * b := by
  have key (a : ℝ) : ‖(s + (a : ℂ) ^ 2)⁻¹‖ ≤ 6 * b := by
    rw [norm_inv]
    refine le_trans (inv_anti₀ hs ((?_ : s.re ≤ _).trans (Complex.re_le_norm _))) h
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact le_add_of_nonneg_right (sq_nonneg a)
  exact (norm_sub_le _ _).trans (by linarith [key μ, key Λ])

/-! ### The numerator -/

/-- The bound of the factors of a word, up to a power of `4`. -/
def wordVal (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) (t : ℝ) (w : List (Factor Mom)) : ℝ :=
  (∏ j : Fin 3, ((1 + ‖q j.castSucc‖) ^ cnt (nOf j) w * ‖q j.castSucc‖ ^ cnt (mOf j) w)) *
    ∏ i : Fin 4, sizeL F i q t ^ cnt (pOf F i) w

theorem wordVal_cons (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) (t : ℝ) (z : Factor Mom)
    (w : List (Factor Mom)) : wordVal F q t (z :: w) = wordVal F q t [z] * wordVal F q t w := by
  simp only [wordVal, cnt, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
    pow_add, Finset.prod_mul_distrib]
  ring

theorem wordVal_nonneg (F : Fin 3) (q : Fin 4 → Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (w : List (Factor Mom)) : 0 ≤ wordVal F q t w :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun i _ =>
    pow_nonneg (zero_le_one.trans (one_le_sizeL F i q ht)) _)

/-- One factor. -/
theorem sizeF_le {F : Fin 3} {q : Fin 4 → Fin 4 → ℝ} {t : ℝ} (ht : 0 ≤ t) {z : Factor Mom}
    (hz : lineFactor z = true ∨ loopFactor F z = true) :
    sizeF 1 (lenD (q, t)) z ≤ 4 * wordVal F q t [z] := by
  have dn : ∀ i j : Fin 3, nOf i (.prop (k j)) = (if i = j then 1 else 0) ∧
      nOf i (.prop (LoopC.ext + k j)) = (if i = j then 1 else 0) ∧
      mOf i (.site (.vec (k j))) = if i = j then 1 else 0 := by decide
  have dx : ∀ i : Fin 3, nOf i (.prop LoopC.ext) = 0 ∧ mOf i (.site (.vec LoopC.ext)) = 0 := by
    decide
  have dp : ∀ (F : Fin 3) (i : Fin 4), pOf F i (.prop LoopC.ext) = 0 ∧
      ∀ j, pOf F i (.prop (k j)) = 0 ∧ pOf F i (.prop (LoopC.ext + k j)) = 0 := by decide
  have dl : ∀ (F : Fin 3) (i i' : Fin 4), pOf F i (.prop (rowU F (7 + i'))) =
      if i = i' then 1 else 0 := by decide
  have dl' : ∀ (F : Fin 3) (i : Fin 3) (i' : Fin 4), nOf i (.prop (rowU F (7 + i'))) = 0 := by
    decide
  have vec (j : Fin 3) : sizeF 1 (lenD (q, t)) (.site (.vec (k j))) ≤
      4 * wordVal F q t [.site (.vec (k j))] := by
    have e : wordVal F q t [.site (.vec (k j))] = ‖q j.castSucc‖ := by
      simp [wordVal, cnt, dn, nOf, pOf, pow_ite]
    rw [e]
    have := lenD_photon_le j (q, t)
    have := norm_nonneg (q j.castSucc)
    simp only [sizeF]
    linarith
  have idx (r : ℕ) : sizeF 1 (lenD (q, t)) (.site (.idx r)) ≤
      4 * wordVal F q t [.site (.idx r)] := by
    have e : wordVal F q t [.site (.idx r)] = 1 := by simp [wordVal, cnt, nOf, mOf, pOf]
    rw [e, sizeF]
    norm_num
  rcases z with (v | r) | v
  · have hv : v = LoopC.ext ∨ ∃ j, v = k j := by
      rcases hz with h | h
      · simpa [lineFactor] using h
      · exact .inr (by simpa [loopFactor] using h)
    rcases hv with rfl | ⟨j, rfl⟩
    · have e : wordVal F q t [.site (.vec LoopC.ext)] = 1 := by
        simp [wordVal, cnt, dx, nOf, pOf]
      rw [e, sizeF, lenD_ext]
      norm_num
    · exact vec j
  · exact idx r
  · have hv : (v = LoopC.ext ∨ ∃ j, v = k j ∨ v = LoopC.ext + k j) ∨
        ∃ i : Fin 4, v = rowU F (7 + i) := by
      rcases hz with h | h
      · exact .inl (by simpa [lineFactor] using h)
      · exact .inr (by simpa [loopFactor] using h)
    rcases hv with (rfl | ⟨j, rfl | rfl⟩) | ⟨i, rfl⟩
    · have e : wordVal F q t [.prop LoopC.ext] = 1 := by
        simp [wordVal, cnt, dx, dp, mOf]
      rw [e, sizeF, lenD_ext]
      norm_num
    · have e : wordVal F q t [.prop (k j)] = 1 + ‖q j.castSucc‖ := by
        simp [wordVal, cnt, dn, dp, mOf, pow_ite]
      have := lenD_photon_le j (q, t)
      have := norm_nonneg (q j.castSucc)
      rw [e, sizeF]
      linarith
    · have e : wordVal F q t [.prop (LoopC.ext + k j)] = 1 + ‖q j.castSucc‖ := by
        simp [wordVal, cnt, dn, dp, mOf, pow_ite]
      have := lenD_electron_le j (q, t)
      have := norm_nonneg (q j.castSucc)
      rw [e, sizeF]
      linarith
    · have e : wordVal F q t [.prop (rowU F (7 + i))] = sizeL F i q t := by
        simp [wordVal, cnt, dl, dl', mOf, pow_ite]
      have h1 := lenD_loop_le F ⟨7 + i.val, by omega⟩ (by simp) (by simp only; omega) (q, t)
      have h2 : LoopC.momOf (rowU F (7 + i)) q = momQ F (Fin.natAdd 5 i) q := by
        rw [momQ_eq]
        congr 2
        fin_cases i <;> rfl
      have h3 := one_le_sizeL F i q ht
      simp only [h2, abs_of_nonneg ht] at h1
      rw [e, sizeF]
      unfold sizeL at h3 ⊢
      linarith

/-- **The size of a word.** -/
theorem weightF_le {F : Fin 3} {q : Fin 4 → Fin 4 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∀ {w : List (Factor Mom)}, (∀ z ∈ w, lineFactor z = true ∨ loopFactor F z = true) →
      weightF 1 (lenD (q, t)) w ≤ 4 ^ w.length * wordVal F q t w
  | [], _ => by simp [weightF, wordVal, cnt]
  | z :: w, h => by
    have h1 := weightF_le ht (q := q) (w := w) fun y hy => h y (by simp [hy])
    have h2 := sizeF_le ht (q := q) (h z (by simp))
    have h3 := weightF_nonneg zero_le_one (lenD_nonneg (q, t)) w
    have h4 := wordVal_nonneg F q ht [z]
    rw [wordVal_cons, List.length_cons, pow_succ]
    calc weightF 1 (lenD (q, t)) (z :: w) =
          sizeF 1 (lenD (q, t)) z * weightF 1 (lenD (q, t)) w := by simp [weightF]
      _ ≤ (4 * wordVal F q t [z]) * (4 ^ w.length * wordVal F q t w) := by gcongr
      _ = _ := by ring

/-- **The numerator is at most a constant times its size.** -/
theorem norm_numer_le {F : Fin 3} {τ : List (Factor Mom) × Term} (h : ProductFacts F τ) (D : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (d : ℂ) (x : Point), ‖d‖ ≤ D →
      ‖numer d 1 (gramD x) τ‖ ≤ C * weightF 1 (lenD x) (τ.1 ++ τ.2.word) := by
  obtain ⟨C, hC, h1⟩ := norm_twoWord_le (V := Mom) τ.1.length τ.2.word.length D
  refine ⟨‖(τ.2.coef : ℂ)‖ * C, by positivity, fun d x hd => ?_⟩
  have h2 := h1 d 1 1 (LoopC.dotOf (gramD x)) (lenD x) hd (norm_dotOf_le x) (lenD_nonneg x) τ.1
    τ.2.word le_rfl le_rfl h.index
  rw [norm_one] at h2
  rw [numer, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans_eq ?_) (norm_nonneg _)
  simp [weightF]

/-! ### One momentum -/

/-- The factors of an outer momentum, with a power to spare. -/
theorem slotVal_le {R : Raw} (hu : 1 ≤ R.u) {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    slotVal R v * (1 + ‖v‖) ^ slack ≤ (2 ^ (R.n + 1) + 4 ^ R.P * 6 ^ R.E) *
      (((powersR R).size true).fac pathElec v + ((powersR R).size false).fac pathElec v) := by
  have he := pathElec_nonneg v
  have hv0 := norm_pos_iff.2 hv
  have f1 := Size.fac_nonneg weight_pathElec ((powersR R).size true) v
  have f2 := Size.fac_nonneg weight_pathElec ((powersR R).size false) v
  rcases lt_or_ge ‖v‖ 1 with h1 | h1
  · have hs : ‖v‖ ^ R.m * (‖v‖ ^ 2)⁻¹ ^ R.P ≤ (‖v‖ ^ R.s)⁻¹ := by
      rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), Raw.s,
        inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le_one hv0.le h1.le (by omega)
    have e : ((powersR R).size true).fac pathElec v = (‖v‖ ^ R.s)⁻¹ * pathElec v ^ R.E := by
      simp only [Powers.size, powersR, ite_true, Size.fac, h1, Raw.a,
        Real.rpow_neg (norm_nonneg v), Real.rpow_natCast]
    have a1 : (1 + ‖v‖) ^ R.n ≤ 2 ^ R.n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have a2 : ((1 + ‖v‖) ^ 2)⁻¹ ^ R.W ≤ 1 := pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    have a3 : (1 + ‖v‖) ^ slack ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show slack ≤ 1 by
        norm_num [slack])).trans ?_
      rw [Real.rpow_one]
      linarith
    calc _ = (1 + ‖v‖) ^ R.n * (‖v‖ ^ R.m * (‖v‖ ^ 2)⁻¹ ^ R.P) * pathElec v ^ R.E *
          ((1 + ‖v‖) ^ 2)⁻¹ ^ R.W * (1 + ‖v‖) ^ slack := by rw [slotVal]; ring
      _ ≤ 2 ^ R.n * (‖v‖ ^ R.s)⁻¹ * pathElec v ^ R.E * 1 * 2 := by gcongr
      _ = 2 ^ (R.n + 1) * ((powersR R).size true).fac pathElec v := by rw [e]; ring
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_right f2
  · set b := 1 + ‖v‖ with hb
    have hb0 : 0 < b := by positivity
    have h2 : (‖v‖ ^ 2)⁻¹ ≤ 4 * (b ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : pathElec v ≤ 6 * (b ^ 2)⁻¹ := by
      have h3 := pathElec_large v h1
      have h4 : ‖v‖ ^ (-2 : ℤ) = (‖v‖ ^ 2)⁻¹ := by rw [zpow_neg]; rfl
      rw [h4] at h3
      have : 0 ≤ (b ^ 2)⁻¹ := by positivity
      linarith
    have h4 : ‖v‖ ≤ b := by linarith
    have e1 : (b ^ 2)⁻¹ ^ R.P * (b ^ 2)⁻¹ ^ R.E * (b ^ 2)⁻¹ ^ R.W * (b ^ R.n * b ^ R.m) =
        (b ^ R.u)⁻¹ := by
      have h4 : 2 * (R.P + R.E + R.W) = R.n + R.m + R.u := by unfold Raw.u at hu ⊢; omega
      rw [← pow_add, ← pow_add, inv_pow, ← pow_mul, h4, pow_add, pow_add]
      field_simp
    have e2 : ((powersR R).size false).fac pathElec v = (b ^ R.u)⁻¹ * b ^ slack := by
      have hu' : R.u ≠ 0 := by omega
      simp only [Powers.size, powersR, Bool.false_eq_true, ite_false, Size.fac, loopFac, hu']
      rw [← hb, sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg hb0.le, Real.rpow_natCast,
        mul_comm]
    calc _ ≤ b ^ R.n * b ^ R.m * (4 * (b ^ 2)⁻¹) ^ R.P * (6 * (b ^ 2)⁻¹) ^ R.E *
          (b ^ 2)⁻¹ ^ R.W * b ^ slack := by unfold slotVal; rw [← hb]; gcongr
      _ = 4 ^ R.P * 6 ^ R.E * ((powersR R).size false).fac pathElec v := by
        rw [e2, ← e1, mul_pow, mul_pow]; ring
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_left f1

/-! ### The bound of a product -/

/-- The factors sorted by the momenta. -/
theorem wordVal_mul_prod {F : Fin 3} {τ : List (Factor Mom) × Term} (h : ProductFacts F τ)
    (q : Fin 4 → Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wordVal F q t (τ.1 ++ τ.2.word) * ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val =
      (∏ j : Fin 3, slotVal (rawD (τ.1 ++ τ.2.word) τ.2.den j) (q j.castSucc)) *
        ((‖momQ F 3 q‖ ^ 2)⁻¹ * (‖momQ F 4 q‖ ^ 2)⁻¹) *
          ∏ i : Fin 4, (sizeL F i q t ^ loopPow τ.2.den i)⁻¹ := by
  have e14 : τ.2.den.count 14 = 0 :=
    List.count_eq_zero.2 fun hn => absurd (h.den 14 hn) (lt_irrefl _)
  have e1 : τ.2.den.count 1 = 1 := h.difference 0
  have e2 : τ.2.den.count 2 = 1 := h.difference 1
  have hs (i : Fin 4) : (sizeL F i q t ^ loopPow τ.2.den i)⁻¹ =
      sizeL F i q t ^ cnt (pOf F i) (τ.1 ++ τ.2.word) *
        (sizeL F i q t ^ 2)⁻¹ ^ τ.2.den.count (7 + i.val) := by
    have h0 : 0 < sizeL F i q t := one_pos.trans_le (one_le_sizeL F i q ht)
    rw [h.loop i, loopPow, inv_pow, ← pow_mul]
    field_simp
    ring
  simp only [hs, wordVal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, slotVal, rawD, photonNo, invLine]
  simp [e14, e1, e2]
  ring

/-- **The integrable bound of a product**, for the size of the numerator and the bounds of the
inverse lines. -/
theorem exists_majorant {F : Fin 3} {τ : List (Factor Mom) × Term} (h : ProductFacts F τ) :
    ∃ G : (Fin 4 → Fin 4 → ℝ) → ℝ, (∀ q, 0 ≤ G q) ∧
      (Integrable fun q => G q * ∏ i, (1 + ‖q i‖) ^ spare) ∧
      ∀ q, Good F q → ∀ t : ℝ, 0 ≤ t →
        weightF 1 (lenD (q, t)) (τ.1 ++ τ.2.word) *
          ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val ≤ G q * (1 + t) ^ (-spare) := by
  set R := rawD (τ.1 ++ τ.2.word) τ.2.den with hR
  set p := loopPow τ.2.den with hp
  set K : ℝ := 4 ^ (τ.1 ++ τ.2.word).length with hK
  let c (j : Fin 3) : ℝ := 2 ^ ((R j).n + 1) + 4 ^ (R j).P * 6 ^ (R j).E
  have hc (j : Fin 3) : 0 ≤ c j := by positivity
  let g (q : Fin 4 → Fin 4 → ℝ) : ℝ := ∏ i, (1 + ‖q i‖) ^ spare
  have hg (q : Fin 4 → Fin 4 → ℝ) : 0 < g q := Finset.prod_pos fun i _ => by positivity
  have hM (q) := model_nonneg F (powersQ τ) p q
  set K' : ℝ := K * ((∏ j, c j) * (6 * 6)) with hK'
  have hK0 : 0 ≤ K' := by
    have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => hc j
    positivity
  refine ⟨fun q => K' * model F (powersQ τ) p q / g q, fun q => div_nonneg (mul_nonneg hK0 (hM q))
    (hg q).le, ?_, fun q hq t ht => ?_⟩
  · refine ((integrable_model h.certificate).const_mul K').congr (.of_forall fun q => ?_)
    exact (div_mul_cancel₀ _ (hg q).ne').symm
  have ht1 : 0 < 1 + t := by linarith
  have hN : 0 ≤ ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val :=
    Finset.prod_nonneg fun n _ => pow_nonneg (invLine_nonneg F q t n) _
  have key : (wordVal F q t (τ.1 ++ τ.2.word) *
      ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) * (g q * (1 + t) ^ spare) ≤
        ((∏ j, c j) * (6 * 6)) * model F (powersQ τ) p q := by
    rw [wordVal_mul_prod h q ht, ← hR, ← hp]
    -- the outer momenta
    have o (j : Fin 3) : slotVal (R j) (q j.castSucc) * (1 + ‖q j.castSucc‖) ^ spare ≤
        c j * (((powersR (R j)).size true).fac pathElec (q j.castSucc) +
          ((powersR (R j)).size false).fac pathElec (q j.castSucc)) := by
      refine le_trans ?_ (slotVal_le (h.decay j) (hq.outer j))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
        (slotVal_nonneg _ _)
      · linarith [norm_nonneg (q j.castSucc)]
      · norm_num [spare, slack]
    -- the differences of the photons
    have d (v : Fin 4 → ℝ) (hv : v ≠ 0) : (‖v‖ ^ 2)⁻¹ ≤ 6 *
        ((Powers.size ⟨2, 0, 2⟩ true).fac pathElec v +
          (Powers.size ⟨2, 0, 2⟩ false).fac pathElec v) := by
      have h1 := slotVal_le (R := ⟨1, 0, 0, 0, 0⟩) (by decide) hv
      have h2 : slotVal ⟨1, 0, 0, 0, 0⟩ v = (‖v‖ ^ 2)⁻¹ := by simp [slotVal]
      have h3 : 1 ≤ (1 + ‖v‖) ^ slack := Real.one_le_rpow (by linarith [norm_nonneg v])
        (by norm_num [slack])
      have h4 : (0 : ℝ) ≤ (‖v‖ ^ 2)⁻¹ := by positivity
      have h5 : (2 ^ (0 + 1) + 4 ^ 1 * 6 ^ 0 : ℝ) = 6 := by norm_num
      rw [h2] at h1
      exact (le_mul_of_one_le_right h4 h3).trans (h1.trans_eq (by rw [← h5]; rfl))
    -- the closed loop
    have l : (∏ i : Fin 4, (sizeL F i q t ^ p i)⁻¹) * ((1 + ‖q 3‖) ^ spare * (1 + t) ^ spare) ≤
        ∏ i : Fin 4, loopFac (p i) (momQ F (Fin.natAdd 5 i) q) := by
      have l0 : (sizeL F 0 q t ^ p 0)⁻¹ * ((1 + ‖q 3‖) ^ spare * (1 + t) ^ spare) ≤
          loopFac (p 0) (momQ F (Fin.natAdd 5 (0 : Fin 4)) q) := by
        have h1 : 1 ≤ p 0 := h.one_le
        have h2 := norm_nonneg (q 3)
        rw [loopFac, ite_eq_right (by omega), sizeL, momQ_loop_zero]
        exact pow_spare (by linarith) (by linarith) (by linarith) (by linarith) h1 le_rfl
      have l1 (i : Fin 4) : (sizeL F i q t ^ p i)⁻¹ ≤
          loopFac (p i) (momQ F (Fin.natAdd 5 i) q) := one_le_loopFac _ _ t ht
      have n1 (i : Fin 4) : 0 ≤ (sizeL F i q t ^ p i)⁻¹ :=
        inv_nonneg.2 (pow_nonneg (zero_le_one.trans (one_le_sizeL F i q ht)) _)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := 3)
        (f := fun i => loopFac (p i) (momQ F (Fin.natAdd 5 i) q)), mul_right_comm]
      exact mul_le_mul l0 (Finset.prod_le_prod₀ (fun i _ => n1 _) fun i _ => l1 _)
        (Finset.prod_nonneg fun i _ => n1 _) (loopFac_nonneg _ _)
    have n0 (v : Fin 4 → ℝ) (P : Powers) :
        0 ≤ (P.size true).fac pathElec v + (P.size false).fac pathElec v :=
      add_nonneg (Size.fac_nonneg weight_pathElec _ _) (Size.fac_nonneg weight_pathElec _ _)
    have em : model F (powersQ τ) p q = (∏ j : Fin 3,
        (((powersR (R j)).size true).fac pathElec (q j.castSucc) +
          ((powersR (R j)).size false).fac pathElec (q j.castSucc))) *
        (((Powers.size ⟨2, 0, 2⟩ true).fac pathElec (momQ F 3 q) +
          (Powers.size ⟨2, 0, 2⟩ false).fac pathElec (momQ F 3 q)) *
        ((Powers.size ⟨2, 0, 2⟩ true).fac pathElec (momQ F 4 q) +
          (Powers.size ⟨2, 0, 2⟩ false).fac pathElec (momQ F 4 q))) *
        ∏ i : Fin 4, loopFac (p i) (momQ F (Fin.natAdd 5 i) q) := by
      have e3 (i : Fin 2) : powersQ τ (Fin.natAdd 3 i) = ⟨2, 0, 2⟩ := by
        simp only [powersQ, Fin.append_right, h.difference]
      have e4 (j : Fin 3) : powersQ τ (Fin.castAdd 2 j) = powersR (R j) := by
        simp only [powersQ, Fin.append_left, hR]
      rw [model]
      congr 1
      refine (Fin.prod_univ_add (a := 3) (b := 2) _).trans ?_
      rw [Fin.prod_univ_two]
      simp only [e3, e4]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [← momQ_outer F j q]; rfl
    have eg : g q = (∏ j : Fin 3, (1 + ‖q j.castSucc‖) ^ spare) * (1 + ‖q 3‖) ^ spare :=
      Fin.prod_univ_castSucc _
    rw [em, eg]
    have o' := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => mul_nonneg
      (slotVal_nonneg (R j) (q j.castSucc)) (Real.rpow_nonneg (by positivity) spare))
      fun j _ => o j
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at o'
    have d3 := d (momQ F 3 q) (hq 3)
    have d4 := d (momQ F 4 q) (hq 4)
    have m3 := n0 (momQ F 3 q) ⟨2, 0, 2⟩
    have m4 := n0 (momQ F 4 q) ⟨2, 0, 2⟩
    have mo := Finset.prod_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      n0 (q j.castSucc) (powersR (R j))
    have mc := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => hc j
    have ml : 0 ≤ (∏ i : Fin 4, (sizeL F i q t ^ p i)⁻¹) *
        ((1 + ‖q 3‖) ^ spare * (1 + t) ^ spare) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.2 (pow_nonneg (zero_le_one.trans
        (one_le_sizeL F i q ht)) _)) (by positivity)
    have q3 : (0 : ℝ) ≤ (‖momQ F 3 q‖ ^ 2)⁻¹ := by positivity
    have q4 : (0 : ℝ) ≤ (‖momQ F 4 q‖ ^ 2)⁻¹ := by positivity
    have t1 := mul_le_mul d3 d4 q4 (mul_nonneg (by norm_num) m3)
    have t2 := mul_le_mul o' t1 (mul_nonneg q3 q4) (mul_nonneg mc mo)
    have t3 := mul_le_mul t2 l ml (mul_nonneg (mul_nonneg mc mo)
      (mul_nonneg (mul_nonneg (by norm_num) m3) (mul_nonneg (by norm_num) m4)))
    refine Eq.trans_le ?_ (t3.trans_eq ?_) <;> ring
  have hW := weightF_le ht (q := q) h.word
  have hr : (1 + t) ^ (-spare) = ((1 + t) ^ spare)⁻¹ := Real.rpow_neg ht1.le _
  have hts : 0 < (1 + t) ^ spare := Real.rpow_pos_of_pos ht1 _
  rw [hr, ← div_eq_mul_inv, le_div_iff₀ hts, le_div_iff₀ (hg q)]
  calc _ = weightF 1 (lenD (q, t)) (τ.1 ++ τ.2.word) *
        (∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) * (g q * (1 + t) ^ spare) := by ring
    _ ≤ (K * wordVal F q t (τ.1 ++ τ.2.word)) *
        (∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) * (g q * (1 + t) ^ spare) := by
      have := (hg q).le
      gcongr
    _ = K * ((wordVal F q t (τ.1 ++ τ.2.word) *
        ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) * (g q * (1 + t) ^ spare)) := by ring
    _ ≤ K * (((∏ j, c j) * (6 * 6)) * model F (powersQ τ) p q) := by gcongr
    _ = _ := by rw [hK']; ring

/-- **The integrable bound of each product** on the path, for `|d| ≤ 5`: the numerator divided by
the real parts of the lines. -/
theorem productBound (F : Fin 3) (τ : List (Factor Mom) × Term) (h : IsProduct F τ) :
    ∃ (G : (Fin 4 → Fin 4 → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧
      (Integrable fun q => G q * ∏ i, (1 + ‖q i‖) ^ δ) ∧
      ∀ d : ℂ, ‖d‖ ≤ 5 → ∀ᵐ q : Fin 4 → Fin 4 → ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖numer d 1 (gramD (q, t)) τ‖ /
          ∏ h, ((formU F).lineAt (gramD (q, t)) h).re ^ powersU τ h ≤ G q * (1 + t) ^ (-δ) := by
  have hf := h.facts
  obtain ⟨G, hG0, hG, hb⟩ := exists_majorant hf
  obtain ⟨C, hC, hn⟩ := norm_numer_le hf 5
  set K : ℝ := ∏ n : Fin 14, 6 ^ τ.2.den.count n.val with hK
  have hK0 : 0 ≤ K := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨fun q => C * K * G q, spare, by norm_num [spare], ?_, ?_⟩
  · simpa only [mul_assoc] using hG.const_mul (C * K)
  intro d hd
  filter_upwards [ae_good F] with q hq t ht
  have h1 := hn d (q, t) hd
  have e : (∏ h, ((formU F).lineAt (gramD (q, t)) h).re ^ powersU τ h)⁻¹ =
      ∏ n : Fin 14, (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ ^ τ.2.den.count n.val := by
    rw [Fin.prod_univ_add (a := 14) (b := 3)]
    have e1 (i : Fin 3) : powersU τ (Fin.natAdd 14 i) = 0 :=
      List.count_eq_zero.2 fun hn => absurd (hf.den _ hn) (by simp)
    simp only [e1, pow_zero, Finset.prod_const_one, mul_one, ← Finset.prod_inv_distrib, inv_pow]
    rfl
  have hr (n : Fin 14) : 0 ≤ (((formU F).lineAt (gramD (q, t)) (linesU n)).re)⁻¹ := by
    refine inv_nonneg.2 (le_trans ?_ (lineBound F n (q, t)))
    have h2 : 0 ≤ sizeSq F n (q, t) := by unfold sizeSq; positivity
    have h3 (i : Fin 4) : 0 ≤ lengthS (QED.DimReg.spatial q i) := Real.sqrt_nonneg _
    have h4 : 0 ≤ lineRest n (q, t) := by
      have a0 := h3 0
      have a1 := h3 1
      have a2 := h3 2
      simp only [lineRest]
      split_ifs <;> positivity
    positivity
  have h2 : (∏ h, ((formU F).lineAt (gramD (q, t)) h).re ^ powersU τ h)⁻¹ ≤
      K * ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val := by
    rw [e, hK, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun n _ => pow_nonneg (hr n) _) fun n _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hr n) (inv_re_le hq ht n) _
  have h3 : 0 ≤ (∏ h, ((formU F).lineAt (gramD (q, t)) h).re ^ powersU τ h)⁻¹ := by
    rw [e]
    exact Finset.prod_nonneg fun n _ => pow_nonneg (hr n) _
  have h4 := weightF_nonneg zero_le_one (lenD_nonneg (q, t)) (τ.1 ++ τ.2.word)
  rw [div_eq_mul_inv]
  calc _ ≤ (C * weightF 1 (lenD (q, t)) (τ.1 ++ τ.2.word)) *
        (K * ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) := by gcongr
    _ = C * K * (weightF 1 (lenD (q, t)) (τ.1 ++ τ.2.word) *
        ∏ n : Fin 14, invLine F q t n ^ τ.2.den.count n.val) := by ring
    _ ≤ C * K * (G q * (1 + t) ^ (-spare)) := by
      have := hb q hq t ht
      gcongr
    _ = _ := by ring

end QED.FourLoop.LoopD

end

end
