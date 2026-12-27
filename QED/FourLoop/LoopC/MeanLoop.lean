/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkMatrix
public import QED.FourLoop.LoopC.LinkSplit
public import QED.FourLoop.LoopC.MeanPattern

/-!
# Group IV(c): the closed loop without the mean

* `weightF_le_prod`: the size of a word whose propagators have the momenta `v i`;
* `norm_loopQ_one_le`: **the bound of the closed loop** at `s = 1`: each of its lines gives the
  inverse of one plus the length of its momentum, for each of its powers;
* `words_of_isTerm`: **the words of the products**: a closed loop and an open line without the loop
  momentum, and each index occurs twice or not at all, at most once in the loop;
* `integrable_reflect`: a function of the momenta stays integrable after the reflection of the loop
  momentum.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (lenAt lenAt_nonneg)

/-! ### The bound of the loop -/

/-- The size of a word with propagators of the momenta `v i`, with a bound `A i` for each. -/
theorem weightF_le_prod {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → V}
    (hv : Function.Injective v) {m : ℝ} (hm : 0 ≤ m) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) {A : Fin n → ℝ}
    (hA : ∀ i, m + r (v i) ≤ A i) : ∀ {l : List (Factor V)},
      (∀ z ∈ l, (∃ q, z = .site (.idx q)) ∨ ∃ i, z = .prop (v i)) →
        weightF m r l ≤ ∏ i, A i ^ propCount (fun w => decide (w = v i)) l
  | [], _ => by simp [weightF, propCount]
  | z :: l, h => by
    have h1 := weightF_le_prod hv hm hr hA (l := l) fun z hz => h z (by simp [hz])
    have hA0 (i : Fin n) : 0 ≤ A i := (add_nonneg hm (hr _)).trans (hA i)
    rcases h z (by simp) with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · simpa [weightF, sizeF, propCount] using h1
    · have e : ∏ i, A i ^ propCount (fun w => decide (w = v i)) (.prop (v j) :: l) =
          A j * ∏ i, A i ^ propCount (fun w => decide (w = v i)) l := by
        simp only [propCount, decide_eq_true_eq, hv.eq_iff, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j (fun i _ hi => by rw [ite_eq_right hi.symm, pow_zero])
          (by simp)]
        simp
      rw [e]
      exact mul_le_mul (hA j) h1 (weightF_nonneg hm hr l) (hA0 j)

/-- One plus the length of a momentum of the closed loop. -/
noncomputable def sizeL (i : Fin 3) (x : Point) : ℝ :=
  1 + ‖momOf (coefC (loopLine i)) x.1‖ + |x.2|

theorem one_le_sizeL (i : Fin 3) (x : Point) : 1 ≤ sizeL i x := by
  unfold sizeL
  linarith [norm_nonneg (momOf (coefC (loopLine i)) x.1), abs_nonneg x.2]

theorem sum_sq_le (v : Fin 4 → ℝ) : ∑ μ, v μ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h (μ : Fin 4) : v μ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v μ) 2
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

theorem norm_sq_le (v : Fin 4 → ℝ) : ‖v‖ ^ 2 ≤ ∑ μ, v μ ^ 2 := by
  have h0 : 0 ≤ ∑ μ, v μ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) h0).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun μ => Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun μ => v μ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)

/-- The length of a momentum of the closed loop. -/
theorem len_loop_le_size (i : Fin 3) (x : Point) :
    lenAt path x (coefC (loopLine i)) ≤ 2 * sizeL i x := by
  have h1 := len_loop_le _ (loopLine_mem i) x
  have h2 := sum_sq_le (momOf (coefC (loopLine i)) x.1)
  have h3 := norm_nonneg (momOf (coefC (loopLine i)) x.1)
  have h4 := abs_nonneg x.2
  have h5 := one_le_sizeL i x
  refine le_of_sq_le_sq (h1.trans ?_) (by linarith)
  rw [← sq_abs x.2]
  unfold sizeL
  nlinarith [mul_nonneg h3 h4]

/-- A line of the closed loop is at least the square of its size, up to a factor. -/
theorem le_line_size {m₀ M : ℝ} (hm₀ : 1 / 2 < m₀) (hM : m₀ ≤ M) (i : Fin 3) (x : Point) :
    min 1 (m₀ ^ 2 - 1 / 4) / 3 * sizeL i x ^ 2 ≤ ‖lineS M x 1 (loopLine i)‖ := by
  have hc : 0 < min 1 (m₀ ^ 2 - 1 / 4) := lt_min one_pos (by nlinarith)
  have h1 : min 1 (m₀ ^ 2 - 1 / 4) ≤ 1 := min_le_left _ _
  have h2 : min 1 (m₀ ^ 2 - 1 / 4) ≤ M ^ 2 - 1 / 4 := (min_le_right _ _).trans (by nlinarith)
  set c := min 1 (m₀ ^ 2 - 1 / 4)
  have h3 := norm_sq_le (momOf (coefC (loopLine i)) x.1)
  have h4 := (le_re_loop (M := M) _ (loopLine_mem i) x).trans (Complex.re_le_norm _)
  rw [← lineS_one] at h4
  refine le_trans ?_ h4
  set a := ‖momOf (coefC (loopLine i)) x.1‖ with ha
  have h5 : sizeL i x ^ 2 ≤ 3 * (1 + a ^ 2 + x.2 ^ 2) := by
    rw [← sq_abs x.2, sizeL, ← ha]
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - |x.2|), sq_nonneg (a - |x.2|)]
  have h6 : c / 3 * sizeL i x ^ 2 ≤ c * (1 + a ^ 2 + x.2 ^ 2) := by
    calc _ ≤ c / 3 * (3 * (1 + a ^ 2 + x.2 ^ 2)) := by gcongr
      _ = _ := by ring
  have h7 : c * (a ^ 2 + x.2 ^ 2) ≤ 1 * (a ^ 2 + x.2 ^ 2) := by gcongr
  linarith

theorem loopLine_injective : Function.Injective fun i => coefC (loopLine i) := by decide

/-- **The bound of the closed loop**: each line gives the inverse of its size. -/
theorem norm_loopQ_one_le {l w : List (Factor Mom)} {p : Fin 3 → ℕ} (hl : LoopWord l)
    (hq : ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2))
    (hp : ∀ i, p i = propCount (fun v => decide (v = coefC (loopLine i))) l) {m₀ m : ℝ}
    (hm₀ : 1 / 2 < m₀) (hm : m₀ ≤ m) : ∃ C, 0 ≤ C ∧ ∀ (d M : ℝ) (x : Point), |d| ≤ 5 → m₀ ≤ M →
      M ≤ m → ‖loopQ d M p l w x 1‖ ≤ C * weightF 1 (lenAt path x) w *
        ∏ i, ((1 + ‖momOf (coefC (loopLine i)) x.1‖ + |x.2|) ^ p i)⁻¹ := by
  obtain ⟨C, hC, h⟩ := norm_twoWord_le (V := Mom) l.length w.length 5
  have hc : 0 < min 1 (m₀ ^ 2 - 1 / 4) / 3 := div_pos (lt_min one_pos (by nlinarith)) three_pos
  set c := min 1 (m₀ ^ 2 - 1 / 4) / 3
  refine ⟨C * ∏ i, ((m + 2) / c) ^ p i, mul_nonneg hC (Finset.prod_nonneg fun i _ =>
    pow_nonneg (div_nonneg (by linarith) hc.le) _), fun d M x hd hM hM' => ?_⟩
  have hr := lenAt_nonneg path x
  have e : (fun v => nrm (compS x 1 v)) = lenAt path x := by
    funext v
    simp only [nrm, lenAt, compS_one]
  have hW : 0 ≤ weightF 1 (lenAt path x) w := weightF_nonneg zero_le_one hr w
  have hM0 : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have k1 := h (d : ℂ) (M : ℂ) 1 (dotS x 1) (lenAt path x) (by rwa [Complex.norm_real])
    (fun v w => by rw [← e]; exact norm_dot_le _ _) hr l w le_rfl le_rfl hq
  rw [hM0, norm_one] at k1
  have k2 : weightF M (lenAt path x) l ≤ ∏ i, ((m + 2) * sizeL i x) ^ p i := by
    simp only [hp]
    refine weightF_le_prod loopLine_injective (by linarith) hr (fun i => ?_) fun z hz => ?_
    · have h1 := len_loop_le_size i x
      have h2 := one_le_sizeL i x
      nlinarith
    · have e : coefC (loopLine 0) = lU ∧ coefC (loopLine 1) = lU + k₁ ∧
          coefC (loopLine 2) = lU + k₃ := by decide
      rcases hl.mem z hz with hz | rfl | rfl | rfl
      · exact .inl hz
      · exact .inr ⟨0, by rw [e.1]⟩
      · exact .inr ⟨1, by rw [e.2.1]⟩
      · exact .inr ⟨2, by rw [e.2.2]⟩
  have k3 : ∏ i, (c * sizeL i x ^ 2) ^ p i ≤ ‖∏ i, lineS M x 1 (loopLine i) ^ p i‖ := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity) (le_line_size hm₀ hM i x) _
  have hs (i : Fin 3) : 0 < sizeL i x := one_pos.trans_le (one_le_sizeL i x)
  have k4 : 0 < ∏ i, (c * sizeL i x ^ 2) ^ p i := Finset.prod_pos fun i _ => by
    have := hs i
    positivity
  rw [loopQ, norm_div]
  calc _ ≤ C * ((∏ i, ((m + 2) * sizeL i x) ^ p i) * weightF 1 (lenAt path x) w) /
        ∏ i, (c * sizeL i x ^ 2) ^ p i := by
        refine div_le_div₀ (mul_nonneg hC (mul_nonneg (Finset.prod_nonneg fun i _ =>
          pow_nonneg (mul_nonneg (by linarith) (hs i).le) _) hW)) (k1.trans ?_) k4 k3
        gcongr
    _ = C * weightF 1 (lenAt path x) w * ((∏ i, ((m + 2) * sizeL i x) ^ p i) /
        ∏ i, (c * sizeL i x ^ 2) ^ p i) := by ring
    _ = C * weightF 1 (lenAt path x) w * ((∏ i, ((m + 2) / c) ^ p i) *
        ∏ i, (sizeL i x ^ p i)⁻¹) := by
        rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have := (hs i).ne'
        rw [← div_pow, ← inv_pow, ← mul_pow]
        congr 1
        field_simp
    _ = _ := by
        unfold sizeL
        ring

/-! ### The words -/

/-- No momentum of the factor contains the loop momentum. -/
def noLoop : Factor Mom → Bool
  | .site (.vec v) => decide (v 2 = 0)
  | .site (.idx q) => decide (q < 6)
  | .prop v => decide (v 2 = 0)

/-- An open line without the loop momentum, in which the indices `0, 1, 2` occur once and the index
`5` occurs twice or not at all. -/
def lineOk (b : Term) : Bool := b.word.all noLoop && decide (countF 0 b.word = 1) &&
  decide (countF 1 b.word = 1) && decide (countF 2 b.word = 1) && decide (countF 3 b.word = 0) &&
    decide (countF 4 b.word = 0) && decide (countF 5 b.word = 0 ∨ countF 5 b.word = 2)

theorem lineOk_openLines : ∀ b ∈ openLines, lineOk b = true := by decide

theorem countF_eq_zero {q : ℕ} (hq : 6 ≤ q) {w : List (Factor Mom)} (h : w.all noLoop = true) :
    countF q w = 0 := by
  rw [List.all_eq_true] at h
  refine List.countP_eq_zero.2 fun z hz => ?_
  have h1 := h z hz
  rcases z with (v | r) | v <;> simp_all [noLoop]
  omega

theorem loopWord_of_mem : ∀ a ∈ loops lU, LoopWord a.word := by
  intro a ha
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨fun z hz => ?_, ⟨2, rfl⟩, rfl⟩
    simp only [ix, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The words of the products.** -/
theorem words_of_isTerm {τ : List (Factor Mom) × Term} (h : IsTerm τ) :
    LoopWord τ.1 ∧ LineWord τ.2.word ∧ ∀ q, countF q τ.1 ≤ 1 ∧
      (countF q τ.1 + countF q τ.2.word = 0 ∨ countF q τ.1 + countF q τ.2.word = 2) := by
  obtain ⟨a, ha, b, hb, e, he, rfl⟩ : ∃ a ∈ loops lU, ∃ b ∈ openLines, ∃ e ∈ ends, (a.word,
      (⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩ : Term)) = τ := by
    simp only [IsTerm, subTerms, treeTerms, slashTerms, full, List.mem_append, List.mem_flatMap,
      List.mem_map] at h
    simp only [openLines, List.mem_append]
    rcases h with (⟨a, ha, b, hb, e, he, h⟩ | ⟨a, ha, b, hb, e, he, h⟩) | ⟨a, ha, b, hb, e, he, h⟩
    · exact ⟨a, ha, b, .inl (.inl hb), e, he, h⟩
    · exact ⟨a, ha, b, .inl (.inr hb), e, he, h⟩
    · exact ⟨a, ha, b, .inr hb, e, he, h⟩
  have h1 := lineOk_openLines b hb
  simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨h1, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := h1
  have h2 : ∀ e ∈ ends, e.word.all noLoop = true := by decide
  have h3 : ∀ z ∈ b.word ++ e.word, noLoop z = true := fun z hz =>
    (List.mem_append.1 hz).elim (List.all_eq_true.1 h1 z) (List.all_eq_true.1 (h2 e he) z)
  refine ⟨loopWord_of_mem a ha, ⟨fun v hv => ?_, fun v hv => ?_⟩, fun q => ?_⟩
  · simpa [noLoop] using h3 _ hv
  · simpa [noLoop] using h3 _ hv
  · change countF q a.word ≤ 1 ∧ (countF q a.word + countF q (b.word ++ e.word) = 0 ∨
      countF q a.word + countF q (b.word ++ e.word) = 2)
    rw [countF_append, countF_loops a ha, countF_ends e he]
    rcases Nat.lt_or_ge q 6 with hq | hq
    · interval_cases q <;> simp_all
    · rw [countF_eq_zero hq h1, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

/-! ### The reflection -/

/-- A function of the momenta stays integrable after the reflection of the loop momentum. -/
theorem integrable_reflect {G : (Fin 4 → Fin 4 → ℝ) → ℝ} (h : Integrable G) :
    Integrable fun k => G (Function.update k 2 (-k 2)) := by
  have h1 := volume_preserving_pi
    (f := fun (a : Fin 4) (v : Fin 4 → ℝ) => if a = 2 then -v else v) fun a => by
      by_cases ha : a = 2
      · simpa only [ha, ite_true] using
          Measure.measurePreserving_neg (volume : Measure (Fin 4 → ℝ))
      · simp only [ha, ite_false]
        exact MeasurePreserving.id _
  have h2 : (fun k : Fin 4 → Fin 4 → ℝ => fun a => if a = 2 then -k a else k a) =
      fun k => Function.update k 2 (-k 2) := by
    funext k a
    by_cases ha : a = 2
    · subst ha; simp
    · simp [ha]
  rw [h2] at h1
  exact h1.integrable_comp_of_integrable h

end QED.FourLoop.LoopC

end
