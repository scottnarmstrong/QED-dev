/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.List.GetD
public import QED.FourLoop.LoopD.LineModel

/-!
# Group IV(d): the bounds for the sums over the words

* `mom8`, `loopN`, `lineW`: the eight momenta of the traces, and the loop in their numbers;
* `symI`, `symbol_eq`: the factors of the coefficients as linear forms;
* `coefP`: the coefficient of a word as a polynomial with integer coefficients;
* `computed_bounds`: **the bounds for the sum over any part of the words**: coefficients below
  `2 ^ 45`, degrees at most `boxL` in the lines `8` and `10`, `4` in the dimension and `15` in the
  other variables.

The bounds hold without any cancellation.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Nat
open QED.DimReg.FormalTrace QED.FourLoop.TraceModel
open QED.FourLoop.LoopC (Mom siteLetter dotOf kind degI degreeOf_form15)

namespace QED.FourLoop.LoopD

/-! ### The words in the numbers of the momenta -/

/-- The momenta that occur in the traces of a family. -/
def mom8 (F : Fin 3) : Fin 8 → Mom :=
  ![ring F 0, ring F 1, ring F 2, ring F 3, lineVec 1, lineVec 3, lineVec 5, LoopC.ext]

/-- The number of a letter. -/
def idx8 (c : ℕ) : Fin 8 := if c = 1 then 4 else if c = 3 then 5 else if c = 5 then 6 else 7

theorem mom8_idx8 (F : Fin 3) (c : ℕ) : mom8 F (idx8 c) = lineVec c := by
  unfold idx8 lineVec
  split_ifs <;> rfl

/-- The loop, with the numbers of the momenta. -/
def loopN (F : Fin 3) : List (Factor (Fin 8)) := (List.finRange 4).flatMap fun j =>
  [.site (.idx (ord F j)), .prop (Fin.castLE (by norm_num) j)]

theorem loopN_eq : ∀ F, loopWord F = (loopN F).map (Factor.on (mom8 F)) := by decide +kernel

/-- The loop with the letters of a word. -/
def lineW (F : Fin 3) (w : List ℕ) : List (Factor (Fin 8)) :=
  (loopN F).map (Factor.sub (siteLetter idx8 w))

theorem lineW_eq (F : Fin 3) (w : List ℕ) : (loopWord F).map (Factor.sub (siteLetter lineVec w)) =
    (lineW F w).map (Factor.on (mom8 F)) := by
  rw [loopN_eq, lineW, List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with (v | q) | v
  · rfl
  · simp only [Function.comp_apply, Factor.on, Letter.on, Factor.sub, Letter.sub, siteLetter]
    rcases w[q]? with _ | c
    · rfl
    · by_cases hc : c < 8
      · simp only [hc, ite_true, mom8_idx8]
      · simp only [hc, ite_false]
  · rfl

/-- The coefficients of the scalar product of two combinations of the momenta. -/
def dotI (F : Fin 3) (v w : Mom) : Fin 15 → ℤ := ∑ a, ∑ b, (v a * w b) • gramI F a b

theorem dotOf_gramP (F : Fin 3) (v w : Mom) : dotOf (gramP F) v w = form15 (dotI F v w) := by
  simp only [dotI, map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zsmul_eq_mul, Int.cast_mul, gramP]

/-- The scalar products of the eight momenta. -/
noncomputable def dot8 (F : Fin 3) (v w : Fin 8) : PolyZ :=
  dotOf (gramP F) (mom8 F v) (mom8 F w)

theorem dot8_eq (F : Fin 3) (v w : Fin 8) :
    dot8 F v w = form15 (dotI F (mom8 F v) (mom8 F w)) := dotOf_gramP F _ _

theorem wordTrace_line (F : Fin 3) (w : List ℕ) :
    wordTrace (X none) (dotOf (gramP F)) 1 ((loopWord F).map (Factor.sub (siteLetter lineVec w))) =
      wordTrace (X none) (dot8 F) 1 (lineW F w) := by
  rw [lineW_eq]
  exact (wordTrace_on _ _ (mom8 F) (fun _ _ => rfl) _).symm

/-- Every index occurs twice or not at all. -/
theorem countF_lineW (F : Fin 3) {w : LineWord} (hw : w ∈ lineWords) (q : ℕ) :
    countF q (lineW F w.1) = 0 ∨ countF q (lineW F w.1) = 2 := by
  have h1 : countF q (lineW F w.1) = (LoopC.namesOf w.1 (loopWord F)).count q := by
    rw [← LoopC.countF_sub q w.1 lineVec, lineW_eq]
    induction lineW F w.1 with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons, countF, countF, List.countP_cons, List.countP_cons, ← countF, ← countF, ih]
      rcases z with (v | r) | v <;> rfl
  have h2 : ∀ F, ∀ w ∈ lineWords, ∀ q ∈ LoopC.namesOf w.1 (loopWord F),
      (LoopC.namesOf w.1 (loopWord F)).count q = 2 := by decide +kernel
  rw [h1]
  by_cases hq : q ∈ LoopC.namesOf w.1 (loopWord F)
  · exact .inr (h2 F w hw q hq)
  · exact .inl (List.count_eq_zero.2 hq)

/-! ### The factors of the coefficients -/

/-- The factors of the coefficients as linear forms. They are the same in the three families. -/
def symI (i : ℕ) : Fin 15 → ℤ :=
  let u := unitC
  [2 • u 4, 2 • u 5, 2 • u 6, u 4 + u 5 - u 1 - u 14, u 4 + u 6 + u 13 - u 0 - u 3 - u 14,
    u 5 + u 6 - u 2 - u 14, u 4 - u 0 - u 14, u 11 - u 14, u 6 - u 3 - u 14].getD i 0

theorem symbol_eq (F : Fin 3) (i : ℕ) : symbol (dotOf (gramP F)) i = form15 (symI i) := by
  have h1 : form15 (unitC 14) = 1 := form15_unit 14
  rcases Nat.lt_or_ge i 9 with hi | hi
  · have h : ∀ F, dotI F (lineVec 1) (lineVec 1) + unitC 14 = symI 0 ∧
        dotI F (lineVec 3) (lineVec 3) + unitC 14 = symI 1 ∧
        dotI F (lineVec 5) (lineVec 5) + unitC 14 = symI 2 ∧
        dotI F (lineVec 1) (lineVec 3) = symI 3 ∧ dotI F (lineVec 1) (lineVec 5) = symI 4 ∧
        dotI F (lineVec 3) (lineVec 5) = symI 5 ∧ dotI F (lineVec 1) (lineVec 7) = symI 6 ∧
        dotI F (lineVec 3) (lineVec 7) = symI 7 ∧ dotI F (lineVec 5) (lineVec 7) = symI 8 := by
      decide +kernel
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h F
    interval_cases i
    · rw [← e0, map_add, h1, ← dotOf_gramP]; rfl
    · rw [← e1, map_add, h1, ← dotOf_gramP]; rfl
    · rw [← e2, map_add, h1, ← dotOf_gramP]; rfl
    · rw [← e3, ← dotOf_gramP]; rfl
    · rw [← e4, ← dotOf_gramP]; rfl
    · rw [← e5, ← dotOf_gramP]; rfl
    · rw [← e6, ← dotOf_gramP]; rfl
    · rw [← e7, ← dotOf_gramP]; rfl
    · rw [← e8, ← dotOf_gramP]; rfl
  · have h2 : symI i = 0 := by
      rw [symI, List.getD_eq_default _ _ (by simpa using hi)]
    rw [h2, map_zero, symbol, List.getD_eq_default _ _ (by simpa using hi)]

/-- The coefficient of a word. -/
noncomputable def coefP (F : Fin 3) (w : LineWord) : PolyZ :=
  lineCoef (X none) (dotOf (gramP F)) w.2

/-! ### The sizes -/

/-- A thousand times the weights of the momenta. -/
def weight8 (F : Fin 3) : Fin 8 → ℕ :=
  ![![2646, 2000, 2646, 2500, 2646, 2000, 2646, 1134],
    ![2500, 2000, 3200, 2500, 2500, 2000, 3600, 1250],
    ![2858, 4900, 2858, 3429, 2450, 3500, 2450, 1225]] F

/-- **The size of a scalar product is at most the product of the weights.** -/
theorem sizeC_dot8 : ∀ F v w, 1000000 * sizeC (dotI F (mom8 F v) (mom8 F w)) ≤
    weight8 F v * weight8 F w := by decide +kernel

/-- The size of the coefficient of a word. -/
def coefN (s : List (ℕ × ℤ × ℤ × ℤ)) : ℕ := (s.map fun t =>
  (t.2.1.natAbs + t.2.2.1.natAbs + t.2.2.2.natAbs) *
    ((digits 8 t.1).map fun i => sizeC (symI i)).prod).sum

/-- A thousand times the size of a factor. -/
def size8 (F : Fin 3) : Factor (Fin 8) → ℕ
  | .site (.vec v) => weight8 F v
  | .site (.idx _) => 1000
  | .prop v => 1000 + weight8 F v

theorem coefSum_coefP (F : Fin 3) (w : LineWord) : coefSum (coefP F w) ≤ coefN w.2 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  rw [coefP, lineCoef, coefN, Nat.cast_list_sum, List.map_map]
  refine LoopC.size_list_sum hs _ _ _ fun t _ => ?_
  have h1 : coefSum (((digits 8 t.1).map (symbol (dotOf (gramP F)))).prod) ≤
      ((digits 8 t.1).map fun i => (sizeC (symI i) : ℝ)).prod :=
    LoopC.size_list_prod hs _ _ _ fun i _ => by rw [symbol_eq]; exact coefSum_form15_le _
  have hX : coefSum (X none : PolyZ) ≤ 1 := (coefSum_X _).le
  have h2 : coefSum
      ((t.2.1 : PolyZ) + (t.2.2.1 : PolyZ) * X none + (t.2.2.2 : PolyZ) * X none ^ 2) ≤
      |(t.2.1 : ℝ)| + |(t.2.2.1 : ℝ)| + |(t.2.2.2 : ℝ)| := by
    refine (hs.add _ _).trans (add_le_add ((hs.add _ _).trans (add_le_add
      (coefSum_intCast _).le ?_)) ?_)
    · exact (hs.mul_le (coefSum_intCast _).le hX).trans_eq (mul_one _)
    · refine (hs.mul_le (coefSum_intCast _).le ?_).trans_eq (mul_one _)
      rw [pow_two]
      exact (hs.mul_le hX hX).trans_eq (one_mul _)
  refine (hs.mul_le h2 h1).trans_eq ?_
  rw [Function.comp_apply, Nat.cast_mul, Nat.cast_list_prod, List.map_map]
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem length_lineW (F : Fin 3) (w : List ℕ) : (lineW F w).length = 8 := by
  rw [lineW, List.length_map]
  revert F
  decide +kernel

theorem coefSum_line (F : Fin 3) {w : LineWord} (hw : w ∈ lineWords) :
    coefSum (wordTrace (X none) (dot8 F) 1 (lineW F w.1)) ≤
      ((4 * 105 * ((lineW F w.1).map (size8 F)).prod : ℕ) : ℝ) / 1000 ^ 8 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have h := size_wordTrace hs (ρ := 1) (r := fun v => (weight8 F v : ℝ) / 1000)
    (p := fun v => 1 + (weight8 F v : ℝ) / 1000) (D := X none) (m := 1) (B := dot8 F)
    le_rfl (by rw [coefSum_X, one_pow]) (fun v u => by
      rw [dot8_eq]
      refine (coefSum_form15_le _).trans ?_
      have h1 : (1000000 * sizeC (dotI F (mom8 F v) (mom8 F u)) : ℝ) ≤
          weight8 F v * weight8 F u := by exact_mod_cast sizeC_dot8 F v u
      rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]
      linarith) (fun v => by positivity) (fun v => add_le_add_left hs.one _) _ (countF_lineW F hw)
  have h2 (l : List (Factor (Fin 8))) : (l.map (sizeP 1 (fun v => (weight8 F v : ℝ) / 1000)
      fun v => 1 + (weight8 F v : ℝ) / 1000)).prod =
        (((l.map (size8 F)).prod : ℕ) : ℝ) / 1000 ^ l.length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have h3 : sizeP 1 (fun v => (weight8 F v : ℝ) / 1000)
          (fun v => 1 + (weight8 F v : ℝ) / 1000) z = (size8 F z : ℝ) / 1000 := by
        rcases z with (v | q) | v
        · rfl
        · simp [sizeP, sizeL, size8]
        · simp only [sizeP, size8]
          push_cast
          ring
      rw [List.map_cons, List.prod_cons, ih, h3, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ', div_mul_div_comm, Nat.cast_mul]
  have h3 : (8 - 1)‼ = 105 := by decide
  rw [h2, length_lineW, h3] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- The bound for the words `W`, times `1000 ^ 8`. -/
def boundN (F : Fin 3) (W : List LineWord) : ℕ := (W.map fun w =>
  coefN w.2 * (4 * 105 * ((lineW F w.1).map (size8 F)).prod)).sum

theorem boundN_lt : ∀ F, boundN F lineWords < 2 ^ 45 * 1000 ^ 8 := by
  have h (i : ℕ) : sizeC (symI i) = [2, 2, 2, 4, 6, 4, 3, 2, 3].getD i 0 := by
    have h1 : ∀ i < 9, sizeC (symI i) = [2, 2, 2, 4, 6, 4, 3, 2, 3].getD i 0 := by decide +kernel
    rcases Nat.lt_or_ge i 9 with hi | hi
    · exact h1 i hi
    · rw [symI, List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by simpa using hi)]
      decide +kernel
  simp only [boundN, coefN, h]
  decide +kernel

variable {F : Fin 3} {W : List LineWord}

theorem coefSum_linePoly (hW : W.Sublist lineWords) :
    coefSum (linePoly F W (coefP F)) < 2 ^ 45 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have h1 : coefSum (linePoly F W (coefP F)) ≤ (boundN F W : ℝ) / 1000 ^ 8 := by
    rw [linePoly]
    refine (LoopC.size_list_sum hs _ _ (fun w => ((coefN w.2 * (4 * 105 *
      ((lineW F w.1).map (size8 F)).prod) : ℕ) : ℝ) / 1000 ^ 8) fun w hw => ?_).trans_eq ?_
    · rw [wordTrace_line, Nat.cast_mul, mul_div_assoc]
      exact hs.mul_le (coefSum_coefP _ _) (coefSum_line F (hW.subset hw))
    · simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right, boundN, Nat.cast_list_sum, List.map_map]
      rfl
  have h2 : boundN F W ≤ boundN F lineWords := (hW.map _).sum_le_sum fun _ _ => Nat.zero_le _
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast h2.trans_lt (boundN_lt F)

/-! ### The degrees -/

/-- The number of powers of a packed line, minus one. -/
def boxL (F : Fin 3) : ℕ := if F = 2 then 4 else 3

/-- Twice the weights of the momenta for the degrees: in the line `8`, in the line `10`, in the
other variables and in the dimension. -/
def deg8 (F : Fin 3) (c : Fin 4) : Fin 8 → ℕ :=
  ![if F = 2 then ![1, 1, 1, 1, 1, 1, 0, 0] else ![2, 0, 0, 0, 2, 0, 0, 0],
    if F = 2 then ![1, 1, 1, 1, 0, 1, 1, 0] else ![0, 0, 2, 0, 0, 0, 2, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0]] c

/-- The bounds of the degrees. -/
def box (F : Fin 3) (c : Fin 4) : ℕ := ![boxL F, boxL F, 15, 4] c

/-- The bounds of the degrees of the coefficients. -/
def coefD (c : Fin 4) : ℕ := ![0, 0, 8, 2] c

theorem degI_dot8 : ∀ F i v w, 2 * degI i (dotI F (mom8 F v) (mom8 F w)) ≤
    deg8 F (kind i) v + deg8 F (kind i) w := by decide +kernel

theorem degI_sym (i : Option (Fin 14)) (n : ℕ) :
    degI i (symI n) ≤ if kind i = 2 then 1 else 0 := by
  have h : ∀ i, ∀ n < 9, degI i (symI n) ≤ if kind i = 2 then 1 else 0 := by decide +kernel
  have h0 : ∀ i, degI i 0 = 0 := by decide +kernel
  rcases Nat.lt_or_ge n 9 with hn | hn
  · exact h i n hn
  · rw [symI, List.getD_eq_default _ _ (by simpa using hn), h0]
    exact Nat.zero_le _

theorem length_digits (m n : ℕ) : (digits m n).length ≤ m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [digits]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem degree_coefP (i : Option (Fin 14)) (w : LineWord) :
    degreeOf i (coefP F w) ≤ coefD (kind i) := by
  have hs := isDegree_degreeOf i
  rw [coefP, lineCoef]
  refine LoopC.degree_list_sum hs _ _ fun t _ => ?_
  have h1 : degreeOf i ((digits 8 t.1).map (symbol (dotOf (gramP F)))).prod ≤
      8 * if kind i = 2 then 1 else 0 := by
    refine (LoopC.degree_list_prod hs _ _ (fun _ => if kind i = 2 then 1 else 0) fun n _ => by
      rw [symbol_eq]; exact (degreeOf_form15 i _).trans (degI_sym i n)).trans ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (length_digits 8 _)
  have hX : degreeOf i (X none : PolyZ) ≤ if kind i = 3 then 1 else 0 := by
    rcases i with _ | j
    · exact (degreeOf_X_self _).le
    · rw [degreeOf_X_of_ne (by simp)]
      exact Nat.zero_le _
  have hX2 : degreeOf i (X none ^ 2 : PolyZ) ≤ 2 * if kind i = 3 then 1 else 0 := by
    rw [pow_two]
    have := hs.mul (X none : PolyZ) (X none)
    omega
  have hc (c : ℤ) (p : PolyZ) : degreeOf i ((c : PolyZ) * p) ≤ degreeOf i p := by
    refine (hs.mul _ _).trans_eq ?_
    rw [degreeOf_intCast, zero_add]
  have h2 : degreeOf i
      ((t.2.1 : PolyZ) + (t.2.2.1 : PolyZ) * X none + (t.2.2.2 : PolyZ) * X none ^ 2) ≤
      2 * if kind i = 3 then 1 else 0 := by
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)
    · rw [degreeOf_intCast]; exact Nat.zero_le _
    · exact (hc _ _).trans (hX.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    · exact (hc _ _).trans hX2
  have h3 : ∀ c : Fin 4, (2 * if c = 3 then 1 else 0) + (8 * if c = 2 then 1 else 0) ≤
      coefD c := by decide
  exact (hs.mul _ _).trans ((Nat.add_le_add h2 h1).trans (h3 _))

/-- The degree of a factor. -/
def degL (F : Fin 3) (c : Fin 4) : Factor (Fin 8) → ℕ :=
  degF (if c = 3 then 1 else 0) (deg8 F c) (deg8 F c)

/-- **The degrees of the sum over the words**, in the dimension and in the fourteen variables. -/
theorem degree_linePoly (hW : W.Sublist lineWords) (i : Option (Fin 14)) :
    degreeOf i (linePoly F W (coefP F)) ≤ box F (kind i) := by
  have key : ∀ F, ∀ c : Fin 4, ∀ w ∈ lineWords,
      2 * coefD c + ((lineW F w.1).map (degL F c)).sum ≤ 2 * box F c + 1 := by decide +kernel
  rw [linePoly]
  refine LoopC.degree_list_sum (isDegree_degreeOf i) _ _ fun w hw => ?_
  have h := degree_wordTrace (isDegree_degreeOf i) (D := (X none : PolyZ)) (M := 1)
    (B := dot8 F) (s := if kind i = 3 then 1 else 0) (e := deg8 F (kind i))
    (f := deg8 F (kind i)) (by
      rcases i with _ | j
      · exact (degreeOf_X_self _).le
      · rw [degreeOf_X_of_ne (by simp)]
        exact Nat.zero_le _) (fun v u => by
      rw [dot8_eq]
      exact (Nat.mul_le_mul_left 2 (degreeOf_form15 i _)).trans (degI_dot8 _ i v u))
    (fun v => by rw [(isDegree_degreeOf i).one]; exact Nat.zero_le _) (fun v => le_rfl)
    _ (countF_lineW F (hW.subset hw))
  have h1 := degree_coefP (F := F) i w
  have h2 := degreeOf_mul_le i (coefP F w) (wordTrace (X none) (dot8 F) 1 (lineW F w.1))
  have h3 := key F (kind i) w (hW.subset hw)
  rw [degL] at h3
  rw [wordTrace_line]
  omega

/-- **The bounds for the sum over a part of the words.** All coefficients are below `2 ^ 45`, and
the degrees are at most those of `box`. -/
theorem computed_bounds (hW : W.Sublist lineWords) :
    (∀ m, |(linePoly F W (coefP F)).coeff m| < 2 ^ 45) ∧
      ∀ m, (linePoly F W (coefP F)).coeff m ≠ 0 → ∀ i, m i ≤ box F (kind i) :=
  ⟨fun m => by exact_mod_cast (abs_coeff_le _ m).trans_lt (coefSum_linePoly hW), fun m hm i =>
    degreeOf_le_iff.mp (degree_linePoly hW i) m (mem_support_iff.mpr hm)⟩

end QED.FourLoop.LoopD

end
