/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableGroups
public import QED.FourLoop.LoopD.LinePart

/-!
# The value of the group IV(d) from the checks of the generated lists

* `bareAt_eq`: the eighteen diagrams as values of the polynomials `lineTotal`;
* `LineSum`: the statement about the table of the open line that is used here;
* `realHom_linePoly`: with it the sum over the words is `lineTotal`;
* `Piece`, `Piece.Ok`: a group of labels with the lists of the runs, and its check;
* `bareAt_re_pieces`: **the eighteen diagrams are the value of the packed target**, if the checks
  of the groups and of the runs succeed.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Filter Topology
open QED.DimReg.FormalTrace QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceKernel (Tab Tabs)
open QED.FourLoop.LoopC (Mom siteLetter dotOf numer)
open QED.FourLoop.SetThree.Num (Dims toFour)

namespace QED.FourLoop.LoopD

/-! ### The eighteen diagrams -/

/-- The number of a family among the eight families. -/
def famD (F : Fin 3) : Fin 8 := Fin.castLE (by norm_num) F

/-- The combination of the diagrams for the loop `F` as a polynomial in the fourteen variables. -/
def totalD (d : ℝ) (F : Fin 3) : MvPolynomial (Fin 14) ℝ :=
  lineTotal (C d) (dotOf (gramF F X)) (loopWord F)

theorem valueF_appK (F : Fin 3) (d : ℝ) (w : List (Factor Mom)) : valueF F d w =
    appK (famD F) d (fun h => ((powers w h.val : ℕ) : ℤ))
      (twoWord (C d) (dotOf (gramF F X)) 1 1 (loopWord F) w) := by
  have h : numer (C d) 1 (gramF F X) (loopWord F, ⟨1, w, []⟩) =
      twoWord (C d) (dotOf (gramF F X)) 1 1 (loopWord F) w := by
    rw [numer]
    simp
  rw [← h, appK_eq, valueF]
  fin_cases F <;> rfl

/-- The first three factors of the coefficients are the lines `4`, `5`, `6`. -/
theorem symbol_line (F : Fin 3) (j : Fin 3) : symbol (dotOf (gramF F X)) j.val =
    (X (Fin.natAdd 4 (j.castLE (by norm_num : 3 ≤ 10))) : MvPolynomial (Fin 14) ℝ) := by
  have h : ∀ i < 9, symbol (dotOf (gramF F X)) i = realForm 0 (symI i) := by
    intro i hi
    have h1 : realHom 0 (symbol (dotOf (gramP F)) i) = symbol (dotOf (gramF F X)) i := by
      unfold symbol
      interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, map_add, map_one,
        realHom_dot]
    rw [← h1, symbol_eq]
    rfl
  rw [h j (by omega), X_eq]
  fin_cases j <;> exact (realForm_two 0 _).trans (congrArg (2 * ·) (realForm_unit 0 _))

theorem powers_le : ∀ w ∈ wordsP ++ wordsE ++ wordsM, ∀ h : Fin 14,
    powers w h.val ≤ lineTop h := by decide +kernel

/-- The powers of the electron lines that are missing in a product. -/
theorem missing_line (F : Fin 3) (w : List (Factor Mom)) :
    ∏ j : Fin 3, symbol (dotOf (gramF F X)) j.val ^ (3 - powers w (4 + j.val)) =
      missing lineTop fun h => powers w h.val := by
  have h1 (h : ℕ) (h4 : h < 4 ∨ 6 < h) : powers w h = if h ≤ 10 then 1 else 0 := by
    rw [powers, ite_eq_right (by omega)]
  have h0 : ∀ h : Fin 14, (h.val < 4 ∨ 6 < h.val) → lineTop h = if h.val ≤ 10 then 1 else 0 := by
    decide
  have h2 (h : Fin 14) (h4 : h.val < 4 ∨ 6 < h.val) :
      (X h : MvPolynomial (Fin 14) ℝ) ^ (lineTop h - powers w h.val) = 1 := by
    rw [h1 _ h4, h0 _ h4, Nat.sub_self, pow_zero]
  have h3 : ∀ j : Fin 3, lineTop (Fin.natAdd 4 (j.castLE (by norm_num : 3 ≤ 10))) = 3 := by decide
  rw [missing, ← prod_subset (subset_univ (univ.image fun j : Fin 3 =>
    (Fin.natAdd 4 (j.castLE (by norm_num : 3 ≤ 10)) : Fin 14))) fun h _ hh => h2 h ?_,
    prod_image fun i _ j _ h => by simpa [Fin.ext_iff] using h]
  · exact prod_congr rfl fun j _ => by rw [symbol_line, h3]; rfl
  · by_contra h5
    refine hh (mem_image.2 ⟨⟨h.val - 4, by omega⟩, mem_univ _, Fin.ext ?_⟩)
    simp only [Fin.natAdd, Fin.castLE]
    omega

/-- The values of the products of a list of words. -/
theorem appK_overLines (F : Fin 3) (d : ℝ) {W : List (List (Factor Mom))}
    (hW : ∀ w ∈ W, w ∈ wordsP ++ wordsE ++ wordsM) : appK (famD F) d (fun h => (lineTop h : ℤ))
      (overLines (C d) (dotOf (gramF F X)) (loopWord F) W) = (W.map (valueF F d)).sum := by
  rw [overLines, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun w hw => ?_)
  rw [Function.comp_apply, missing_line, appK_missing _ _ (powers_le w (hW w hw)), valueF_appK]

/-- The factor of the target. -/
def factorD (d : ℝ) : ℝ := -(1 / (512 * (d - 1) * (d - 2)))

/-- **The eighteen diagrams** as values of polynomials in the fourteen variables. -/
theorem bareAt_eq {d : ℝ} (h1 : d ≠ 1) (h2 : d ≠ 2) : bareAt d = (factorD d : ℂ) *
    ∑ F : Fin 3, appK (famD F) d (fun h => (lineTop h : ℤ)) (totalD d F) := by
  have key (F : Fin 3) : appK (famD F) d (fun h => (lineTop h : ℤ)) (totalD d F) =
      ((d : ℂ) - 1) * (d - 2) * (wordsP.map (valueF F d)).sum -
        (d - 2) * (wordsE.map (valueF F d)).sum - 2 * (wordsM.map (valueF F d)).sum := by
    have e : totalD d F = C ((d - 1) * (d - 2)) *
        overLines (C d) (dotOf (gramF F X)) (loopWord F) wordsP -
          C (d - 2) * overLines (C d) (dotOf (gramF F X)) (loopWord F) wordsE -
            C 2 * overLines (C d) (dotOf (gramF F X)) (loopWord F) wordsM := by
      rw [totalD, lineTotal]
      simp only [map_mul, map_sub, map_one, map_ofNat]
    rw [e, map_sub, map_sub, appK_C, appK_C, appK_C,
      appK_overLines F d fun w hw => by simp [hw], appK_overLines F d fun w hw => by simp [hw],
      appK_overLines F d fun w hw => by simp [hw]]
    push_cast
    ring
  have h3 : (d : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast h1
  have h4 : (d : ℂ) - 2 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast h2
  simp only [key]
  rw [bareAt, factorD, mul_sum, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  push_cast
  field_simp
  ring

/-- The factor has the limit `-1 / 3072` in four dimensions. -/
theorem tendsto_factorD : Tendsto factorD (𝓝 4) (𝓝 (-(1 / 3072))) := by
  have h : ContinuousAt factorD 4 := by
    unfold factorD
    exact (continuousAt_const.div (by fun_prop) (by norm_num)).neg
  have h1 := h.tendsto
  rw [show factorD 4 = -(1 / 3072) by rw [factorD]; norm_num] at h1
  exact h1

/-- The limit of the factor through the allowed dimensions. -/
theorem factor_ok : Tendsto factorD toFour (𝓝 (-(1 / 3072))) :=
  tendsto_factorD.mono_left nhdsWithin_le_nhds

/-! ### The table of the open line -/

/-- The scalar products in the fourteen variables are symmetric. -/
theorem dot_comm (F : Fin 3) (v w : Mom) :
    dotOf (gramF F X) v w = (dotOf (gramF F X) w v : MvPolynomial (Fin 14) ℝ) := by
  rw [← realHom_dot 0, ← realHom_dot 0, LoopC.dotOf_comm (gramP_comm F)]

/-- The square of the external momentum. -/
theorem dot_ext (F : Fin 3) :
    dotOf (gramF F X) LoopC.ext LoopC.ext = (-1 : MvPolynomial (Fin 14) ℝ) := by
  have h : ∀ F, dotI F LoopC.ext LoopC.ext = -unitC 14 := by decide +kernel
  rw [← realHom_dot 0, dotOf_gramP, h, map_neg, form15_unit, map_neg]
  exact congrArg _ (map_one _)

/-- **The statement about the table of the open line** for the polynomials of the family `F`: the
products of the traces are a sum over the 252 words of traces of the closed loop. -/
def LineSum (d : ℝ) (F : Fin 3) : Prop := totalD d F = (lineWords.map fun w =>
  lineCoef (C d) (dotOf (gramF F X)) w.2 * wordTrace (C d) (dotOf (gramF F X)) 1
    ((loopWord F).map (Factor.sub (siteLetter lineVec w.1)))).sum

theorem map_symbol {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (B : Mom → Mom → R)
    (i : ℕ) : φ (symbol B i) = symbol (fun v w => φ (B v w)) i := by
  rcases Nat.lt_or_ge i 9 with hi | hi
  · unfold symbol
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, map_add, map_one]
  · rw [symbol, List.getD_eq_default _ _ (by simpa using hi), symbol,
      List.getD_eq_default _ _ (by simpa using hi), map_zero]

theorem map_lineCoef {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : R)
    (B : Mom → Mom → R) (s : List (ℕ × ℤ × ℤ × ℤ)) :
    φ (lineCoef d B s) = lineCoef (φ d) (fun v w => φ (B v w)) s := by
  rw [lineCoef, map_list_sum, List.map_map, lineCoef]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  refine congrArg₂ _ (by simp only [map_add, map_mul, map_pow, map_intCast])
    (congrArg _ (List.map_congr_left fun i _ => map_symbol φ B i))

theorem realHom_none (d : ℝ) : realHom d (X none) = C d := eval₂Hom_X' _ _ _

/-- **The sum over the words at a real dimension.** -/
theorem realHom_linePoly {d : ℝ} {F : Fin 3} (h : LineSum d F) :
    realHom d (linePoly F lineWords (coefP F)) = totalD d F := by
  rw [linePoly, map_list_sum, List.map_map, h]
  refine congrArg _ (List.map_congr_left fun w _ => ?_)
  rw [Function.comp_apply, map_mul, coefP, map_lineCoef, map_wordTrace, map_one, realHom_none]
  simp only [realHom_dot]

/-! ### The groups -/

/-- A group of labels: the number of its family, the packed target, and the lists of the runs. -/
structure Piece where
  fam : Fin 3
  goal : Tab
  lists : Tabs

/-- The family and the target of a group. -/
def Piece.pair (G : Piece) : ℕ × Tab := (G.fam.val, G.goal)

/-- The order of the labels in the program. -/
def ordD : ℕ → ℕ := TraceKernel.ord 72041036939001855 8 10

theorem ordD_injOn : Set.InjOn ordD {κ | κ < 16 ^ 14} := ord_injOn (by decide +kernel)

/-- **The check of a group** has succeeded: the sum of its lists is its target. At most `2 ^ n`
lists are added at one time. -/
def Piece.Ok (n : ℕ) (G : Piece) : Prop :=
  checkParts ordD (.plain (.mk false 1 []) n G.lists .nil) 1 G.goal = true

theorem scale_one (L : ℕ →₀ Polynomial ℤ) : scale 1 L = L := by
  ext1 κ
  rw [scale_apply, one_mul]

variable {n : ℕ}

theorem Piece.Ok.eq {G : Piece} (h : G.Ok n) : sumLabels G.lists = back (labels G.goal) := by
  have h1 := checkParts_eq ordD_injOn (ps := .plain (.mk false 1 []) n G.lists .nil) trivial h
  have h2 : (Coef.mk false 1 []).poly = 1 := by simp [Coef.poly]
  have h3 : combine (Parts.plain (.mk false 1 []) n G.lists .nil).terms = sumLabels G.lists := by
    change combine [((Coef.mk false 1 []).poly, sumLabels G.lists)] = _
    rw [h2, combine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, scale_one]
  rw [h3, Nat.cast_one, map_one, scale_one] at h1
  exact h1

/-- The value of the target of a group. -/
theorem Piece.Ok.total {G : Piece} (h : G.Ok n) (V : ℕ → ℂ) (z : ℂ) :
    total V (z - 4) (labels G.goal) = total V z (sumLabels G.lists) := by
  rw [h.eq, back_eq, total_comp, map_sub, Polynomial.aeval_X, map_ofNat]

/-- The labels of a checked group have fourteen digits. -/
theorem Piece.Ok.lt {G : Piece} (h : G.Ok n) :
    ∀ κ ∈ (sumLabels G.lists).support, κ < 16 ^ 14 := by
  have h1 : partSize 56 1 (.mk false 1 []) G.lists + 0 < 2 ^ 58 := size_of_check h
  exact lt_of_partSize (k := 0) (by simpa using h1)

theorem listPoly_list_sum (d : ℝ) (T : Fin 14 → ℕ) (l : List (ℕ →₀ Polynomial ℤ)) :
    listPoly d T l.sum = (l.map (listPoly d T)).sum := by
  induction l with
  | nil => exact Finsupp.sum_zero_index
  | cons L l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by rw [map_add, C_add, add_mul]

/-- **The eighteen diagrams are the value of the packed target.** The hypotheses are: the check of
each group; the checks of each run, whose lists are `L F i`; the parts of the runs are the lists of
the groups; and the statement about the table of the open line. -/
theorem bareAt_re_pieces {G : List Piece} (hG : ∀ g ∈ G, g.Ok n) {L : Fin 3 → ℕ → Tabs}
    (hL : ∀ F, ∀ i < numD F, PartPass F (partWords F i) (tabs (L F i)))
    (hp : ∀ F : Fin 3, ((G.filter fun g => g.fam.val == F.val).flatMap fun g => tabs g.lists).Perm
      ((List.range (numD F)).flatMap fun i => tabs (L F i)))
    {d : ℝ} (hd : d ∈ Dims) (hs : ∀ F, LineSum d F) : (bareAt d).re = factorD d *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget (G.map Piece.pair))).re := by
  have h1 : d ≠ 1 := by have := hd.1; intro h; linarith
  have h2 : d ≠ 2 := by have := hd.1; intro h; linarith
  have key (F : Fin 3) : appK (famD F) d (fun h => (lineTop h : ℤ)) (totalD d F) =
      ((G.filter fun g => g.fam.val == F.val).map fun g =>
        total (labVal d g.fam.val) ((d : ℂ) - 4) (labels g.goal)).sum := by
    let l := (G.filter fun g => g.fam.val == F.val).map fun g => sumLabels g.lists
    have e1 : l.sum = ((List.range (numD F)).map fun i => sumLabels (L F i)).sum := by
      rw [← sum_flatMap, ← sum_flatMap]
      exact sum_perm (hp F)
    have e2 : totalD d F = listPoly d lineTop l.sum := by
      rw [← realHom_linePoly (hs F), linePoly_parts, map_sum, e1, listPoly_list_sum, List.map_map,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      exact sum_congr rfl fun i hi => (hL F i (mem_range.1 hi)).sum d
    have e3 : ∀ κ ∈ l.sum.support, κ < 16 ^ 14 ∧ Under lineTop κ := by
      intro κ hκ
      constructor
      · by_contra h3
        refine Finsupp.mem_support_iff.1 hκ ?_
        rw [← Finsupp.applyAddHom_apply, map_list_sum, List.map_map]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        by_contra h4
        exact h3 ((hG g (List.mem_of_mem_filter hg)).lt κ (Finsupp.mem_support_iff.2 h4))
      · have h3 : LabelsIn (Under lineTop)
            ((List.range (numD F)).flatMap fun i => tabs (L F i)) := by
          intro t ht
          obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
          exact (hL F i (List.mem_range.1 hi)).labels t ht
        rw [e1, ← sum_flatMap] at hκ
        exact h3.support κ hκ
    rw [e2, appK_listPoly _ _ e3, total_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun g hg => ?_)
    have h3 : g.fam.val = F.val := by simpa using (List.mem_filter.1 hg).2
    rw [Function.comp_apply, (hG g (List.mem_of_mem_filter hg)).total, h3]
    rfl
  have h5 (f : Piece → ℂ) : ∑ F : Fin 3, ((G.filter fun g => g.fam.val == F.val).map f).sum =
      (G.map f).sum :=
    (Fin.sum_univ_eq_sum_range (fun i => ((G.filter fun g => g.fam.val == i).map f).sum) 3).trans
      (sum_map_parts (fun g : Piece => g.fam.val) 3 f fun g _ => g.fam.is_lt).symm
  rw [bareAt_eq h1 h2, Complex.re_ofReal_mul]
  congr 2
  simp only [key]
  rw [h5, sideVal_packTarget]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem (G.map Piece.pair) fun a =>
    total (labVal d a.1) ((d : ℂ) - 4) (labels a.2)).symm
  rw [List.map_map]
  rfl

end QED.FourLoop.LoopD

end

end
