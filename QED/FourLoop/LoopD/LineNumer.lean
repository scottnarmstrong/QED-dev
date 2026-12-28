/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineMatrix
public import QED.FourLoop.LoopD.LineValues
public import QED.FourLoop.LoopD.Regulated

/-!
# Group IV(d): the products at complex momenta and the open line of the integrand

At complex momenta for which no line vanishes the sum of the products is the closed loop times the
open line of the integrand, contracted over the four indices of the photons.

* `valC`: the sum over a list of open lines with one closed loop, at complex momenta;
* `valC_split_one`, `valC_split_two`: the expansions of the open line at complex momenta;
* `valC_sum`: the contraction as a sum over the values of the indices;
* `sumR_line`: **the combination of the products with photon regulators** as the sum over the
  indices of the closed loop and of the open line, without its charge part and its odd part.
-/

public section

open Complex Matrix
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.LoopC (Mom Term ix sl el sqAt vecAt wordMat dotC dotOf gramC)
open QED.FourLoop.InnerLight

namespace QED.FourLoop.LoopD

variable {m : Fin 5 → Fin 4 → ℂ} {z : Fin 3 → Fin 4 → ℂ} {F : Fin 3} {a : Term}

/-! ### The products -/

/-- The product of two traces at complex momenta. -/
@[expose] noncomputable def twoC (m : Fin 5 → Fin 4 → ℂ) (l w : List (Factor Mom)) : ℂ :=
  twoWord 4 (fun v v' : Mom => dotC (vecAt m v) (vecAt m v')) 1 1 l w

/-- The lines of the union at complex momenta. -/
theorem lineAt_gramC (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (n : Fin 14) :
    (formU F).lineAt (gramC m) (linesU n) = lineD F m n := by
  rw [GaussForm.lineAt, form_line, mass_eq, lineD, sqAt,
    ← congrFun (congrFun (LoopC.dotOf_gram m) (rowU F n)) (rowU F n)]
  congr 1
  · simp only [dotOf, vecMulVec_apply, lineU]
    push_cast
    rfl
  · by_cases h : n < 4
    · have : n.val < 4 := h
      simp [massU, h, this]
    · have : ¬n.val < 4 := h
      simp [massU, h, this]

private theorem prod_lines (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) : ∀ l : List ℕ, (∀ i ∈ l, i < 14) →
    ∏ h : Fin 17, (formU F).lineAt (gramC m) h ^ l.count h.val = (l.map (lineD F m)).prod
  | [], _ => by simp
  | i :: l, h => by
    have hi : i < 14 := h i (by simp)
    have e (j : Fin 17) : (formU F).lineAt (gramC m) j ^ (i :: l).count j.val =
        (if j = linesU ⟨i, hi⟩ then lineD F m i else 1) *
          (formU F).lineAt (gramC m) j ^ l.count j.val := by
      by_cases hj : j = linesU ⟨i, hi⟩
      · subst hj
        rw [ite_eq_left rfl, lineAt_gramC, show (linesU ⟨i, hi⟩).val = i from rfl,
          List.count_cons_self, pow_succ, mul_comm]
      · rw [ite_eq_right hj, one_mul, List.count_cons_of_ne
        (show i ≠ j.val from fun e => hj (Fin.ext e.symm))]
    rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ _), prod_lines F m l fun b hb => h b (by simp [hb]),
      List.map_cons, List.prod_cons]

/-- **A product at complex momenta** is the product of two traces divided by its lines. -/
theorem fracV_two (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) {τ : List (Factor Mom) × Term}
    (h : ∀ i ∈ τ.2.den, i < 14) : fracV F 4 m τ =
      τ.2.coef * twoC m τ.1 τ.2.word * (τ.2.den.map fun n => (lineD F m n)⁻¹).prod := by
  have e : (τ.2.den.map fun n => (lineD F m n)⁻¹).prod = ((τ.2.den.map (lineD F m)).prod)⁻¹ := by
    induction τ.2.den with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons, ih, mul_inv]
  rw [fracV, e, ← prod_lines F m _ h, div_eq_mul_inv, LoopC.numer, LoopC.dotOf_gram, twoC]
  simp only [powersU, ofReal_ofNat]

/-- The sum over a list of open lines with the closed loop `a`, without the photons and without the
lines of the loop. -/
@[expose] noncomputable def valC (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (a : Term) (L : List Term) :
    ℂ := (L.map fun b => b.coef * twoC m a.word b.word *
      (b.den.map fun n => (lineD F m n)⁻¹).prod).sum

theorem valC_append (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (a : Term) (L L' : List Term) :
    valC F m a (L ++ L') = valC F m a L + valC F m a L' := by
  simp only [valC, List.map_append, List.sum_append]

/-! ### The expansion of the open line -/

/-- The lines have the form that the expansion needs, if none of them vanishes. -/
theorem isLines_lineD (hn : ∀ n, lineD F m n ≠ 0) :
    IsLines (fun v w : Mom => dotC (vecAt m v) (vecAt m w)) (lineD F m) where
  electron j := by
    have h : rowU F (4 + j.val) = LoopC.ext + k j := by fin_cases j <;> rfl
    rw [lineD, h, ite_eq_right (by omega)]
    rfl
  low j := by
    have h : rowU F (11 + j.val) = k j := by fin_cases j <;> rfl
    rw [lineD, h, ite_eq_right (by omega)]
    rfl
  ne := hn

/-- The closed loop is a sum over letters in the place of its indices. -/
private theorem valC_eq (m : Fin 5 → Fin 4 → ℂ) (ha : Loop a) :
    ∃ K : List (ℂ × (ℕ → Letter Mom)), (∀ t ∈ K, Outer t.2) ∧ ∀ (F : Fin 3) (L : List Term),
      valC F m a L = (K.map fun t => t.1 * (L.map (termVal 4
        (fun v w : Mom => dotC (vecAt m v) (vecAt m w)) (lineD F m) t.2)).sum).sum := by
  obtain ⟨K, hK, hs⟩ := twoWord_eq_sum (S := (⊤ : Subring ℂ)) (d := 4) (P := fun _ : Mom => True)
    (B := fun v w : Mom => dotC (vecAt m v) (vecAt m w)) ⟨trivial, fun _ _ _ _ => trivial⟩
    (M := 1) trivial 1 a.word ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    fun q => by rw [ha.four]; split_ifs <;> omega
  refine ⟨K, fun t ht => outer_of ha.four (hK t ht).2.1 (hK t ht).2.2.2, fun F L => ?_⟩
  induction L with
  | nil => simp [valC]
  | cons b L ih =>
    have e : valC F m a (b :: L) = b.coef * twoC m a.word b.word *
      (b.den.map fun n => (lineD F m n)⁻¹).prod + valC F m a L := by
      simp only [valC, List.map_cons, List.sum_cons]
    rw [e, ih, twoC, hs, ← List.sum_map_mul_left, ← List.sum_map_mul_right, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [List.map_cons, List.sum_cons, termVal]
    ring

/-- **One insertion**, at complex momenta. -/
theorem valC_split_one (hn : ∀ n, lineD F m n ≠ 0) (ha : Loop a) :
    valC F m a oneTerms = valC F m a lineP - valC F m a [lineS] - valC F m a oddTerms := by
  obtain ⟨K, hK, h⟩ := valC_eq m ha
  rw [h, h, h, h, ← sum_diff, ← sum_diff]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have := split_one (d := (4 : ℂ)) (LoopC.isForm_dotC m) (isLines_lineD hn) (hK t ht)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linear_combination -t.1 * this

/-- **Two insertions**, at complex momenta. -/
theorem valC_split_two (h4 : m 4 = restE 1) (ha : Loop a) :
    valC F m a twoTerms = valC F m a lineM := by
  obtain ⟨K, hK, h⟩ := valC_eq m ha
  rw [h, h]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [split_two (d := (4 : ℂ)) (LoopC.isForm_dotC m) ?_ (hK t ht)]
  rw [LoopC.vecAt_ext, h4]
  simp [dotC, restE, Fin.sum_univ_four]

/-! ### Sums over the values of the indices -/

/-- The values `ν` of the indices of the photons and `u`, `w` of the inner indices. -/
@[expose] def six (ν : Fin 4 → Fin 4) (u w : Fin 4) (q : ℕ) : Fin 4 :=
  [ν 0, ν 1, ν 2, ν 3, u, w].getD q 0

theorem six_outer (ν : Fin 4 → Fin 4) (u w : Fin 4) : (fun j : Fin 4 => six ν u w j) = ν := by
  funext j
  fin_cases j <;> rfl

/-- The values as a function of the indices in `Q`. -/
private abbrev ext0 (Q : Finset ℕ) (i : Q → Fin 4) (q : ℕ) : Fin 4 :=
  if h : q ∈ Q then i ⟨q, h⟩ else 0

private theorem six_large (ν : Fin 4 → Fin 4) (u w : Fin 4) {q : ℕ} (h : 6 ≤ q) :
    six ν u w q = 0 := by
  rw [six, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
  rfl

private theorem sum_none (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 4 ∪ ∅ : Finset ℕ) → Fin 4, g (ext0 _ i) = ∑ ν, g (six ν 0 0) := by
  refine Finset.sum_bij' (fun i _ (j : Fin 4) => i ⟨j, by simp⟩)
    (fun ν _ q => six ν 0 0 q) (by simp) (by simp) ?_ (fun ν _ => six_outer ν 0 0) ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 4 := by simpa using hq
    interval_cases q <;> rfl
  · intro i _
    refine congrArg g (funext fun q => ?_)
    by_cases hq : q < 6
    · interval_cases q <;> rfl
    · rw [six_large _ _ _ (by omega)]
      exact dite_eq_right (by simp; omega)

private theorem sum_four (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 4 ∪ {4} : Finset ℕ) → Fin 4, g (ext0 _ i) =
      ∑ ν, ∑ u, g (six ν u 0) := by
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun j : Fin 4 => i ⟨j, by
      have := j.2; simp only [Finset.mem_union, Finset.mem_range]; omega⟩, i ⟨4, by decide⟩))
    (fun p _ q => six p.1 p.2 0 q) (by simp) (by simp) ?_
    (fun p _ => Prod.ext (six_outer p.1 p.2 0) rfl) ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 5 := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hq; omega
    interval_cases q <;> rfl
  · intro i _
    refine congrArg g (funext fun q => ?_)
    by_cases hq : q < 6
    · interval_cases q <;> rfl
    · rw [six_large _ _ _ (by omega)]
      exact dite_eq_right (by simp; omega)

private theorem sum_five (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 4 ∪ {5} : Finset ℕ) → Fin 4, g (ext0 _ i) =
      ∑ ν, ∑ w, g (six ν 0 w) := by
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun j : Fin 4 => i ⟨j, by
      have := j.2; simp only [Finset.mem_union, Finset.mem_range]; omega⟩, i ⟨5, by decide⟩))
    (fun p _ q => six p.1 0 p.2 q) (by simp) (by simp) ?_
    (fun p _ => Prod.ext (six_outer p.1 0 p.2) rfl) ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 4 ∨ q = 5 := by
      simpa only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] using hq
    have h6 : q < 6 := by omega
    interval_cases q <;> first | rfl | omega
  · intro i _
    refine congrArg g (funext fun q => ?_)
    by_cases hq : q < 6
    · interval_cases q <;> rfl
    · rw [six_large _ _ _ (by omega)]
      exact dite_eq_right (by simp; omega)

private theorem sum_both (g : (ℕ → Fin 4) → ℂ) :
    ∑ i : (Finset.range 4 ∪ {4, 5} : Finset ℕ) → Fin 4, g (ext0 _ i) =
      ∑ ν, ∑ u, ∑ w, g (six ν u w) := by
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun j : Fin 4 => i ⟨j, by
      have := j.2; simp only [Finset.mem_union, Finset.mem_range]; omega⟩, i ⟨4, by decide⟩,
        i ⟨5, by decide⟩))
    (fun p _ q => six p.1 p.2.1 p.2.2 q) (by simp) (by simp) ?_
    (fun p _ => Prod.ext (six_outer p.1 p.2.1 p.2.2) rfl) ?_
  · intro i _
    funext ⟨q, hq⟩
    have : q < 6 := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hq
      omega
    interval_cases q <;> rfl
  · intro i _
    refine congrArg g (funext fun q => ?_)
    by_cases hq : q < 6
    · interval_cases q <;> rfl
    · rw [six_large _ _ _ (by omega)]
      exact dite_eq_right (by simp; omega)

/-- A word depends only on the values of its indices. -/
theorem wordMat_congr {i i' : ℕ → Fin 4} : ∀ {w : List (Factor Mom)},
    (∀ q, countF q w ≠ 0 → i q = i' q) → wordMat 1 m i w = wordMat 1 m i' w
  | [], _ => rfl
  | y :: w, h => by
    have h1 : wordMat 1 m i w = wordMat 1 m i' w := wordMat_congr fun q hq => h q (by
      rcases y with y | y
      · rw [LoopC.countF_site]; omega
      · rwa [countF_prop])
    have h2 : factorMat gammaE 1 (vecAt m) i y = factorMat gammaE 1 (vecAt m) i' y := by
      rcases y with (y | n) | y
      · rfl
      · exact congrArg gammaE (h n (by rw [LoopC.countF_site, LoopC.one_idx]; simp))
      · rfl
    change _ * wordMat 1 m i w = _ * wordMat 1 m i' w
    rw [h1, h2]

/-- The trace of the closed loop for the values `ν` of its indices. -/
@[expose] noncomputable def loopT (m : Fin 5 → Fin 4 → ℂ) (a : Term) (ν : Fin 4 → Fin 4) : ℂ :=
  (wordMat 1 m (six ν 0 0) a.word).trace

private theorem loopT_eq (ha : Loop a) (ν : Fin 4 → Fin 4) (u w : Fin 4) :
    (wordMat 1 m (six ν u w) a.word).trace = loopT m a ν := by
  rw [loopT, wordMat_congr fun q hq => ?_]
  have h : q < 4 := by
    by_contra h
    exact hq (by rw [ha.four, ite_eq_right h])
  interval_cases q <;> rfl

theorem countF_perm {w : List (Factor Mom)} {l : List ℕ} (h : (indices w).Perm l) (q : ℕ) :
    countF q w = l.count q := by
  rw [← count_indices, h.count_eq]

/-- The closed loop and the open lines for the values `i` of the indices. -/
private noncomputable def contr (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (a : Term) (L : List Term)
    (i : ℕ → Fin 4) : ℂ := (wordMat 1 m i a.word).trace * (L.map (termV F m i)).sum

/-- The contraction as a sum over the values of all indices. -/
private theorem valC_all (ha : Loop a) {P : Finset ℕ} {L : List Term}
    (hL : ∀ b ∈ L, ∀ q, countF q b.word = if q ∈ Finset.range 4 then 1 else if q ∈ P then 2 else 0)
    (F : Fin 3) : valC F m a L = ∑ i : (Finset.range 4 ∪ P : Finset ℕ) → Fin 4,
      contr F m a L (ext0 _ i) := by
  unfold contr
  induction L with
  | nil => simp [valC]
  | cons b L ih =>
    have h : ∑ i : (Finset.range 4 ∪ P : Finset ℕ) → Fin 4, (wordMat 1 m (ext0 _ i) a.word).trace *
        (wordMat 1 m (ext0 _ i) b.word).trace = twoC m a.word b.word :=
      LoopC.sum_trace_mul_trace (vecAt m) 1 1 (l := a.word) (w := b.word)
      (Q := Finset.range 4) (P := P) (fun q => by rw [ha.four]; simp only [Finset.mem_range])
      (hL b List.mem_cons_self)
    have e : valC F m a (b :: L) = b.coef * twoC m a.word b.word *
      (b.den.map fun n => (lineD F m n)⁻¹).prod + valC F m a L := by
      simp only [valC, List.map_cons, List.sum_cons]
    rw [e, ih fun b hb => hL b (List.mem_cons_of_mem _ hb),
      ← h, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.map_cons, List.sum_cons, termV]
    ring

/-- **The contraction over the indices of the photons.** -/
theorem valC_sum (ha : Loop a) {L : List Term} (hL : ∀ b ∈ L, (indices b.word).Perm [0, 1, 2, 3])
    (F : Fin 3) : valC F m a L =
      ∑ ν, loopT m a ν * (L.map (termV F m (six ν 0 0))).sum := by
  refine (valC_all (P := ∅) ha (fun b hb q => ?_) F).trans ?_
  rotate_left
  · exact sum_none (contr F m a L)
  · rw [countF_perm (hL b hb)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Finset.mem_range, Finset.notMem_empty,
      ite_false]
    split_ifs <;> omega

/-- The contraction with the inner index `4`. -/
theorem valC_sum_four (ha : Loop a) {L : List Term}
    (hL : ∀ b ∈ L, (indices b.word).Perm [0, 1, 2, 3, 4, 4]) (F : Fin 3) : valC F m a L =
      ∑ ν, loopT m a ν * ∑ u, (L.map (termV F m (six ν u 0))).sum := by
  refine (valC_all (P := {4}) ha (fun b hb q => ?_) F).trans ?_
  rotate_left
  · refine (sum_four (contr F m a L)).trans ?_
    simp only [contr, loopT_eq ha, Finset.mul_sum]
  · rw [countF_perm (hL b hb)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Finset.mem_range,
      Finset.mem_singleton]
    split_ifs <;> omega

/-- The contraction with the inner index `5`. -/
theorem valC_sum_five (ha : Loop a) {L : List Term}
    (hL : ∀ b ∈ L, (indices b.word).Perm [0, 1, 2, 3, 5, 5]) (F : Fin 3) : valC F m a L =
      ∑ ν, loopT m a ν * ∑ w, (L.map (termV F m (six ν 0 w))).sum := by
  refine (valC_all (P := {5}) ha (fun b hb q => ?_) F).trans ?_
  rotate_left
  · refine (sum_five (contr F m a L)).trans ?_
    simp only [contr, loopT_eq ha, Finset.mul_sum]
  · rw [countF_perm (hL b hb)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Finset.mem_range,
      Finset.mem_singleton]
    split_ifs <;> omega

/-- The contraction with both inner indices. -/
theorem valC_sum_both (ha : Loop a) {L : List Term}
    (hL : ∀ b ∈ L, (indices b.word).Perm [0, 1, 2, 3, 4, 4, 5, 5]) (F : Fin 3) : valC F m a L =
      ∑ ν, loopT m a ν * ∑ u, ∑ w, (L.map (termV F m (six ν u w))).sum := by
  refine (valC_all (P := {4, 5}) ha (fun b hb q => ?_) F).trans ?_
  rotate_left
  · refine (sum_both (contr F m a L)).trans ?_
    simp only [contr, loopT_eq ha, Finset.mul_sum]
  · rw [countF_perm (hL b hb)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> omega

/-! ### The open line of the integrand -/

/-- The open line of the integrand without its charge part. -/
@[expose] noncomputable def lineRem (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : ℂ :=
  let S := fun j => electron (z j)
  lineProj z ν + 1 / 12 * ∑ j : Fin 3, trace (gammaE j.succ * lineOne S ν j.succ) -
    1 / 4 * trace (slashE (restE 1) * lineWord ν S)

/-- The odd part. -/
@[expose] noncomputable def lineOdd (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : ℂ :=
  -trace (slashE (restE 1) * lineWord ν fun j => rest (z j)) +
    trace (insOne (fun j => rest (z j)) ν (slashE (restE 1)))

section Momenta

variable (h4 : m 4 = restE 1) (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j)
include h4 hz

theorem valC_odd (ha : Loop a) (F : Fin 3) :
    valC F m a oddTerms = ∑ ν, loopT m a ν * lineOdd z ν := by
  rw [valC_sum ha (by decide +kernel)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [odd_eq h4 hz, six_outer, lineOdd]

private theorem valC_pair (ha : Loop a) (F : Fin 3) : valC F m a lineM = ∑ ν, loopT m a ν *
    (let S := fun j => electron (z j)
     let p : Spin := slashE (restE 1)
     let f (A B : Spin) : ℂ := trace (numE 1 (restE 1) * A * B * insTwo S ν A B)
     let g (A B : Spin) : ℂ := trace (numE 1 (restE 1) * insTwo S ν A B)
     (∑ u, ∑ w, f (gammaE u) (gammaE w)) + ∑ u, f (gammaE u) p + (∑ w, f p (gammaE w)) +
      f p p + (∑ u, g (gammaE u) (gammaE u) + g p p)) := by
  have e (q : ℕ) : spatial q = [ix q, pp] := rfl
  have w1 (i : ℕ → Fin 4) : wordMat 1 m i [.prop LoopC.ext] = numE 1 (restE 1) := by
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      factorMat, LoopC.vecAt_ext, h4, numE, slashE, ofReal_one]
  have w3 (i : ℕ → Fin 4) (y y' : Factor Mom) : wordMat 1 m i [.prop LoopC.ext, y, y'] =
      numE 1 (restE 1) * factorMat gammaE 1 (vecAt m) i y * factorMat gammaE 1 (vecAt m) i y' := by
    rw [← w1 i]
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc]
  have g4 (ν : Fin 4 → Fin 4) (u w : Fin 4) :
      factorMat gammaE 1 (vecAt m) (six ν u w) (ix 4) = gammaE u := rfl
  have g5 (ν : Fin 4 → Fin 4) (u w : Fin 4) :
      factorMat gammaE 1 (vecAt m) (six ν u w) (ix 5) = gammaE w := rfl
  simp only [lineM, e, List.flatMap_cons, List.flatMap_nil, List.append_nil, valC_append]
  rw [valC_sum_both ha (L := pairPlain _ (ix 4) (ix 5)) (by decide +kernel),
    valC_sum_four ha (L := pairPlain _ (ix 4) pp) (by decide +kernel),
    valC_sum_five ha (L := pairPlain _ pp (ix 5)) (by decide +kernel),
    valC_sum ha (L := pairPlain [.prop LoopC.ext, pp, pp] pp pp) (by decide +kernel),
    valC_sum_four ha (L := pairPlain _ (ix 4) (ix 4)) (by decide +kernel),
    valC_sum ha (L := pairPlain [.prop LoopC.ext] pp pp) (by decide +kernel)]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun ν _ => congrArg _ ?_
  simp only [pairPlain_sum h4 hz, w1, w3, g4, g5, mat_pp h4, six_outer,
    Finset.sum_add_distrib, add_assoc]

/-- **The products for one closed loop.** -/
theorem valC_line (hn : ∀ n, lineD F m n ≠ 0) (ha : Loop a) :
    1 / 4 * valC F m a oneTerms - 1 / 12 * valC F m a twoTerms =
      ∑ ν, loopT m a ν * (lineRem z ν - 1 / 4 * lineOdd z ν) := by
  rw [valC_split_one hn ha, valC_split_two h4 ha, valC_odd h4 hz ha, valC_pair h4 hz ha,
    valC_sum ha (L := lineP) (by decide +kernel), valC_sum ha (L := [lineS]) (by decide +kernel)]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    lineP_eq h4 hz, lineS_eq h4 hz, six_outer, lineRem, lineProj_eq]
  ring

omit h4 hz in
/-- The products of one order, with the photons taken out. -/
private theorem full_sum (hn : ∀ n, lineD F m n ≠ 0) (μ Λ : ℝ) {L : List Term} (hL : Low L) :
    ((full F L).map (fracR μ Λ F m)).sum = (∏ n : Fin 4, photonReg μ Λ (lineD F m n)) *
      ((boxes F).map fun a => a.coef * (a.den.map fun n => (lineD F m n)⁻¹).prod *
        valC F m a L).sum := by
  rw [full, LoopC.sum_flatMap, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  rw [List.map_map, valC, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  rw [Function.comp_apply, fracR, fracV_two F m fun i hi => ?_]
  · have c0 := hn 0
    have c1 := hn 1
    have c2 := hn 2
    have c3 := hn 3
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    push_cast
    field_simp
  · rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
      · exact (loop_boxes F a ha).den i hi
    · exact hL b hb i hi

/-- **The products with photon regulators** at complex momenta for which no line vanishes. -/
theorem sumR_line (hn : ∀ F n, lineD F m n ≠ 0) (μ Λ : ℝ) : sumR μ Λ m =
    -(1 / 256) * ((∏ n : Fin 4, photonReg μ Λ (lineD 0 m n)) * ∑ ν,
      (lineRem z ν - 1 / 4 * lineOdd z ν) * ∑ F : Fin 3, 2 * boxV F m (six ν 0 0)) := by
  have hp (F : Fin 3) (n : Fin 4) : lineD F m n = lineD 0 m n := by
    have : rowU F n = rowU 0 n := by fin_cases n <;> rfl
    rw [lineD, this, lineD]
  have hw : (pairWeight 4 : ℂ) = -(1 / 12) := by
    rw [pairWeight]
    norm_num
  have one (F : Fin 3) : (1 / 4 : ℂ) * ((full F oneTerms).map (fracR μ Λ F m)).sum +
      pairWeight 4 * ((full F twoTerms).map (fracR μ Λ F m)).sum =
      (∏ n : Fin 4, photonReg μ Λ (lineD 0 m n)) * ∑ ν,
        (lineRem z ν - 1 / 4 * lineOdd z ν) * boxV F m (six ν 0 0) := by
    rw [full_sum (hn F) μ Λ (by decide +kernel), full_sum (hn F) μ Λ (by decide +kernel), hw]
    simp only [hp F]
    have e : ∑ ν, (lineRem z ν - 1 / 4 * lineOdd z ν) * boxV F m (six ν 0 0) =
        ((boxes F).map fun a => a.coef * (a.den.map fun n => (lineD F m n)⁻¹).prod *
          (1 / 4 * valC F m a oneTerms - 1 / 12 * valC F m a twoTerms)).sum := by
      simp only [boxV, ← List.sum_map_mul_left]
      rw [← LoopC.sum_list_comm]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [valC_line h4 hz (hn F) (loop_boxes F a ha), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [termV, loopT]
      ring
    rw [e]
    simp only [← List.sum_map_mul_left]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    ring
  rw [sumR, combine]
  simp only [one, ← Finset.mul_sum]
  refine congrArg _ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun F _ => ?_
  ring

end Momenta

end QED.FourLoop.LoopD

end
