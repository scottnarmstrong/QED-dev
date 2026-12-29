/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceReverse
public import QED.FourLoop.GroupV.LoopTrace
public import QED.DimReg.FormalTraceInner
public import QED.DimReg.FormalTraceList

/-!
# The integral of a word read backwards

The quadratic form of a word and its trace do not change when the word is read backwards; the names
of the pairs of lines change. Hence the integral of the word is the same (`wordIntegral_reverse`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

section Amplitude

variable {n : ℕ}

/-- Reversing the word preserves its number of gaps. -/
theorem lineCount_reverse (v : List (Point n)) : lineCount v = lineCount v.reverse := by
  simp [lineCount]

/-- The gap at the reflected position in the reversed word. -/
def lineReverse (v : List (Point n)) : Fin (lineCount v) ≃ Fin (lineCount v.reverse) :=
  Fin.revPerm.trans (finCongr (lineCount_reverse v))

private theorem lineReverse_val (v : List (Point n)) (e : Fin (lineCount v)) :
    (lineReverse v e).val = lineCount v - (e.val + 1) := rfl

/-- The order of the gaps is reversed. -/
private theorem lineReverse_lt (v : List (Point n)) (i j : Fin (lineCount v)) :
    lineReverse v i < lineReverse v j ↔ j < i := by
  exact Fin.rev_lt_rev

/-- With zero or two ends, a photon crosses the cut from either side exactly when it crosses from
the other. -/
private theorem photonsOver_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (e : Fin (lineCount v)) :
    photonsOver v.reverse (lineReverse v e) = photonsOver v e := by
  have he := e.isLt
  have hpos : v.length - ((lineReverse v e).val + 1) = e.val + 1 := by
    rw [lineReverse_val]
    simp only [lineCount] at he ⊢
    omega
  ext i
  simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, List.take_reverse,
    hpos, List.count_reverse]
  have hsum := congrArg (List.count (Point.photon i)) (List.take_append_drop (e.val + 1) v)
  rw [List.count_append] at hsum
  rcases hv i with h | h <;> omega

/-- The line vectors are preserved at reflected gaps. -/
private theorem lineVector_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (e : Fin (lineCount v)) :
    lineVector v.reverse (lineReverse v e) = lineVector v e := by
  funext i
  unfold lineVector
  rw [photonsOver_reverse v hv e]

/-- Reindexing the lengths by reflection leaves the quadratic form unchanged. -/
private theorem gram_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (t : Fin n → ℝ)
    (s : Fin (lineCount v) → ℝ) :
    gram v.reverse t (s ∘ (lineReverse v).symm) = gram v t s := by
  have ht : photonTime v.reverse t = photonTime v t := by ext i; simp [photonTime]
  simp only [gram, ht]
  congr 1
  symm
  exact Fintype.sum_equiv (lineReverse v) _ _ (fun e => by simp [lineVector_reverse v hv])

/-- The source is preserved by the same reindexing. -/
private theorem source_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (s : Fin (lineCount v) → ℝ) :
    source v.reverse (s ∘ (lineReverse v).symm) = source v s := by
  symm
  exact Fintype.sum_equiv (lineReverse v) _ _ (fun e => by simp [lineVector_reverse v hv])

/-- The covariance pairing is symmetric, including when the quadratic form is singular. -/
theorem gramInv_comm (v : List (Point n)) (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ)
    (a b : Fin n → ℝ) : gramInv v t s a b = gramInv v t s b a := by
  have hA : (gram v t s).IsSymm := by
    unfold gram
    refine (Matrix.isSymm_diagonal _).add ?_
    unfold Matrix.IsSymm
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  exact hA.inv.dotProduct_mulVec_comm

/-- All factors of the Gaussian weight survive the reflection unchanged. -/
private theorem gaussianWeight_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (d : ℝ) (t : Fin n → ℝ)
    (z : ℝ) (s : Fin (lineCount v) → ℝ) :
    gaussianWeight v.reverse d t z (s ∘ (lineReverse v).symm) = gaussianWeight v d t z s := by
  have hs : (∑ e, (s ∘ (lineReverse v).symm) e) = ∑ e, s e := (lineReverse v).symm.sum_comp s
  simp only [gaussianWeight, exponent, gramInv, gram_reverse v hv, source_reverse v hv, hs]

/-- The mean at a reflected gap is the original mean. -/
private theorem lineMean_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (t : Fin n → ℝ)
    (s : Fin (lineCount v) → ℝ) (e : Fin (lineCount v)) :
    lineMean v.reverse t (s ∘ (lineReverse v).symm) (lineReverse v e) = lineMean v t s e := by
  simp only [lineMean, gramInv, lineVector_reverse v hv, gram_reverse v hv, source_reverse v hv]

/-- Conjugation by any gap equivalence transports the partners of a pairing. -/
@[simp] private theorem permCongr_at {N M : ℕ} (r : Fin N ≃ Fin M)
    (σ : Equiv.Perm (Fin N)) (e : Fin N) : r.permCongr σ (r e) = r (σ e) := by
  simp [Equiv.permCongr_apply]

/-- Conjugation transports involutions in both directions. -/
private theorem pairings_congr {N M : ℕ} (r : Fin N ≃ Fin M) (σ : Equiv.Perm (Fin N)) :
    σ ∈ pairings N ↔ r.permCongr σ ∈ pairings M := by
  simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h e
    obtain ⟨e, rfl⟩ := r.surjective e
    simpa only [permCongr_at] using congrArg r (h e)
  · intro h e
    apply r.injective
    simpa only [permCongr_at] using h (r e)

/-- The product can use the reflected end of each paired gap because the covariance is symmetric. -/
private theorem prod_covariance_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (t : Fin n → ℝ)
    (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    let r := lineReverse v
    let s' := s ∘ r.symm
    let σ' := r.permCongr σ
    (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) =
      ∏ e, if e < σ' e then gramInv v.reverse t s' (lineVector v.reverse e) (lineVector v.reverse
          (σ' e)) / 2 else 1 := by
  dsimp only
  refine Fintype.prod_equiv (σ.trans (lineReverse v)) _ _ (fun e => ?_)
  simp only [Equiv.trans_apply, permCongr_at, hσ e, lineReverse_lt, lineVector_reverse v hv]
  have hc (a b : Fin n → ℝ) : gramInv v.reverse t (s ∘ (lineReverse v).symm) a b =
      gramInv v t s a b := by
    unfold gramInv
    rw [gram_reverse v hv]
  rw [hc, gramInv_comm v t s (lineVector v e) (lineVector v (σ e))]

/-- Interleave point blocks with the single factor from each gap in incoming order. -/
private def weave {α β : Type*} (P : α → List β) : (ℕ → β) → List α → List β
  | _, [] => []
  | _, [a] => P a
  | G, a :: b :: l => P a ++ G 0 :: weave P (fun e => G (e + 1)) (b :: l)

/-- Interleaving uses only the existing gaps. -/
private theorem weave_congr {α β : Type*} (P : α → List β) {G H : ℕ → β} (l : List α)
    (h : ∀ e < l.length - 1, G e = H e) : weave P G l = weave P H l := by
  induction l generalizing G H with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [weave, weave, h 0 (by simp), ih (fun e he => h (e + 1) (by simp at he ⊢; omega))]

/-- Adding a point at the end adds the final gap followed by that point. -/
private theorem weave_snoc {α β : Type*} (P : α → List β) (G : ℕ → β) (l : List α)
    (a : α) (hl : l ≠ []) :
    weave P G (l ++ [a]) = weave P G l ++ G (l.length - 1) :: P a := by
  induction l generalizing G with
  | nil => contradiction
  | cons b l ih =>
    cases l with
    | nil => simp [weave]
    | cons c l =>
      change P b ++ G 0 :: weave P (fun e => G (e + 1)) ((c :: l) ++ [a]) = _
      rw [weave, ih _ (List.cons_ne_nil _ _)]
      simp [List.append_assoc]

/-- Interleaving commutes with a map of its factors. -/
private theorem weave_map {α β γ : Type*} (f : β → γ) (P : α → List β) (G : ℕ → β) (l : List α) :
    (weave P G l).map f = weave (fun a => (P a).map f) (fun e => f (G e)) l := by
  induction l generalizing G with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [weave, List.map_append, List.map_cons, ih]

/-- Reversing the interleaving reflects the gaps and reverses the point list. -/
private theorem weave_reverse {α β : Type*} (P : α → List β) (hP : ∀ a, (P a).reverse = P a)
    (G : ℕ → β) (l : List α) :
    (weave P G l).reverse = weave P (fun e => G (l.length - 2 - e)) l.reverse := by
  induction l generalizing G with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simpa only [weave, List.reverse_singleton] using hP a
    | cons b l =>
      rw [weave, List.reverse_append, List.reverse_cons, hP, ih, List.reverse_cons (a := a),
        weave_snoc _ _ _ _ (by simp)]
      simp only [List.length_reverse, List.length_cons]
      rw [show l.length + 1 + 1 - 2 - (l.length + 1 - 1) = 0 by omega, List.append_assoc,
        List.singleton_append]
      congr 1
      apply weave_congr
      intro e he
      simp only [List.length_reverse, List.length_cons] at he
      congr 1
      omega

/-- The incoming interleaving is the flattening of each point and its outgoing gap. -/
private theorem weave_ofFn {α β : Type*} (P : α → List β) (G : ℕ → β) (l : List α) :
    weave P G l = (List.ofFn fun k : Fin l.length =>
      P l[k] ++ if k.val < l.length - 1 then [G k] else []).flatten := by
  induction l generalizing G with
  | nil => simp [weave]
  | cons a l ih =>
    cases l with
    | nil => simp [weave, List.ofFn_succ]
    | cons b l =>
      rw [weave, List.ofFn_succ, List.flatten_cons, ih]
      simp only [Fin.val_zero, List.length_cons, Nat.add_sub_cancel,
        Nat.zero_lt_succ, ite_true, List.append_assoc, List.singleton_append]
      congr 2
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext k
      change P ((b :: l).get k) ++ (if k.val < l.length then [G (k.val + 1)] else []) =
        P ((b :: l).get k) ++ (if k.val + 1 < l.length + 1 then [G (k.val + 1)] else [])
      simp

/-- The list `wordFactors` is the reversal of the incoming interleaving. -/
private theorem wordFactors_eq_weave (v : List (Point n)) (pr ki : Letter ℝ) (t : Fin n → ℝ) (z : ℝ)
    (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (G : ℕ → Factor ℝ)
    (hG : ∀ e : Fin (lineCount v), G e = lineNumerator v t z s σ e) :
    (wordFactors v pr ki t z s σ).reverse = weave (pointFactors pr ki) G v := by
  rw [wordFactors, List.reverse_flatten, List.map_reverse, List.reverse_reverse, weave_ofFn,
      List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  simp only [Function.comp_apply, List.reverse_append, List.get_eq_getElem]
  have hP (a : Point n) : (pointFactors pr ki a).reverse = pointFactors pr ki a :=
      by cases a <;> rfl
  change (pointFactors pr ki v[k.val]).reverse ++ _ = pointFactors pr ki v[k.val] ++
      if k.val < lineCount v then [G k] else []
  rw [hP]
  by_cases hk : k.val < lineCount v
  · simp only [dite_eq_left hk, ite_eq_left hk, List.reverse_singleton, hG ⟨k.val, hk⟩]
  · simp only [dite_eq_right hk, ite_eq_right hk, List.reverse_nil]

/-- Extend a permutation of the gap names by the identity on other indices. -/
private def lineRename {N : ℕ} (n : ℕ) (p : Equiv.Perm (Fin N)) (q : ℕ) : ℕ :=
  if h : 2 + n ≤ q ∧ q < 2 + n + N then 2 + n + (p ⟨q - (2 + n), by omega⟩).val else q

/-- Gap names stay in their own range, and their renaming is injective. -/
private theorem lineRename_injective {N : ℕ} (n : ℕ) (p : Equiv.Perm (Fin N)) :
    Function.Injective (lineRename n p) := by
  intro a b h
  unfold lineRename at h
  split_ifs at h with ha hb hb
  · have he : p ⟨a - (2 + n), by omega⟩ = p ⟨b - (2 + n), by omega⟩ := Fin.ext (by omega)
    have hv := congrArg Fin.val (p.injective he)
    change a - (2 + n) = b - (2 + n) at hv
    omega
  · have := (p ⟨a - (2 + n), by omega⟩).isLt
    omega
  · have := (p ⟨b - (2 + n), by omega⟩).isLt
    omega
  · exact h

/-- A gap name moves with its gap permutation. -/
private theorem lineRename_apply {N : ℕ} (n : ℕ) (p : Equiv.Perm (Fin N)) (e : Fin N) :
    lineRename n p (2 + n + e.val) = 2 + n + (p e).val := by
  rw [lineRename, dite_eq_left ⟨by omega, by have := e.isLt; omega⟩]
  congr 2
  exact Fin.ext (by simp)

/-- The minimum of the two reflected names is the reflection of the original maximum. -/
private theorem pairName_reverse (v : List (Point n)) (σ : Equiv.Perm (Fin (lineCount v)))
    (hσ : Function.Involutive σ) (e : Fin (lineCount v)) :
    lineReverse v (σ (min e (σ e))) = min (lineReverse v e) (lineReverse v (σ e)) := by
  by_cases h : e ≤ σ e
  · rw [min_eq_left h, min_eq_right]
    exact le_of_not_gt (fun hc => (not_lt_of_ge h) ((lineReverse_lt v _ _).mp hc))
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h', hσ e, min_eq_left]
    exact le_of_not_gt (fun hc => (not_lt_of_ge h') ((lineReverse_lt v _ _).mp hc))

/-- The reflected numerators carry the original means and the reflected pair names. -/
private theorem lineNumerator_reverse (v : List (Point n))
    (hv : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (t : Fin n → ℝ) (z : ℝ)
    (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ)
    (e : Fin (lineCount v)) :
    lineNumerator v.reverse t z (s ∘ (lineReverse v).symm) ((lineReverse v).permCongr σ)
        (lineReverse v e) =
      (lineNumerator v t z s σ e).sub (rename (lineRename n (σ.trans Fin.revPerm))) := by
  simp only [lineNumerator, permCongr_at, (lineReverse v).injective.eq_iff]
  split
  · simp [lineMean_reverse v hv, Factor.sub]
  · simp only [Factor.sub, Letter.sub, rename, lineRename_apply, Equiv.trans_apply]
    rw [← pairName_reverse v σ hσ e]
    rfl

/-- Every index occurring in the frame or point sites is below the gap range. -/
private theorem closed_index_lt {v : List (Point n)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (h : HasPairedIndices v F pr ki) {q : ℕ} (hq : Factor.site (.idx q) ∈ F ++
        v.flatMap (pointFactors pr ki)) :
    q < 2 + n := by
  rcases h.2 q with he | he
  · have hpt : 0 < countF q (F ++ v.flatMap (pointFactors pr ki)) :=
      List.countP_pos_iff.mpr ⟨.site (.idx q), hq, by simp⟩
    omega
  · exact he.2

/-- Every frame factor and point-site factor is fixed by the gap renaming. -/
private theorem closed_factor_fixed {v : List (Point n)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (h : HasPairedIndices v F pr ki) (p : Equiv.Perm (Fin (lineCount v))) {a : Factor ℝ}
    (ha : a ∈ F ++ v.flatMap (pointFactors pr ki)) : a.sub (rename (lineRename n p)) = a := by
  rcases a with (x | q) | x
  · rfl
  · have hq := closed_index_lt h ha
    simp [Factor.sub, Letter.sub, rename, lineRename, Nat.not_le.mpr hq]
  · rfl

/-- Two interleavings agree if their blocks agree at every point in the list. -/
private theorem weave_points_congr {α β : Type*} {P P' : α → List β} (G : ℕ → β) (v : List α)
    (h : ∀ a ∈ v, P a = P' a) : weave P G v = weave P' G v := by
  induction v generalizing G with
  | nil => rfl
  | cons a v ih =>
    have ha := h a (by simp)
    cases v with
    | nil => exact ha
    | cons b v => simp only [weave, ha, ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- After reflection, the full matrix word is read in reverse and its gap labels are permuted. -/
private theorem wordFactors_reverse {v : List (Point n)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (h : HasPairedIndices v F pr ki) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    wordFactors v.reverse pr ki t z (s ∘ (lineReverse v).symm) ((lineReverse v).permCongr σ) =
      (wordFactors v pr ki t z s σ).reverse.map (Factor.sub (rename (lineRename n (σ.trans
          Fin.revPerm)))) := by
  let f := Factor.sub (V := ℝ) (rename (lineRename n (σ.trans Fin.revPerm)))
  let G (e : ℕ) := if he : e < lineCount v then lineNumerator v t z s σ ⟨e, he⟩ else .prop 0
  let H (e : ℕ) := if he : e < lineCount v.reverse then
    lineNumerator v.reverse t z (s ∘ (lineReverse v).symm) ((lineReverse v).permCongr σ) ⟨e,
        he⟩ else .prop 0
  have hG (e : Fin (lineCount v)) : G e = lineNumerator v t z s σ e := by simp [G, e.isLt]
  have hH (e : Fin (lineCount v.reverse)) : H e =
    lineNumerator v.reverse t z (s ∘ (lineReverse v).symm) ((lineReverse v).permCongr σ) e :=
        by simp [H, e.isLt]
  have hP (a : Point n) : (pointFactors pr ki a).reverse = pointFactors pr ki a :=
      by cases a <;> rfl
  have hfix : ∀ a ∈ v, (pointFactors pr ki a).map f = pointFactors pr ki a := by
    intro a ha
    calc
      _ = (pointFactors pr ki a).map id := List.map_congr_left fun b hb => closed_factor_fixed h _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hb⟩))
      _ = _ := List.map_id _
  apply List.reverse_injective
  rw [wordFactors_eq_weave _ _ _ _ _ _ _ H hH, wordFactors_eq_weave _ _ _ _ _ _ _ G hG,
      ← List.map_reverse,
    weave_reverse _ hP, weave_map]
  have heq : ∀ e < v.reverse.length - 1, H e = f (G (v.length - 2 - e)) := by
    intro e he
    let i : Fin (lineCount v) := (lineReverse v).symm ⟨e, he⟩
    have hi : lineReverse v i = ⟨e, he⟩ := (lineReverse v).apply_symm_apply _
    have hiv := congrArg Fin.val hi
    change (lineReverse v i).val = e at hiv
    rw [lineReverse_val] at hiv
    have hlt := i.isLt
    have hival : i.val = v.length - 2 - e := by
      simp only [lineCount, List.length_reverse] at hiv hlt he
      omega
    rw [← hival, hG i]
    change H (⟨e, he⟩ : Fin (lineCount v.reverse)) = _
    rw [hH, ← hi]
    exact lineNumerator_reverse v h.1 t z s σ hσ i
  rw [weave_congr _ _ heq]
  exact weave_points_congr _ _ (fun a ha => (hfix a (List.mem_reverse.mp ha)).symm)

/-- Interleaving adds the occurrences from the points and from the gaps. -/
private theorem count_weave {α V : Type*} (q : ℕ) (P : α → List (Factor V)) (G : ℕ → Factor V)
    (l : List α) : countF q (weave P G l) = countF q (l.flatMap P) +
      ∑ e : Fin (l.length - 1), countF q [G e] := by
  induction l generalizing G with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [weave]
    | cons b l =>
      rw [weave, countF_append, show G 0 :: weave P (fun e => G (e + 1)) (b :: l) =
        [G 0] ++ weave P (fun e => G (e + 1)) (b :: l) from rfl, countF_append, ih]
      have hsum : (∑ e : Fin (l.length + 1), countF q [G e]) =
          countF q [G 0] + ∑ e : Fin l.length, countF q [G (e.val + 1)] := Fin.sum_univ_succ _
      simp only [List.flatMap_cons, countF_append]
      change countF q (P a) + (countF q [G 0] +
        (countF q (P b) + countF q (l.flatMap P) + ∑ e : Fin l.length, countF q [G (e.val + 1)])) =
        countF q (P a) + (countF q (P b) + countF q (l.flatMap P)) +
        ∑ e : Fin (l.length + 1), countF q [G e]
      rw [hsum]
      omega

/-- An occurrence in one gap comes from a nonfixed pair bearing that name. -/
private theorem lineNumerator_of_count_ne_zero (v : List (Point n)) (t : Fin n → ℝ) (z : ℝ)
    (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (q : ℕ) (e : Fin (lineCount v))
    (h : countF q [lineNumerator v t z s σ e] ≠ 0) : σ e ≠ e ∧ q = 2 + n + (min e (σ e)).val := by
  by_cases he : σ e = e
  · simp [lineNumerator, he] at h
  · exact ⟨he, by simpa [lineNumerator, he, eq_comm] using h⟩

/-- A gap name occurs either twice, on the two paired gaps, or nowhere. -/
private theorem count_lineNumerator (v : List (Point n)) (t : Fin n → ℝ) (z : ℝ)
    (s : Fin (lineCount v) → ℝ) (σ : Equiv.Perm (Fin (lineCount v))) (hσ :
        Function.Involutive σ) (q : ℕ) :
    (∑ e, countF q [lineNumerator v t z s σ e]) = 0 ∨
      (∑ e, countF q [lineNumerator v t z s σ e]) = 2 ∧ 2 + n ≤ q := by
  by_cases hzero : ∀ e, countF q [lineNumerator v t z s σ e] = 0
  · left
    simp [hzero]
  · push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    obtain ⟨hne, hq⟩ := lineNumerator_of_count_ne_zero v t z s σ q i hi
    right
    refine ⟨?_, by omega⟩
    have heq (e : Fin (lineCount v)) : countF q [lineNumerator v t z s σ e] =
        (if e = i then 1 else 0) + (if e = σ i then 1 else 0) := by
      by_cases h₁ : e = i
      · subst e
        simp [lineNumerator, hne, Ne.symm hne, hq]
      · by_cases h₂ : e = σ i
        · subst e
          simp [lineNumerator, hσ i, hne, Ne.symm hne, hq, min_comm]
        · simp only [ite_eq_right h₁, ite_eq_right h₂, add_zero]
          by_contra hc
          obtain ⟨_, hq'⟩ := lineNumerator_of_count_ne_zero v t z s σ q e hc
          have hmin : min e (σ e) = min i (σ i) := Fin.ext (by omega)
          rw [min_def, min_def] at hmin
          split_ifs at hmin <;> first
            | exact h₁ hmin
            | exact h₂ hmin
            | exact h₂ ((hσ e).symm.trans (congrArg σ hmin))
            | exact h₁ (((hσ e).symm.trans (congrArg σ hmin)).trans (hσ i))
    simp [heq, Finset.sum_add_distrib]

/-- Adding the gap factors to a closed word keeps every index paired. -/
private theorem count_wordFactors_le_two {v : List (Point n)} {F : List (Factor ℝ)} {pr ki :
    Letter ℝ}
    (h : HasPairedIndices v F pr ki) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    PairedF (F ++ wordFactors v pr ki t z s σ) := by
  let G (e : ℕ) := if he : e < lineCount v then lineNumerator v t z s σ ⟨e, he⟩ else .prop 0
  have hG (e : Fin (lineCount v)) : G e = lineNumerator v t z s σ e := by simp [G, e.isLt]
  intro q
  have hc : countF q (wordFactors v pr ki t z s σ) = countF q (v.flatMap (pointFactors pr ki)) +
      ∑ e, countF q [lineNumerator v t z s σ e] := by
    rw [← (show countF q (wordFactors v pr ki t z s σ).reverse =
        countF q (wordFactors v pr ki t z s σ)
      from List.countP_reverse), wordFactors_eq_weave _ _ _ _ _ _ _ G hG, count_weave]
    change _ + (∑ e : Fin (lineCount v), countF q [G e]) = _
    simp only [hG]
  rw [countF_append, hc, ← Nat.add_assoc, ← countF_append]
  rcases h.2 q with h0 | ⟨h2, hq⟩ <;> rcases count_lineNumerator v t z s σ hσ q with h0' | ⟨h2',
      hq'⟩ <;> omega

/-- Each reflected pairing contributes the same trace after reversing and relabeling. -/
private theorem wordTrace_wordFactors_reverse {v : List (Point n)} {F : List (Factor ℝ)} {pr ki :
    Letter ℝ}
    (h : HasPairedIndices v F pr ki) (d : ℝ) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    wordTrace d (fun x y : ℝ => -(x * y)) 1 (F.reverse ++
      wordFactors v.reverse pr ki t z (s ∘ (lineReverse v).symm) ((lineReverse v).permCongr σ)) =
    wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t z s σ) := by
  let p := σ.trans Fin.revPerm
  have hF : F.map (Factor.sub (rename (lineRename n p))) = F := by
    calc
      _ = F.map id := List.map_congr_left fun a ha =>
          closed_factor_fixed h _ (List.mem_append_left _ ha)
      _ = _ := List.map_id _
  have hmap := wordTrace_rename d 1 (fun x y : ℝ => -(x * y)) (lineRename_injective n p)
    (F.reverse ++ (wordFactors v pr ki t z s σ).reverse)
  rw [List.map_append, List.map_reverse, hF, ← wordFactors_reverse h t z s σ hσ] at hmap
  rw [hmap]
  have hpt := count_wordFactors_le_two h t z s σ hσ
  have hp' : PairedF (F.reverse ++ (wordFactors v pr ki t z s σ).reverse) := by
    intro q
    simpa only [countF, List.countP_append, List.countP_reverse] using hpt q
  have hB (x y : ℝ) : -(x * y) = -(y * x) := by rw [mul_comm]
  rw [wordTrace_append_comm hB hp', ← List.reverse_append]
  exact wordTrace_reverse d (fun x y : ℝ => -(x * y)) 1 hB _ (fun q => by rcases hpt q with
      hh | hh <;> omega)

/-- Conjugating the pairing and reflecting lengths preserves each contribution to the moment. -/
private theorem traceMoment_reverse {v : List (Point n)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (h : HasPairedIndices v F pr ki) (d : ℝ) (t : Fin n → ℝ) (z : ℝ) (s : Fin (lineCount v) → ℝ) :
    traceMoment v.reverse d F.reverse pr ki t z (s ∘ (lineReverse v).symm) =
        traceMoment v d F pr ki t z s := by
  symm
  unfold traceMoment
  refine Finset.sum_equiv (lineReverse v).permCongr (pairings_congr (lineReverse v)) (fun σ hσ =>
      ?_)
  have hi : Function.Involutive σ := (Finset.mem_filter.mp hσ).2
  rw [prod_covariance_reverse v h.1 t s σ hi, wordTrace_wordFactors_reverse h d t z s σ hi]

/-- An equivalence of coordinate sets preserves integration over the positive orthant. -/
private theorem setIntegral_orth_comp {N M : ℕ} (e : Fin N ≃ Fin M) (f : (Fin M → ℝ) → ℝ) :
    (∫ s in orth (Fin N), f (s ∘ e.symm)) = ∫ u in orth (Fin M), f u := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin M => ℝ) e
  have hm : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ e
  have hE (s : Fin N → ℝ) : E s = s ∘ e.symm := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    change MeasurableEquiv.piCongrLeft (fun _ : Fin M => ℝ) e s (e j) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply, e.symm_apply_apply]
  have hs : E ⁻¹' orth (Fin M) = orth (Fin N) := by
    ext s
    rw [Set.mem_preimage, hE, mem_orth, mem_orth]
    exact e.symm.forall_congr_right (q := fun i => 0 < s i)
  have hm' := hm.restrict_preimage_emb E.measurableEmbedding (orth (Fin M))
  rw [hs] at hm'
  simpa only [hE] using hm'.integral_comp E.measurableEmbedding f

/-- **The integral of a word read backwards**, with the outer factors read backwards, is the same.
-/
theorem wordIntegral_reverse {n : ℕ} (v : List (Point n)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (h : HasPairedIndices v F pr ki) (d : ℝ) (t : Fin n → ℝ) (z : ℝ) :
    wordIntegral v.reverse d t z F.reverse pr ki = wordIntegral v d t z F pr ki := by
  unfold wordIntegral
  rw [← setIntegral_orth_comp (lineReverse v), congrArg (fun m => (-1 :
      ℝ) ^ m) (lineCount_reverse v).symm]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [gaussianWeight_reverse v h.1, traceMoment_reverse h]

end Amplitude

end

end QED.FourLoop.GroupV.Word

end
