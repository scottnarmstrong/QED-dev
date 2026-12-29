/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermTable
public import QED.FourLoop.LineTrace.Factor

/-!
# The factors of the terms from the kernel runs

A run of the kernel gives the value `lineValue` of an electron line in a ring of labels
(`QED.FourLoop.LineTrace.Factor`). A factor of a term is a sum of such values over its words.

* `Matches`: the finite conditions on the scalar products and on the numbers of the lines;
* `wordLabels_reading`: the Pauli projection of a word with all its transfer words;
* `wordLabels_mass`: the same for a word without the external vertex;
* `factorLabels_eq`: **a factor of a term is the sum of the line values of its words**;
* `factorFits_of_test`: the conditions of `factorLabels_eq` from a finite test.
-/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

noncomputable section

/-- The points of a word as points of an electron line of a run. -/
def toLinePoint : Word.Point 4 → Point
  | .photon i => .ph i.val
  | .external => .probe
  | .unit => .unit
  | .transfer => .kick

/-- Different points of a word are different points of the line. -/
theorem toLinePoint_injective : Function.Injective toLinePoint := by
  intro a b h
  cases a <;> cases b <;> simp_all [toLinePoint, Fin.ext_iff]

/-- The momentum with the number `i` in the runs as a vector. The number `0` is the external
momentum, which has the last place in a host; the numbers `1` to `4` are the photons. -/
def base (i : ℕ) :
    Fin 5 → ℝ := fun a => if i < 5 ∧ (if i = 0 then 4 else i - 1) = a.val then 1 else 0

/-- A combination of the momenta of the runs as a vector. -/
def vec (l : List (ℕ × ℤ)) : Fin 5 → ℝ := (l.map fun e => (e.2 : ℝ) • base e.1).sum

section
variable {q M : ℕ} (mask : Fin q → Finset Photon) (D : Fin 5 → Fin 5 →
    MvPolynomial (Fin (4 + q + M)) ℝ)

/-- The scalar product of two vectors as a sum of labels. -/
def pairLabels (a b : Fin 5 → ℝ) : LabelSum (4 + q + M) := numeratorLabels (dotPoly D a b)

/-- The scalar product by the entries of the vectors. -/
theorem pairLabels_eq (a b : Fin 5 → ℝ) :
    pairLabels D a b = ∑ i, ∑ j, (a i * b j) • numeratorLabels (D i j) := by
  simp only [pairLabels, numeratorLabels, dotPoly, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.smul_def]

private theorem pairLabels_add_left (a a' b : Fin 5 → ℝ) :
    pairLabels D (a + a') b = pairLabels D a b + pairLabels D a' b := by
  simp only [pairLabels_eq, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private theorem pairLabels_add_right (a b b' : Fin 5 → ℝ) :
    pairLabels D a (b + b') = pairLabels D a b + pairLabels D a b' := by
  simp only [pairLabels_eq, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private theorem pairLabels_smul_left (r : ℝ) (a b : Fin 5 → ℝ) :
    pairLabels D (r • a) b = r • pairLabels D a b := by
  simp only [pairLabels_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum]

private theorem pairLabels_smul_right (r : ℝ) (a b : Fin 5 → ℝ) :
    pairLabels D a (r • b) = r • pairLabels D a b := by
  simp only [pairLabels_eq, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← mul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

private theorem pairLabels_zero_left (b : Fin 5 → ℝ) : pairLabels D 0 b = 0 :=
  by simp [pairLabels_eq]

private theorem pairLabels_zero_right (b : Fin 5 → ℝ) : pairLabels D b 0 = 0 :=
  by simp [pairLabels_eq]

/-- The label of the photons of a word. -/
def photonMonomial (M : ℕ) (v : List (Word.Point 4)) : LabelSum (4 + q + M) :=
  labelMonomial (Fin.addCases (Fin.addCases (fun i => if Word.Point.photon i ∈ v then 1 else 0)
    fun _ => 0) fun _ => 0)

/-- **The conditions** that compare the data `Δ` of a run with a host: the dimension, the scalar
products with the sign of the runs, the inverse of each electron line as twice its label, and the
number `4 + j` of the line `j`. The variables of the run are half the labels. -/
structure Matches (Δ : Data (LabelSum (4 + q + M))) (num : List (ℕ × ℤ) → ℕ) (d : ℝ) : Prop where
  dim : Δ.dim = algebraMap ℝ _ d
  gram : ∀ i j, Δ.gram i j = -pairLabels D (base i) (base j)
  inv : ∀ j : Fin q, Δ.inv (4 + j.val) =
    (2 : ℝ) • labelMonomial (Pi.single (Fin.castAdd M (Fin.natAdd 4 j)) 1)
  num : ∀ j : Fin q, num ((0, 1) :: ((List.range 4).filter fun i => ∃ h : i < 4,
    (⟨i, h⟩ : Photon) ∈ mask j).map fun i => (i + 1, 1)) = 4 + j.val

variable {mask D} {Δ : Data (LabelSum (4 + q + M))} {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

private theorem dots_eq (h : Matches mask D Δ num d) (v : List (ℕ × ℤ)) (j : ℕ) :
    Δ.dots v j = -pairLabels D (vec v) (base j) := by
  rw [Data.dots, vec]
  induction v with
  | nil => simp [pairLabels_zero_left]
  | cons e v ih =>
    rw [List.map_cons, List.sum_cons, ih, h.gram, List.map_cons, List.sum_cons, pairLabels_add_left,
      pairLabels_smul_left, Algebra.smul_def, map_intCast]
    ring

private theorem pair_eq (h : Matches mask D Δ num d) (v w : List (ℕ × ℤ)) :
    Δ.pair v w = pairLabels D (vec v) (vec w) := by
  rw [Data.pair, vec, vec]
  induction w with
  | nil => simp [pairLabels_zero_right]
  | cons e w ih =>
    rw [List.map_cons, List.sum_cons, neg_add, ih, dots_eq h, List.map_cons, List.sum_cons,
      pairLabels_add_right, pairLabels_smul_right, Algebra.smul_def, map_intCast, vec]
    ring

private theorem numeratorLabels_wordTrace (f : List (Factor (Fin 5 → ℝ))) :
    numeratorLabels (wordTrace (MvPolynomial.C d) (dotPoly D) 1 f) =
      wordTrace (algebraMap ℝ _ d) (pairLabels D) 1 f := by
  let φ : MvPolynomial (Fin (4 + q + M)) ℝ →+* LabelSum (4 + q + M) :=
    (MvPolynomial.aeval (R := ℝ) (fun b : Fin (4 + q + M) =>
      (labelMonomial (-Pi.single b 1) : LabelSum _))).toRingHom
  have h1 : φ (MvPolynomial.C d) = algebraMap ℝ _ d := MvPolynomial.aeval_C _ d
  have h2 := map_wordTrace φ (MvPolynomial.C d) 1 (dotPoly D) f
  rw [h1, map_one] at h2
  exact h2

/-! ### Words -/

private theorem count_toLinePoint (v : List (Word.Point 4)) (i : Photon) :
    (v.map toLinePoint).count (.ph i.val) = v.count (.photon i) :=
  List.count_map_of_injective v toLinePoint toLinePoint_injective (.photon i)

private theorem lineAt_toLinePoint (v : List (Word.Point 4)) (e : ℕ) :
    lineAt (v.map toLinePoint) e =
    (0, 1) :: ((List.range 4).filter fun i => ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ photonsOver v e).map
      fun i => (i + 1, 1) := by
  rw [lineAt]
  congr 2
  refine List.filter_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have := count_toLinePoint (v.take (e + 1)) ⟨i, hi⟩
  rw [List.map_take] at this
  simp only [this, photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, hi, exists_true_left]

private theorem vec_lineAt (v : List (Word.Point 4)) (e : ℕ) :
    vec (lineAt (v.map toLinePoint) e) = Fin.snoc (lineVector v e) 1 := by
  have h (P : ℕ → Bool) (a : Fin 5) : vec ((0, 1) :: ((List.range 4).filter P).map fun i =>
    (i + 1, 1)) a =
      if a = 4 then 1 else if P a.val then 1 else 0 := by
    cases h0 : P 0 <;> cases h1 : P 1 <;> cases h2 : P 2 <;> cases h3 : P 3 <;>
      fin_cases a <;> simp [vec, base, List.range_succ, h0, h1, h2, h3]
  funext a
  rw [lineAt_toLinePoint, h]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc, lineVector]
    have : i.castSucc ≠ (4 : Fin 5) := (Fin.castSucc_lt_last i).ne
    simp [this]

private theorem vec_outP : vec outP = Pi.single (Fin.last 4) 1 := by
  funext a
  fin_cases a <;> simp [vec, base, outP, Fin.ext_iff]

/-- A letter of a run is the letter `b` of the trace. -/
def LetterEq (a : Letter (List (ℕ × ℤ))) (b : Letter ℝ) : Prop :=
  [Factor.on vec (.site a)] = [Factor.site b].map liftFactor

private theorem letter_idx (i : ℕ) : LetterEq (.idx i) (.idx i) := rfl

private theorem letter_out : LetterEq (.vec outP) (.vec 1) := by
  simp only [LetterEq, Factor.on, Letter.on, vec_outP]; rfl

private theorem lineWord_eq (v : List (Word.Point 4)) {pr ki : Letter (List (ℕ × ℤ))}
    {pr' ki' : Letter ℝ} (hp : LetterEq pr pr') (hk : LetterEq ki ki') :
    (lineWord pr ki (v.map toLinePoint)).map (Factor.on vec) = loopFactors v pr' ki' := by
  rw [lineWord, loopFactors, List.map_flatten, List.map_reverse, List.map_map]
  congr 2
  rw [List.length_map]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply, List.map_append]
  have hk1 : k < v.length := by simpa using h1
  congr 1
  · have : k + 1 < v.length ↔ k < lineCount v := by rw [lineCount]; omega
    by_cases hg : k < lineCount v
    · rw [ite_eq_left (this.2 hg), dite_eq_left hg, List.map_singleton, Factor.on, vec_lineAt]; rfl
    · rw [ite_eq_right fun h => hg (this.1 h), dite_eq_right hg]; rfl
  · have : (v.map toLinePoint).getD k .unit = toLinePoint (v.get ⟨k, hk1⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk1]; rfl
    rw [this]
    cases v.get ⟨k, hk1⟩ with
    | photon i => rfl
    | external => exact hp
    | unit => rfl
    | transfer => exact hk

private theorem lineTrace_eq (h : Matches mask D Δ num d) (v : List (Word.Point 4))
    {F : List (Factor (List (ℕ × ℤ)))} {F' : List (Factor ℝ)}
    (hF : F.map (Factor.on vec) = F'.map liftFactor) {pr ki : Letter (List (ℕ × ℤ))}
    {pr' ki' : Letter ℝ} (hp : LetterEq pr pr') (hk : LetterEq ki ki') :
    lineTrace Δ F pr ki (v.map toLinePoint) = numeratorLabels (loopTrace D d v F' pr' ki') := by
  rw [lineTrace, loopTrace, numeratorLabels_wordTrace, h.dim, wordTrace_on _ _ vec (pair_eq h),
    List.map_append, hF, lineWord_eq v hp hk]

private theorem numeratorLabels_add (P Q : MvPolynomial (Fin (4 + q + M)) ℝ) :
    numeratorLabels (P + Q) = numeratorLabels P + numeratorLabels Q := map_add _ _ _

private theorem numeratorLabels_sub (P Q : MvPolynomial (Fin (4 + q + M)) ℝ) :
    numeratorLabels (P - Q) = numeratorLabels P - numeratorLabels Q := map_sub _ _ _

private theorem numeratorLabels_smul (r : ℝ) (P : MvPolynomial (Fin (4 + q + M)) ℝ) :
    numeratorLabels (r • P) = r • numeratorLabels P := map_smul _ _ _

private theorem on_out :
    Factor.on vec (.prop outP) = liftFactor restFactor := by rw [Factor.on, vec_outP]; rfl

private theorem on_letter {a : Letter (List (ℕ × ℤ))} {b : Letter ℝ} (h : LetterEq a b) :
    Factor.on vec (.site a) = liftFactor (.site b) := by
  simpa [LetterEq] using h

private theorem on_mu : Factor.on vec (.site (.idx 0)) = liftFactor externalFactor := rfl

private theorem restSum_eq (h : Matches mask D Δ num d) (v : List (Word.Point 4)) :
    restSum Δ (v.map toLinePoint) = (2 : ℝ) • numeratorLabels (readingPoly D v .rest d) := by
  have hA {a : Letter (List (ℕ × ℤ))} {b : Letter ℝ} (hab : LetterEq a b) :
      lineTrace Δ [.prop outP, .site (.idx 0), .site a, .site a] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [restFactor, externalFactor, .site b,
            .site b] (.idx 0) b) ∧
      lineTrace Δ [.prop outP, .site a, .site (.idx 0), .site a] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [restFactor, .site b, externalFactor,
            .site b] (.idx 0) b) ∧
      lineTrace Δ [.site a, .site (.idx 0), .site a, .prop outP] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [.site b, externalFactor, .site b,
            restFactor] (.idx 0) b) ∧
      lineTrace Δ [.site a, .site a, .site (.idx 0), .prop outP] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [.site b, .site b, externalFactor,
            restFactor] (.idx 0) b) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine lineTrace_eq h v ?_ (letter_idx 0) hab <;>
      simp only [List.map_cons, List.map_nil, on_out, on_mu, on_letter hab]
  have hC : lineTrace Δ [.prop outP, .site (.idx 0),
    .prop outP] (.idx 0) (.idx 1) (v.map toLinePoint) =
      numeratorLabels (loopTrace D d v [restFactor, externalFactor,
        restFactor] (.idx 0) (.idx 1)) := by
    refine lineTrace_eq h v ?_ (letter_idx 0) (letter_idx 1)
    simp only [List.map_cons, List.map_nil, on_out, on_mu]
  obtain ⟨a1, a2, a3, a4⟩ := hA (letter_idx 1)
  obtain ⟨b1, b2, b3, b4⟩ := hA letter_out
  simp only [restSum, readingPoly, applyReading, a1, a2, a3, a4, b1, b2, b3, b4, hC,
    numeratorLabels_add, numeratorLabels_sub, numeratorLabels_smul, h.dim]
  have h1 : (algebraMap ℝ (LabelSum (4 + q + M)) d - 1) ^ 2 = algebraMap ℝ _ ((d - 1) ^ 2) := by
    rw [map_pow, map_sub, map_one]
  have h2 : (2 : LabelSum (4 + q + M)) = algebraMap ℝ _ 2 := (map_ofNat _ 2).symm
  rw [h1, h2, ← map_mul, ← Algebra.smul_def]
  module

private theorem kickSum_eq (h : Matches mask D Δ num d) (v : List (Word.Point 4)) :
    kickSum Δ (v.map toLinePoint) = numeratorLabels (readingPoly D v .transfer d) := by
  have hA {a : Letter (List (ℕ × ℤ))} {b : Letter ℝ} (hab : LetterEq a b) :
      lineTrace Δ [.prop outP, .site a, .site (.idx 0), .prop outP] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [restFactor, .site b, externalFactor,
            restFactor] (.idx 0) b) ∧
      lineTrace Δ [.prop outP, .site (.idx 0), .site a, .prop outP] (.idx 0) a (v.map toLinePoint) =
          numeratorLabels (loopTrace D d v [restFactor, externalFactor, .site b,
            restFactor] (.idx 0) b) := by
    refine ⟨?_, ?_⟩ <;> refine lineTrace_eq h v ?_ (letter_idx 0) hab <;>
      simp only [List.map_cons, List.map_nil, on_out, on_mu, on_letter hab]
  obtain ⟨a1, a2⟩ := hA (letter_idx 1)
  obtain ⟨b1, b2⟩ := hA letter_out
  simp only [kickSum, readingPoly, applyReading, a1, a2, b1, b2, numeratorLabels_add,
    numeratorLabels_sub]

private theorem massSum_eq (h : Matches mask D Δ num d) (v : List (Word.Point 4)) :
    massSum Δ (v.map toLinePoint) = numeratorLabels (readingPoly D v .mass d) := by
  refine lineTrace_eq h v ?_ (letter_idx 0) (letter_idx 1)
  simp only [List.map_cons, List.map_nil, on_out]

/-! ### The lines -/

private theorem labelMonomial_add {K : ℕ} (a b : Fin K → ℤ) :
    labelMonomial (a + b) = labelMonomial a * labelMonomial b := by
  rw [labelMonomial, labelMonomial, labelMonomial, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem labelMonomial_zero {K : ℕ} : labelMonomial (0 : Fin K → ℤ) = 1 := rfl

variable (mask) in
/-- The powers of the electron lines in a word. -/
def linePowers (M : ℕ) (v : List (Word.Point 4)) : Fin (4 + q + M) → ℤ :=
  Fin.addCases (Fin.addCases (fun _ => 0)
    fun j => (((Finset.range (lineCount v)).filter fun e => photonsOver v e = mask j).card : ℤ))
      fun _ => 0

private theorem powers_eq (v : List (Word.Point 4)) :
    labelMonomial (wordPowers mask M v) = photonMonomial M v *
      labelMonomial (linePowers mask M v) := by
  rw [photonMonomial, ← labelMonomial_add]
  congr 1
  funext b
  refine Fin.addCases (fun b => Fin.addCases (fun i => ?_) (fun j => ?_) b) (fun b => ?_) b <;>
    simp [wordPowers, linePowers]

private theorem prod_labelMonomial {K : ℕ} (s : ℕ → Fin K → ℤ) (n : ℕ) :
    ((List.range n).map fun e => (2 : ℝ) • labelMonomial (s e)).prod =
      (2 : ℝ) ^ n • labelMonomial (∑ e ∈ Finset.range n, s e) := by
  induction n with
  | zero => simp [labelMonomial_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.sum_range_succ,
      labelMonomial_add, List.map_singleton, List.prod_singleton, smul_mul_smul_comm, pow_succ]

variable (mask) in
/-- Every line of the word is a line of the host. -/
def HasLinesIn (v : List (Word.Point 4)) : Prop := ∀ e < lineCount v, ∃ j, mask j = photonsOver v e

private theorem lineInv_eq (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hc : HasLinesIn mask v) :
    lineInv Δ num (v.map toLinePoint) = ((-1) ^ lineCount v * 2 ^ lineCount v : ℝ) •
      labelMonomial (linePowers mask M v) := by
  classical
  by_cases h0 : lineCount v = 0
  · have : linePowers mask M v = 0 := by
      funext b
      refine Fin.addCases (fun b => Fin.addCases (fun i => ?_) (fun j => ?_) b) (fun b =>
        ?_) b <;> simp [linePowers, h0]
    have h1 : v.length - 1 = 0 := h0
    simp [lineInv, lineNos, lineSign, h0, h1, this, labelMonomial_zero]
  obtain ⟨j0, -⟩ := hc 0 (Nat.pos_of_ne_zero h0)
  have : Nonempty (Fin q) := ⟨j0⟩
  choose! c hc using hc
  have key : (lineNos num (v.map toLinePoint)).map Δ.inv =
      (List.range (lineCount v)).map fun e =>
        (2 : ℝ) • labelMonomial (Pi.single (Fin.castAdd M (Fin.natAdd 4 (c e))) (1 : ℤ)) := by
    rw [lineNos, List.length_map, List.map_map]
    refine List.map_congr_left fun e he => ?_
    rw [Function.comp_apply, lineAt_toLinePoint, ← hc e (List.mem_range.1 he), h.num, h.inv]
  have hs : ∑ e ∈ Finset.range (lineCount v), (Pi.single (Fin.castAdd M (Fin.natAdd 4 (c e)))
    (1 : ℤ) : Fin (4 + q + M) → ℤ) =
      linePowers mask M v := by
    funext b
    rw [Finset.sum_apply]
    refine Fin.addCases (fun b => Fin.addCases (fun i => ?_) (fun j => ?_) b) (fun b => ?_) b
    · simp only [linePowers, Fin.addCases_right]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Pi.single_apply, ite_eq_right]
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
    · simp only [linePowers, Fin.addCases_left]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Pi.single_apply, ite_eq_right]
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
    · simp only [linePowers, Fin.addCases_left, Fin.addCases_right]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have : photonsOver v e = mask j ↔ j = c e := by
        rw [← hc e (Finset.mem_range.1 he), hi.eq_iff, eq_comm]
      rw [Pi.single_apply]
      simp only [this, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Nat.add_left_cancel_iff]
      split_ifs <;> rfl
  rw [lineInv, key, prod_labelMonomial, hs, lineSign, List.length_map, Algebra.smul_def,
    Algebra.smul_def, map_mul, ← mul_assoc]
  congr 2
  simp only [lineCount, map_pow, map_neg, map_one, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **One word of a factor.** -/
private theorem wordLabels_eq (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hc : HasLinesIn mask v) (c : ℚ) (k : ReadingKind) :
    wordLabels mask D d (c, k, v) = ((c : ℝ) * (1 / 2) ^ lineCount v) •
      (photonMonomial M v * (lineInv Δ num (v.map toLinePoint) *
        numeratorLabels (readingPoly D v k d))) := by
  have h2 : ((1 / 2 : ℝ) ^ lineCount v * 2 ^ lineCount v) = 1 := by rw [← mul_pow]; norm_num
  rw [wordLabels, powers_eq, lineInv_eq h hi hc, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc (photonMonomial M v)]
  congr 1
  simp only
  linear_combination -(c : ℝ) * (-1) ^ lineCount v * h2

/-- One word with a transfer point. -/
private theorem transferLabels_eq (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)} {g : ℕ} (hg : g < lineCount v)
    (hc : HasLinesIn mask (v.insertIdx (g + 1) .transfer)) :
    wordLabels mask D d (if Word.Point.external ∈ v.take (g + 1) then 1/2 else -1/2, .transfer,
      v.insertIdx (g + 1) .transfer) =
    ((1 / 2 : ℝ) ^ (lineCount v + 2)) • (photonMonomial M v *
      ((if Point.probe ∈ (v.map toLinePoint).take (g + 1) then 1 else -1) *
      lineInv Δ num ((v.map toLinePoint).insertIdx (g + 1) .kick) *
        kickSum Δ ((v.map toLinePoint).insertIdx (g + 1) .kick))) := by
  have hl : g + 1 ≤ v.length := by rw [lineCount] at hg; omega
  have h1 : lineCount (v.insertIdx (g + 1) .transfer) = lineCount v + 1 := by
    rw [lineCount, List.length_insertIdx_of_le_length hl, lineCount]; rw [lineCount] at hg; omega
  have h2 : photonMonomial (q := q) M (v.insertIdx (g + 1) .transfer) = photonMonomial M v := by
    simp only [photonMonomial, List.mem_insertIdx hl, reduceCtorEq, false_or]
  have h3 : (v.map toLinePoint).insertIdx (g + 1) .kick =
      (v.insertIdx (g + 1) .transfer).map toLinePoint := by
    rw [List.map_insertIdx]; rfl
  have h4 : Point.probe ∈ (v.map toLinePoint).take (g + 1) ↔ Word.Point.external ∈ v.take (g +
      1) := by
    rw [← List.map_take]; exact List.mem_map_of_injective toLinePoint_injective (a := .external)
  rw [wordLabels_eq h hi hc, h1, h2, h3, kickSum_eq h]
  simp only [h4]
  split_ifs
  · rw [one_mul]; congr 1; push_cast; ring
  · rw [neg_one_mul, neg_mul, mul_neg, smul_neg, ← neg_smul]; congr 1; push_cast; ring

/-- **The Pauli projection of one word** with all its transfer words. -/
theorem wordLabels_reading (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)}
    (hc : ∀ x ∈ ((1, .rest, v) :: transferWords v : List WeightedWord), HasLinesIn mask x.2.2) :
    (((1, .rest, v) :: transferWords v : List WeightedWord).map (wordLabels mask D d)).sum =
      ((1 / 2 : ℝ) ^ (lineCount v + 2)) • (photonMonomial M v *
        reading Δ num (v.map toLinePoint)) := by
  have hk : (transferWords v).map (wordLabels mask D d) = (List.range (lineCount v)).map fun g =>
    ((1 / 2 : ℝ) ^ (lineCount v + 2)) • (photonMonomial M v *
    ((if Point.probe ∈ (v.map toLinePoint).take (g + 1) then 1 else -1) *
      lineInv Δ num ((v.map toLinePoint).insertIdx (g + 1) .kick) *
        kickSum Δ ((v.map toLinePoint).insertIdx (g + 1) .kick))) := by
    rw [transferWords, List.map_map]
    refine List.map_congr_left fun g hg => ?_
    exact transferLabels_eq h hi (List.mem_range.1 hg)
      (hc _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
  rw [List.map_cons, List.sum_cons, hk, wordLabels_eq h hi (hc _ List.mem_cons_self)]
  have h1 : (v.map toLinePoint).length - 1 = lineCount v := by rw [List.length_map, lineCount]
  have h2 (x y : LabelSum (4 + q + M)) : 2 * x * ((2 : ℝ) • y) = (4 : ℝ) • (x * y) := by
    have h2 : (2 : LabelSum (4 + q + M)) = algebraMap ℝ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← Algebra.smul_def, smul_mul_smul_comm]
    norm_num
  have h3 : ((1 : ℚ) : ℝ) * (1 / 2) ^ lineCount v = (1 / 2) ^ (lineCount v + 2) * 4 := by
    push_cast; ring
  rw [reading, restSum_eq h, h1, h2, mul_add, smul_add, mul_smul_comm, smul_smul, h3,
    ← List.sum_map_mul_left, List.smul_sum, List.map_map]
  rfl

/-- **A word without the external vertex.** -/
theorem wordLabels_mass (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hc : HasLinesIn mask v) :
    wordLabels mask D d (1, .mass, v) = ((1 / 2 : ℝ) ^ lineCount v) • (photonMonomial M v *
      (lineInv Δ num (v.map toLinePoint) * massSum Δ (v.map toLinePoint))) := by
  rw [wordLabels_eq h hi hc, massSum_eq h, Rat.cast_one, one_mul]

/-- The power of `2` of a factor: one for each of its `n` lines, and two more for a vertex. -/
def ReadingFactor.twos : ReadingFactor → ℕ → ℕ
  | .vertex _ _ _ _ _, n => n + 2
  | .mass _ _, n => n

/-- The electron lines of a factor. -/
def factorWords : ReadingFactor → List (List (Word.Point 4))
  | .mass w j => insertedWords (markedWord w none) (markedWord w none).length j 0
  | .vertex _ w p j k => insertedWords (markedWord w (some p)) p j k

/-- The finite conditions for a factor: all its words have `n` lines and the photons of `v₀`, all
lines are lines of the host, and the external vertex is there exactly if the factor is a vertex
with the Pauli projection. -/
structure FactorFits (mask : Fin q → Finset Photon) (x : ReadingFactor) (n : ℕ)
    (v₀ : List (Word.Point 4)) : Prop where
  covered : ∀ y ∈ x.words, HasLinesIn mask y.2.2
  lineCount : ∀ v ∈ factorWords x, lineCount v = n
  photons : ∀ v ∈ factorWords x, ∀ i, Word.Point.photon i ∈ v ↔ Word.Point.photon i ∈ v₀
  external : ∀ v ∈ factorWords x, Word.Point.external ∈ v ↔ x.isPauli = true
  isPauli : ∀ w p j k, x ≠ .vertex false w p j k

/-- **A factor of a term is the sum of the values of its words**, times the label of the photons
and the factor `(1/2) ^ (n + 2)` for a vertex or `(1/2) ^ n` for a self-energy with `n` lines. -/
theorem factorLabels_eq (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {x : ReadingFactor} {n : ℕ} {v₀ : List (Word.Point 4)} (hx : FactorFits mask x n v₀) :
    factorLabels mask D d x = ((1 / 2 : ℝ) ^ ReadingFactor.twos x n) •
      (photonMonomial M v₀ * ((factorWords x).map fun v =>
        lineValue Δ num (v.map toLinePoint)).sum) := by
  have hph (v) (hv : v ∈ factorWords x) : photonMonomial (q := q) M v = photonMonomial M v₀ := by
    simp only [photonMonomial, hx.photons v hv]
  have hpr (v : List (Word.Point 4)) : Point.probe ∈ v.map toLinePoint ↔ Word.Point.external ∈ v :=
    List.mem_map_of_injective toLinePoint_injective (a := .external)
  rw [← List.sum_map_mul_left, List.smul_sum, List.map_map]
  cases x with
  | mass w j =>
    rw [factorLabels, ReadingFactor.words, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
    have h1 : Point.probe ∉ v.map toLinePoint := fun e => by
      simpa [ReadingFactor.isPauli] using (hx.external v hv).1 ((hpr v).1 e)
    rw [Function.comp_apply, wordLabels_mass h hi (hx.covered _ (List.mem_map.2 ⟨v, hv, rfl⟩)),
      hx.lineCount v hv, hph v hv, Function.comp_apply, lineValue, ite_eq_right h1,
      ReadingFactor.twos]
  | vertex b w p j k =>
    cases b with
    | false => exact absurd rfl (hx.isPauli w p j k)
    | true =>
      rw [factorLabels, ReadingFactor.words, List.map_flatMap, List.flatMap_def, List.sum_flatten,
        List.map_map]
      refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      have h1 : Point.probe ∈ v.map toLinePoint := (hpr v).2 ((hx.external v hv).2 rfl)
      rw [Function.comp_apply, wordLabels_reading h hi fun y hy =>
        hx.covered y (List.mem_flatMap.2 ⟨v, hv, hy⟩), hx.lineCount v hv, hph v hv,
        Function.comp_apply, lineValue, ite_eq_left h1, ReadingFactor.twos]

end

/-! ### The finite conditions as a test -/

instance decidableHasLinesIn {q : ℕ} {mask : Fin q → Finset Photon} (v : List (Word.Point 4)) :
    Decidable (HasLinesIn mask v) := by unfold HasLinesIn; infer_instance

/-- The conditions of `FactorFits` as a Boolean test. A vertex with the reading of the charge is
excluded. -/
def factorTest {q : ℕ} (mask : Fin q → Finset Photon) (x : ReadingFactor) (n : ℕ)
    (v₀ : List (Word.Point 4)) : Bool :=
  (match x with | .vertex false _ _ _ _ => false | _ => true) &&
    decide (∀ y ∈ x.words, HasLinesIn mask y.2.2) &&
    (factorWords x).all fun v => decide (lineCount v = n) &&
      decide (∀ i, Word.Point.photon i ∈ v ↔ Word.Point.photon i ∈ v₀) &&
      decide (Word.Point.external ∈ v ↔ x.isPauli = true)

/-- **The finite conditions for a factor, from the test.** -/
theorem factorFits_of_test {q : ℕ} {mask : Fin q → Finset Photon} {x : ReadingFactor} {n : ℕ}
    {v₀ : List (Word.Point 4)} (h : factorTest mask x n v₀ = true) : FactorFits mask x n v₀ := by
  simp only [factorTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h2, fun v hv => (h3 v hv).1.1, fun v hv => (h3 v hv).1.2, fun v hv => (h3 v hv).2, ?_⟩
  rintro w p j k rfl
  exact absurd h1 (by simp)

end

end QED.FourLoop.GroupV.TraceLabels

end
