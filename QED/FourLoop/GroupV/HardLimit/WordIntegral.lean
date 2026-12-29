/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.WordIntegralTerms

/-!
# The integral of the limit over the lines of a word

`integral_limitIntegrand`, `integral_limitIntegrand_charge`: the integral of the limit over all
lengths is the value that the rules for hard blocks give (`hardLimitValue`, `hardLimitAtRest`). The
numbers of the hard blocks are integrals over their inner lines, and the values of the remaining
words are integrals over the other lines.

A block without other points leaves one unit point or two unit points with a line of length zero
between them. By `integral_zero_line` the word with two unit points is a combination of the words
with one unit point and with none (`partsIntegral_two_units`). This gives the coefficients of
`replaceHardBlock` (`tableSum_integratedTable`).
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

variable {N : ℕ}

attribute [local simp] WordIntegral.extendLengths_fin WordIntegral.integral_orth_fin_zero

namespace WordIntegral

/-- The integrand of a word with the photon parameters and the sign. -/
def signedIntegrand (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (w : PhotonWord)
    (s : ℕ → ℝ) : ℝ := timeProduct t w * (-1) ^ lineCount w * slowIntegrand w d t F pr ki s

/-- The value of a concatenation: the integral over the lengths of the lines between its members
that are not empty. The lines inside the members have length zero. -/
def partsIntegral (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (cs : List PhotonWord) : ℝ :=
  let bs := cs.filter fun C => C ≠ []
  ∫ r in orth (BoundaryLines bs), signedIntegrand d t F pr ki bs.flatten (paddedLength bs r)

/-- If no member is empty, the integral is over all lines between the members. -/
theorem partsIntegral_of_ne_nil (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    {cs : List PhotonWord} (hc : ∀ C ∈ cs, C ≠ []) :
    partsIntegral d t F pr ki cs = ∫ r in orth (BoundaryLines cs), signedIntegrand d t F pr ki
        cs.flatten (paddedLength cs r) := by
  have hf : (cs.filter fun C => C ≠ []) = cs := List.filter_eq_self.mpr (by simpa using hc)
  exact congrArg (fun bs : List PhotonWord =>
    ∫ r in orth (BoundaryLines bs), signedIntegrand d t F pr ki bs.flatten (paddedLength bs r)) hf

/-- The integrand with length zero inside the members is integrable. -/
theorem integrableOn_signedIntegrand {d : ℝ} {t : Times} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    {cs : List PhotonWord} (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hc : ∀ C ∈ cs, C ≠ [])
    (hv : IsClosedCovered cs.flatten) :
    IntegrableOn (fun r => signedIntegrand d t F pr ki cs.flatten (paddedLength cs r))
        (orth (BoundaryLines cs)) := by
  exact (integrableOn_slowIntegrand hd ht hv (fun j _ => measurable_paddedLength cs j)
    (fun _ hx => paddedLength_nonneg cs hx) (fun r _ => (sum_paddedLength cs hc r).ge)).const_mul
      (timeProduct t cs.flatten * (-1) ^ lineCount cs.flatten)

/-- The parts that are left of the blocks for a choice. -/
def chosenParts (d : ℝ) (t : Times) (S : Finset Photon) (bs : List PhotonWord)
    (a : Fin bs.length → Bool) : List PhotonWord :=
  List.ofFn fun i => (chosenBlock d t S bs[i.val] 0 (a i)).word

/-- These parts are parts of the blocks, and none of them is empty. -/
theorem forall₂_chosenParts {v : PhotonWord} {S : Finset Photon} (hv : IsClosedCovered v) (d : ℝ)
    (t : Times) {a : Fin (hardBlocks S v).length → Bool}
    (ha : a ∈ selections (hardBlocks S v).length (fun i =>
        blockChoices S (hardBlocks S v)[i.val])) :
    List.Forall₂ (IsSlowPart S) (hardBlocks S v) (chosenParts d t S (hardBlocks S v) a) ∧
      ∀ C ∈ chosenParts d t S (hardBlocks S v) a, C ≠ [] := by
  constructor
  · apply List.forall₂_of_length_eq_of_get
    · simp [chosenParts]
    · intro i h₁ h₂
      simpa [chosenParts] using (isSlowPart_chosenBlock hv (List.getElem_mem h₁) d t 0
          (mem_of_mem_selections ha ⟨i, h₁⟩)).1
  · intro C hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
    exact (isSlowPart_chosenBlock hv (List.getElem_mem i.isLt) d t 0 (mem_of_mem_selections ha i)).2

/-- The lines inside the part of a block have length zero. -/
theorem lineSource_chosenBlock (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (p : ℕ)
    (a : Bool) (s : ℕ → ℝ) :
    ((chosenBlock d t S B p a).lineSource.map fun x => (x.map s).getD 0) =
      List.replicate (lineCount (chosenBlock d t S B 0 a).word) 0 := by
  by_cases h : B.length = 1
  · simp [chosenBlock, h, lineCount]
  · cases hl : loosePoints S B with
    | nil => cases a <;> simp [chosenBlock, h, hl, lineCount]
    | cons x xs => cases xs <;> simp [chosenBlock, h, hl, lineCount]

/-- The lengths in a term: zero inside the parts, and the old lengths between them. -/
theorem lineSource_chosenTerm (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (bs : List PhotonWord)
    (a : Fin bs.length → Bool) (s : ℕ → ℝ) :
    ((chosenTerm d t S p bs a).lineSource.map fun x => (x.map s).getD 0) =
      padLengths 0 (chosenParts d t S bs a)
        (List.ofFn fun i : BoundaryLines bs => s (p + blockStart bs (i.val + 1) - 1)) := by
  induction bs generalizing p with
  | nil => rfl
  | cons B Bs ih =>
    rw [chosenTerm]
    simp only [List.map_append, chosenParts, List.ofFn_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, lineSource_chosenBlock]
    cases Bs with
    | nil => simp [chosenTerm, padLengths]
    | cons C Cs =>
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel] at ⊢
      simp only [List.ofFn_succ, List.getElem_cons_zero, List.take_succ_cons, blockStart,
        Fin.val_zero, Fin.val_succ, List.flatten_cons, List.length_append,
        List.cons_ne_nil,
        ite_false, List.map_cons, List.map_nil, Option.map_some, Option.getD_some, padLengths,
        List.headD_cons, List.tail_cons, List.singleton_append, List.append_assoc, Nat.add_assoc]
      rw [chosenParts, List.ofFn_succ]
      simp [List.take_succ_cons]

/-- The lengths of a term as entries of a list. -/
theorem lengths_eq_getD (x : LimitTerm) (s : ℕ → ℝ) (e : ℕ) :
    x.lengths s e = (x.lineSource.map fun k => (k.map s).getD 0).getD e 0 := by
  let f := fun k : Option ℕ => (k.map s).getD 0
  change x.lengths s e = (x.lineSource.map f).getD e (f none)
  rw [List.getD_map]
  cases h : x.lineSource[e]? with
  | none => simp [LimitTerm.lengths, h, f]
  | some k => cases k <;> simp [LimitTerm.lengths, h, f]

/-- The coefficient of a block depends only on the lengths of the lines of the block. -/
theorem coeff_chosenBlock_congr {S : Finset Photon} {v B : PhotonWord} (hv : IsClosedCovered v)
    (hB : B ∈ hardBlocks S v) (d : ℝ) (t : Times) (p : ℕ) (a : Bool) (s r : ℕ → ℝ)
    (h : ∀ e < lineCount B, s (p + e) = r e) :
    (chosenBlock d t S B p a).coeff s = (chosenBlock d t S B 0 a).coeff r := by
  by_cases hlen : B.length = 1
  · simp [chosenBlock, hlen]
  · cases hl : loosePoints S B with
    | nil =>
      have he : (fun e : Fin (lineCount B) => s (p + e)) = fun (e : Fin (lineCount B)) => r e.val :=
        funext fun e => h e e.isLt
      cases a <;> simp [chosenBlock, hlen, hl, vectorCoeffSum, scalarCoeffSum, he]
    | cons x xs =>
      cases xs with
      | cons y ys => simp [chosenBlock, hlen, hl]
      | nil =>
        obtain ⟨he, hw⟩ := eq_insertPoint_of_loosePoints hv hB hlen hl
        have hg : lineCount B = lineCount (hardCore S B) + 1 := (congrArg lineCount hw).trans
            (lineCount_insertPoint _ _ he)
        have han {y : Point 4} :
            (fun e : Fin (lineCount (insertPoint y (hardCore S B) (loosePosition S B))) =>
            s (p + e)) =
            fun (e : Fin (lineCount (insertPoint y (hardCore S B) (loosePosition S B)))) =>
                r e.val := by
          funext e
          exact h e (by rw [hg, ← lineCount_insertPoint _ y he]; exact e.isLt)
        simp only [chosenBlock, hlen, ite_false, hl, onePointCoeff, zero_add]
        split <;> simp only [han]

/-- The integral of the coefficient of a block over the lengths of its lines. -/
def blockCoeff (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (a : Bool) : ℝ :=
  ∫ u in orth (Fin (lineCount B)), (chosenBlock d t S B 0 a).coeff (extendLengths u)

/-- The coefficient of a block without the external point is integrable. -/
theorem integrableOn_coeff_chosenBlock {d : ℝ} {t : Times} {S : Finset Photon} {v B : PhotonWord}
    {a : Bool} (hL : WardIdentityUpTo N) (hd : d ∈ dimBand) (ht : t ∈ orth Photon)
    (hv : IsClosedCovered v) (hcore : HasShortCores N S v) (hB : B ∈ hardBlocks S v)
    (hnp : .external ∉ B) :
    IntegrableOn (fun u => (chosenBlock d t S B 0 a).coeff (extendLengths u))
        (orth (Fin (lineCount B))) := by
  by_cases hlen : B.length = 1
  · have : IsEmpty (Fin (lineCount B)) := by
      rw [show lineCount B = 0 by simp [lineCount, hlen]]
      infer_instance
    simp only [IntegrableOn, chosenBlock, hlen, ite_true, integrable_const_iff]
    right
    simp only [orth, volume_pi, Measure.restrict_pi_pi]
    exact ⟨by simp [Measure.pi_empty_univ]⟩
  · have hc := isHardWord_hardCore hv hB hlen
    have hs := hcore B hB (List.count_eq_zero_of_not_mem hnp)
    cases hl : loosePoints S B with
    | nil =>
      rw [hardCore_eq_self hl] at hc hs
      obtain ⟨hA, hB⟩ := integrableOn_coeffSums hL hd ht hc hs
      cases a
      · simp only [chosenBlock, hlen, ite_false, hl, Bool.false_eq_true, zero_add]
        exact hB.sub hA
      · simpa [chosenBlock, hlen, hl] using hA.neg
    | cons x xs =>
      cases xs with
      | cons y ys => simp [chosenBlock, hlen, hl]
      | nil =>
        obtain ⟨he, hw⟩ := eq_insertPoint_of_loosePoints hv hB hlen hl
        have hg : lineCount B = lineCount (hardCore S B) + 1 := (congrArg lineCount hw).trans
            (lineCount_insertPoint _ _ he)
        simpa [chosenBlock, hlen, hl] using integrableOn_onePointCoeff (x := x) hL hd ht hc hs he hg

/-- A block with the external point has one choice. -/
theorem choice_eq_false_of_external {S : Finset Photon} {B : PhotonWord} {a : Bool}
    (hB : .external ∈ B) (ha : a ∈ blockChoices S B) : a = false := by
  by_cases hlen : B.length = 1
  · simpa [blockChoices, hlen] using ha
  · have hpl : .external ∈ loosePoints S B := by simp [loosePoints, hB, IsHardPoint]
    cases hl : loosePoints S B with
    | nil => simp [hl] at hpl
    | cons x xs => cases xs <;> simp [blockChoices, hlen, hl] at ha; exact ha

/-- The integrals for the two choices of a block without other points: `b - a` and `-a`, summed over
the lines. -/
theorem blockCoeff_of_closed {d : ℝ} {t : Times} {S : Finset Photon} {v B : PhotonWord}
    (hL : WardIdentityUpTo N) (hd : d ∈ dimBand) (ht : t ∈ orth Photon) (hv : IsClosedCovered v)
    (hcore : HasShortCores N S v) (hB : B ∈ hardBlocks S v) (hbig : B.length ≠ 1)
    (hl : loosePoints S B = []) (a : Bool) :
    blockCoeff d t S B a = if a then -lineTotal (hardNumbers d t).a (hardCore S B) else
      lineTotal (hardNumbers d t).b (hardCore S B) -
        lineTotal (hardNumbers d t).a (hardCore S B) := by
  have hc := isHardWord_hardCore hv hB hbig
  have hnp : .external ∉ B := by
    intro hp
    have hpl : .external ∈ loosePoints S B := by simp [loosePoints, hp, IsHardPoint]
    simp [hl] at hpl
  have hs := hcore B hB (List.count_eq_zero_of_not_mem hnp)
  rw [hardCore_eq_self hl] at hc hs ⊢
  obtain ⟨hA, hB⟩ := integrableOn_coeffSums hL hd ht hc hs
  cases a
  · simp only [blockCoeff, chosenBlock, hbig, ite_false, hl, Bool.false_eq_true, zero_add]
    rw [integral_sub hB hA, integral_vectorCoeffSum hL hd ht hc hs, integral_scalarCoeffSum hL hd ht
        hc hs]
  · simp only [blockCoeff, chosenBlock, hbig, ite_false, hl, ite_true, zero_add]
    rw [integral_neg, integral_vectorCoeffSum hL hd ht hc hs]

/-- The integral for a block with one other point is the coefficient in `replaceHardBlock`. -/
theorem blockCoeff_of_one_loose {d : ℝ} {t : Times} {S : Finset Photon} {v B : PhotonWord}
    {x : Point 4} (hL : WardIdentityUpTo N) (hd : d ∈ dimBand) (ht : t ∈ orth Photon)
    (hv : IsClosedCovered v) (hcore : HasShortCores N S v) (hB : B ∈ hardBlocks S v)
    (hbig : B.length ≠ 1) (hl : loosePoints S B = [x]) (a : Bool) :
    blockCoeff d t S B a = (chosenReplacement (hardNumbers d t) S B a).1 := by
  obtain ⟨he, hw⟩ := eq_insertPoint_of_loosePoints hv hB hbig hl
  have hg : lineCount B = lineCount (hardCore S B) + 1 := (congrArg lineCount hw).trans
      (lineCount_insertPoint _ _ he)
  simp only [blockCoeff, chosenBlock, hbig, ite_false, hl, zero_add, integral_onePointCoeff he hg]
  cases x with
  | unit => simp [chosenReplacement, hbig, hl]
  | external => simp [chosenReplacement, hbig, hl]
  | photon i =>
    have hnp : .external ∉ B := by
      intro hp
      have hpl : .external ∈ loosePoints S B := by simp [loosePoints, hp, IsHardPoint]
      simp [hl] at hpl
    simpa [chosenReplacement, hbig, hl] using
      (hL _ (isHardWord_hardCore hv hB hbig) (hcore B hB (List.count_eq_zero_of_not_mem hnp)) d hd t
          ht _ he).2.2.2.2
  | transfer =>
    have hnp : .external ∉ B := by
      intro hp
      have hpl : .external ∈ loosePoints S B := by simp [loosePoints, hp, IsHardPoint]
      simp [hl] at hpl
    simpa [chosenReplacement, hbig, hl] using
      (hL _ (isHardWord_hardCore hv hB hbig) (hcore B hB (List.count_eq_zero_of_not_mem hnp)) d hd t
          ht _ he).2.2.2.2

/-- A block with one point has the coefficient one. -/
theorem blockCoeff_of_length_one (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) (a : Bool)
    (hB : B.length = 1) : blockCoeff d t S B a = 1 := by
  rw [blockCoeff, integral_orth_of_no_lines _ (by simp [lineCount, hB])]
  simp [chosenBlock, hB]

/-- The lengths of the lines of a word as the lengths in each block and the lengths between the
blocks. -/
def splitLines {bs : List PhotonWord} {n : ℕ} (hb : ∀ B ∈ bs, B ≠ [])
    (hn : lineCount bs.flatten = n) :
    (Fin n → ℝ) ≃ᵐ ((i : Fin bs.length) → Fin (lineCount bs[i.val]) → ℝ) × (BoundaryLines bs → ℝ) :=
  let e := (lineOfBlocksEquiv hb).trans (finCongr hn)
  (((MeasurableEquiv.piCongrLeft (fun _ : AllLines bs => ℝ) e.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : AllLines bs => ℝ))).trans
      ((MeasurableEquiv.piCurry (fun (i : Fin bs.length) (_ : Fin (lineCount bs[i.val])) =>
          ℝ)).prodCongr
        (MeasurableEquiv.refl (BoundaryLines bs → ℝ))))

/-- This splitting preserves the measure on the positive lengths. -/
theorem measurePreserving_splitLines {bs : List PhotonWord} {n : ℕ} (hb : ∀ B ∈ bs, B ≠ [])
    (hn : lineCount bs.flatten = n) :
    MeasurePreserving (splitLines hb hn) ((volume : Measure (Fin n → ℝ)).restrict (orth (Fin n)))
      ((Measure.pi fun i : Fin bs.length => (volume : Measure (Fin (lineCount bs[i.val]) →
          ℝ)).restrict
        (orth (Fin (lineCount bs[i.val])))).prod ((volume : Measure (BoundaryLines bs → ℝ)).restrict
          (orth (BoundaryLines bs)))) :=
  (measurePreserving_orth_piCurry.prod (MeasurePreserving.id _)).comp
      (measurePreserving_orth_sum.comp (measurePreserving_orth_piCongrLeft _))

/-- The lengths in a block are the lengths of the lines from the first point of the block on. -/
theorem splitLines_block {bs : List PhotonWord} {n : ℕ} (hb : ∀ B ∈ bs, B ≠ [])
    (hn : lineCount bs.flatten = n) (s : Fin n → ℝ) (i : Fin bs.length)
    (e : Fin (lineCount bs[i.val])) :
    (splitLines hb hn s).1 i e = extendLengths s (blockStart bs i + e.val) := by
  let j := ((lineOfBlocksEquiv hb).trans (finCongr hn)) (.inl ⟨i, e⟩)
  have hj : j.val = blockStart bs i + e.val := rfl
  have hs : (splitLines hb hn s).1 i e = s j := by
    simp [splitLines, MeasurableEquiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Sigma.curry, j]
  rw [hs, ← hj, extendLengths_fin]

/-- The length between two blocks is the length of the line before the first point of the second
block. -/
theorem splitLines_boundary {bs : List PhotonWord} {n : ℕ} (hb : ∀ B ∈ bs, B ≠ [])
    (hn : lineCount bs.flatten = n) (s : Fin n → ℝ) (i : BoundaryLines bs) :
    (splitLines hb hn s).2 i = extendLengths s (blockStart bs (i.val + 1) - 1) := by
  let j := ((lineOfBlocksEquiv hb).trans (finCongr hn)) (.inr i)
  let k : Fin bs.length := ⟨i.val, by have := i.isLt; omega⟩
  have hj : j.val = blockStart bs (i.val + 1) - 1 := by
    have hk := blockStart_succ bs k
    have hz := List.length_pos_iff.mpr (hb bs[k.val] (List.getElem_mem _))
    change blockStart bs k + lineCount bs[k.val] = _
    change blockStart bs (i.val + 1) = blockStart bs k + bs[k.val].length at hk
    unfold lineCount
    omega
  have hs : (splitLines hb hn s).2 i = s j := by
    simp [splitLines, MeasurableEquiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, j]
  rw [hs, ← hj, extendLengths_fin]

/-- **The integral of the limit for a word with several blocks**: the sum over all choices of the
integrals of the coefficients times the value of the parts. -/
theorem integral_limitIntegrand_eq_choices (hL : WardIdentityUpTo N) {d : ℝ} (hd : d ∈ dimBand)
    {t : Times} (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hc : HasShortCores N S v) (hm : (hardBlocks S v).length ≠ 1) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v) : let bs := hardBlocks S v
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
      ((selections bs.length (fun i => blockChoices S bs[i.val])).map fun a =>
        (∏ i : Fin bs.length, blockCoeff d t S bs[i.val] (a i)) *
          partsIntegral d t F pr ki (chosenParts d t S bs a)).sum := by
  let bs := hardBlocks S v
  let ls := selections bs.length (fun i => blockChoices S bs[i.val])
  let X := fun i : Fin bs.length => Fin (lineCount bs[i.val]) → ℝ
  let Y := BoundaryLines bs → ℝ
  let μ := fun i : Fin bs.length => (volume : Measure (X i)).restrict
      (orth (Fin (lineCount bs[i.val])))
  let ν : Measure Y := volume.restrict (orth (BoundaryLines bs))
  have hv' : bs.flatten = v := flatten_hardBlocks S v
  have hbs : ∀ B ∈ bs, B ≠ [] := fun B hB => ne_nil_of_mem_hardBlocks hv hB
  let E := splitLines hbs (congrArg lineCount hv')
  have hE : MeasurePreserving E (volume.restrict (orth (Fin (lineCount v)))) ((Measure.pi μ).prod
      ν) :=
    measurePreserving_splitLines hbs (congrArg lineCount hv')
  let f := fun (a : Fin bs.length → Bool) (i : Fin bs.length) (u : X i) =>
    (chosenBlock d t S bs[i.val] 0 (a i)).coeff (extendLengths u)
  let g := fun (a : Fin bs.length → Bool) (r : Y) =>
    signedIntegrand d t F pr ki (chosenParts d t S bs a).flatten (paddedLength (chosenParts d t S bs
        a)
      (fun i => r ⟨i.val, by simpa [BoundaryLines, chosenParts] using i.isLt⟩))
  have hraw (a : Fin bs.length → Bool) (ha : a ∈ ls) := forall₂_chosenParts hv d t ha
  have hg : ∀ a ∈ ls, Integrable (g a) ν := by
    intro a ha
    obtain ⟨hCs, hn⟩ := hraw a ha
    have hi := integrableOn_signedIntegrand (F := F) (pr := pr) (ki := ki) hd ht hn
      (isClosedCovered_slowParts hv hm hCs)
    let e : BoundaryLines (chosenParts d t S bs a) ≃ BoundaryLines bs :=
        finCongr (by simp [chosenParts])
    exact ((measurePreserving_orth_piCongrLeft e.symm).integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)).mpr hi
  have hgi (a : Fin bs.length → Bool) (ha : a ∈ ls) :
      (∫ r, g a r ∂ν) = partsIntegral d t F pr ki (chosenParts d t S bs a) := by
    rw [partsIntegral_of_ne_nil d t F pr ki (hraw a ha).2]
    let e : BoundaryLines (chosenParts d t S bs a) ≃ BoundaryLines bs :=
        finCongr (by simp [chosenParts])
    exact (measurePreserving_orth_piCongrLeft e.symm).integral_comp' (fun u => signedIntegrand d t F
        pr ki
      (chosenParts d t S bs a).flatten (paddedLength (chosenParts d t S bs a) u))
  change _ = (ls.map fun a => _).sum
  calc
    _ = ∫ s in orth (Fin (lineCount v)), (ls.map fun a => (∏ i, f a i ((E s).1 i)) *
        g a (E s).2).sum := by
      apply setIntegral_congr_fun measurableSet_orth
      intro s hs
      dsimp only
      have he := limitIntegrand_eq_sum S v hv d hd t ht F pr ki hF (extendLengths s)
          (extendLengths_nonneg hs)
      simp only [extendLengths_fin, limitTerms_eq_map_choices, List.map_map, Function.comp_def]
          at he
      rw [he]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      change (chosenTerm d t S 0 bs a).coeff (extendLengths s) * _ = _
      have hz (j : ℕ) : (chosenTerm d t S 0 bs a).lengths (extendLengths s) j =
          paddedLength (chosenParts d t S bs a) (fun i => (E s).2 ⟨i.val,
              by simpa [BoundaryLines, chosenParts] using i.isLt⟩) j := by
        rw [lengths_eq_getD, lineSource_chosenTerm]
        simp [paddedLength, E, splitLines_boundary]
        have hlen : bs.length - 1 = (chosenParts d t S bs a).length - 1 := by simp [chosenParts]
        rw [List.ofFn_congr hlen (fun (i : BoundaryLines bs) => extendLengths s (blockStart bs
            (i.val + 1) - 1))]
        rfl
      have hh : (chosenTerm d t S 0 bs a).coeff (extendLengths s) = ∏ i, f a i ((E s).1 i) := by
        rw [coeff_chosenTerm]
        apply Finset.prod_congr rfl
        intro i _
        simp only [Nat.zero_add, f]
        apply coeff_chosenBlock_congr hv (List.getElem_mem i.isLt)
        intro e he
        have hh := splitLines_block hbs (congrArg lineCount hv') s i ⟨e, he⟩
        exact hh.symm.trans (extendLengths_fin ((E s).1 i) ⟨e, he⟩).symm
      rw [limitIntegrand_empty, hh]
      congr 1
      change signedIntegrand d t F pr ki (chosenTerm d t S 0 bs a).word
        ((chosenTerm d t S 0 bs a).lengths (extendLengths s)) = g a (E s).2
      rw [word_chosenTerm, (funext hz)]
      rfl
    _ = ∫ z, (ls.map fun a => (∏ i, f a i (z.1 i)) * g a z.2).sum ∂(Measure.pi μ).prod ν :=
      hE.integral_comp' (fun z => (ls.map fun a => (∏ i, f a i (z.1 i)) * g a z.2).sum)
    _ = (ls.map fun a => (∏ i, ∫ x, f a i x ∂μ i) * ∫ y, g a y ∂ν).sum := by
      apply integral_prod_mul_list_sum μ ν ls (fun i => Point.external ∈ bs[i.val]) f g (f (fun _ =>
          false))
      · intro a ha i hi
        simp only [f, choice_eq_false_of_external hi (mem_of_mem_selections ha i)]
      · intro a _ i hi
        exact integrableOn_coeff_chosenBlock hL hd ht hv hc (List.getElem_mem i.isLt) hi
      · exact hg
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      rw [hgi a ha]
      rfl

/-- The measure on a positive length. -/
abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)
/-- The measure on the positive lengths of `n` lines. -/
abbrev lengthMeasure (n : ℕ) : Measure (Fin n → ℝ) := volume.restrict (orth (Fin n))

/-- The first `a` and the last `b` of `a + b` lengths. -/
def splitFin (a b : ℕ) : (Fin (a + b) → ℝ) ≃ᵐ (Fin a → ℝ) × (Fin b → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))

/-- This splitting preserves the measure on the positive lengths. -/
theorem measurePreserving_splitFin (a b : ℕ) :
    MeasurePreserving (splitFin a b) (lengthMeasure (a + b)) ((lengthMeasure a).prod (lengthMeasure
        b)) :=
  measurePreserving_orth_sum.comp (measurePreserving_orth_piCongrLeft finSumFinEquiv.symm)

/-- The list of all lengths consists of the lists of the two parts. -/
theorem ofFn_splitFin {a b : ℕ} (x : Fin (a + b) → ℝ) :
    List.ofFn x = List.ofFn (splitFin a b x).1 ++ List.ofFn (splitFin a b x).2 := by
  rw [List.ofFn_add]
  simp [splitFin, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- The `k` lengths in the middle, and the lengths before and after them. -/
def splitMiddle (a k b : ℕ) :
    (Fin (a + k + b) → ℝ) ≃ᵐ ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin k → ℝ) :=
  let swap := (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl (Fin a → ℝ)).prodCongr (MeasurableEquiv.prodComm :
      (Fin k → ℝ) × (Fin b → ℝ) ≃ᵐ (Fin b → ℝ) × (Fin k → ℝ)))).trans MeasurableEquiv.prodAssoc.symm
  ((splitFin (a + k) b).trans ((splitFin a k).prodCongr (MeasurableEquiv.refl (Fin b → ℝ)))).trans
      swap

/-- This splitting preserves the measure on the positive lengths. -/
theorem measurePreserving_splitMiddle (a k b : ℕ) :
    MeasurePreserving (splitMiddle a k b) (lengthMeasure (a + k + b))
      (((lengthMeasure a).prod (lengthMeasure b)).prod (lengthMeasure k)) := by
  let A := lengthMeasure a
  let K := lengthMeasure k
  let B := lengthMeasure b
  exact (((measurePreserving_prodAssoc A B K).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id A).prod (Measure.measurePreserving_swap (μ := K) (ν := B))).comp
      (measurePreserving_prodAssoc A K B))).comp
    (((measurePreserving_splitFin a k).prod (MeasurePreserving.id B)).comp
        (measurePreserving_splitFin (a + k) b))

/-- The list of all lengths consists of the lists of the three parts. -/
theorem ofFn_splitMiddle {a k b : ℕ} (x : Fin (a + k + b) → ℝ) :
    List.ofFn x = List.ofFn (splitMiddle a k b x).1.1 ++ List.ofFn (splitMiddle a k b x).2 ++
      List.ofFn (splitMiddle a k b x).1.2 := by
  rw [ofFn_splitFin x, ofFn_splitFin (splitFin (a + k) b x).1]
  rfl

/-- The entries of a list as lengths, continued by zero. -/
abbrev listLengths (s : List ℝ) : ℕ → ℝ := fun e => s.getD e 0

/-- A new line of length zero is an entry zero in the list. -/
theorem insertZeroLine_listLengths (l r : List ℝ) :
    insertZeroLine l.length (listLengths (l ++ r)) = listLengths (l ++ 0 :: r) := by
  funext i
  by_cases h : i < l.length
  · rw [insertZeroLine, ite_eq_left h]
    exact (List.getD_append _ _ _ _ h).trans (List.getD_append _ _ _ _ h).symm
  · simp only [insertZeroLine, h, ite_false, listLengths]
    have hle : l.length ≤ i := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ hle]
    by_cases he : i = l.length
    · simp [he]
    · have hk : i - l.length = (i - 1 - l.length) + 1 := by omega
      rw [ite_eq_right he, List.getD_append_right _ _ _ _ (by omega), hk, List.getD_cons_succ]

/-- A new length of a line is a new entry in the list. -/
theorem update_listLengths (l r : List ℝ) (x y : ℝ) :
    Function.update (listLengths (l ++ x :: r)) l.length y = listLengths (l ++ y :: r) := by
  funext i
  by_cases h : i < l.length
  · rw [Function.update_of_ne (by omega)]
    exact (List.getD_append _ _ _ _ h).trans (List.getD_append _ _ _ _ h).symm
  · have hle : l.length ≤ i := Nat.le_of_not_lt h
    by_cases he : i = l.length
    · subst i
      rw [Function.update_self]
      change y = (l ++ y :: r).getD l.length 0
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    · rw [Function.update_of_ne he]
      change (l ++ x :: r).getD i 0 = (l ++ y :: r).getD i 0
      rw [List.getD_append_right _ _ _ _ hle, List.getD_append_right _ _ _ _ hle]
      cases hn : i - l.length with
      | zero => omega
      | succ n => rfl

/-- An integral over all lengths is an integral over one length in the middle and one over the
others. -/
theorem integral_one_middle_line {a b n : ℕ} (hn : n = a + 1 + b) (f : List ℝ → ℝ)
    (hf : Integrable (fun u : Fin n → ℝ => f (List.ofFn u)) (lengthMeasure n)) :
    let ν := (lengthMeasure a).prod (lengthMeasure b)
    let g := fun (z : ((Fin a → ℝ) × (Fin b → ℝ)) × ℝ) => f (List.ofFn z.1.1 ++ [z.2] ++
        List.ofFn z.1.2)
    Integrable g (ν.prod positiveMeasure) ∧
      (∫ u : Fin n → ℝ, f (List.ofFn u) ∂lengthMeasure n) = ∫ z, g z ∂ν.prod positiveMeasure := by
  subst n
  let E := (splitMiddle a 1 b).trans ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique
      (Fin 1) ℝ))
  have he : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) (lengthMeasure 1)
      positiveMeasure := by
    simp only [lengthMeasure, orth, volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_funUnique positiveMeasure (Fin 1)
  have hE : MeasurePreserving E (lengthMeasure (a + 1 + b))
      (((lengthMeasure a).prod (lengthMeasure b)).prod positiveMeasure) :=
    ((MeasurePreserving.id ((lengthMeasure a).prod (lengthMeasure b))).prod he).comp
    (measurePreserving_splitMiddle a 1 b)
  let g := fun (z : ((Fin a → ℝ) × (Fin b → ℝ)) × ℝ) => f (List.ofFn z.1.1 ++ [z.2] ++
      List.ofFn z.1.2)
  have hh : g ∘ E = (fun u => f (List.ofFn u)) := by
    funext u
    change f (List.ofFn (splitMiddle a 1 b u).1.1 ++ [((splitMiddle a 1 b) u).2 0] ++
      List.ofFn (splitMiddle a 1 b u).1.2) = f (List.ofFn u)
    rw [ofFn_splitMiddle u, List.ofFn_succ]
    rfl
  change Integrable g _ ∧ _
  exact ⟨hE.integrable_comp_emb E.measurableEmbedding |>.mp (hh.symm ▸ hf),
    (congrArg (integral (lengthMeasure (a + 1 + b))) hh.symm).trans (hE.integral_comp' g)⟩

/-- An integral over all lengths is an integral over two lengths in the middle and one over the
others. -/
theorem integral_two_middle_lines {a b n : ℕ} (hn : n = a + 2 + b) (f : List ℝ → ℝ)
    (hf : Integrable (fun u : Fin n → ℝ => f (List.ofFn u)) (lengthMeasure n)) :
    let ν := (lengthMeasure a).prod (lengthMeasure b)
    let g := fun (z : ((Fin a → ℝ) × (Fin b → ℝ)) × (ℝ × ℝ)) =>
      f (List.ofFn z.1.1 ++ [z.2.1, z.2.2] ++ List.ofFn z.1.2)
    Integrable g (ν.prod (positiveMeasure.prod positiveMeasure)) ∧
      (∫ u : Fin n → ℝ, f (List.ofFn u) ∂lengthMeasure n) =
        ∫ z, g z ∂ν.prod (positiveMeasure.prod positiveMeasure) := by
  subst n
  let C : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let E := (splitMiddle a 2 b).trans ((MeasurableEquiv.refl _).prodCongr C)
  have he : MeasurePreserving C (lengthMeasure 2)
      (positiveMeasure.prod positiveMeasure) := by
    simp only [lengthMeasure, orth, volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_piFinTwo (fun _ : Fin 2 => positiveMeasure)
  have hE : MeasurePreserving E (lengthMeasure (a + 2 + b))
      (((lengthMeasure a).prod (lengthMeasure b)).prod (positiveMeasure.prod positiveMeasure)) :=
    ((MeasurePreserving.id ((lengthMeasure a).prod (lengthMeasure b))).prod he).comp
    (measurePreserving_splitMiddle a 2 b)
  let g := fun (z : ((Fin a → ℝ) × (Fin b → ℝ)) × (ℝ × ℝ)) =>
    f (List.ofFn z.1.1 ++ [z.2.1, z.2.2] ++ List.ofFn z.1.2)
  have hh : g ∘ E = (fun u => f (List.ofFn u)) := by
    funext u
    change f (List.ofFn (splitMiddle a 2 b u).1.1 ++ [((splitMiddle a 2 b) u).2 0,
      ((splitMiddle a 2 b) u).2 1] ++ List.ofFn (splitMiddle a 2 b u).1.2) = f (List.ofFn u)
    rw [ofFn_splitMiddle u, List.ofFn_succ, List.ofFn_succ]
    rfl
  change Integrable g _ ∧ _
  exact ⟨hE.integrable_comp_emb E.measurableEmbedding |>.mp (hh.symm ▸ hf),
    (congrArg (integral (lengthMeasure (a + 2 + b))) hh.symm).trans (hE.integral_comp' g)⟩

/-- The entries for a concatenation around one of its members. -/
theorem padLengths_between {α : Type} (z : α) {p q : List PhotonWord} (hp : p ≠ []) (hq : q ≠ [])
    {l r : List α} (hl : l.length = p.length - 1) (C : PhotonWord) (x y : α) :
    padLengths z (p ++ [C] ++ q) (l ++ x :: y :: r) =
      padLengths z p l ++ x :: (List.replicate (lineCount C) z ++ y :: padLengths z q r) := by
  rw [List.append_assoc, padLengths_append z hp (by simp) hl,
    show y :: r = [] ++ y :: r from rfl,
    padLengths_append z (p := [C]) (q := q) (by simp) hq (by simp)]
  rfl

/-- If the entries are not negative, all lengths are not negative. -/
theorem listLengths_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : ∀ e, 0 ≤ listLengths l e := by
  intro e
  by_cases he : e < l.length
  · rw [listLengths, List.getD_eq_getElem _ _ he]
    exact h _ (List.getElem_mem _)
  · simp [listLengths, Nat.le_of_not_lt he]

/-- A second line of length zero in the middle of a list. -/
theorem insertZeroLine_middle (l r : List ℝ) :
    insertZeroLine (l.length + 1) (listLengths (l ++ 0 :: r)) = listLengths (l ++ [0, 0] ++ r) := by
  have h := insertZeroLine_listLengths (l ++ [0]) r
  rw [List.length_append, List.length_singleton, List.append_assoc, List.append_assoc] at h
  simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using h

/-- The lengths in `integral_zero_line` as entries of lists. -/
theorem update_middle_lengths (l r : List ℝ) (x y : ℝ) :
    Function.update (listLengths (l ++ 0 :: r)) l.length x = listLengths (l ++ x :: r) ∧
    Function.update (Function.update (insertZeroLine (l.length + 1) (listLengths (l ++ 0 :: r)))
        l.length x)
      (l.length + 1) y = listLengths (l ++ [x, y] ++ r) ∧
    Function.update (Function.update (insertZeroLine (l.length + 1) (insertZeroLine (l.length + 1)
        (listLengths (l ++ 0 :: r))))
      l.length x) (l.length + 2) y = listLengths (l ++ [x, 0, y] ++ r) := by
  refine ⟨update_listLengths l r 0 x, ?_, ?_⟩
  · rw [insertZeroLine_middle]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [update_listLengths l (0 :: r) 0 x]
    simpa [List.append_assoc] using update_listLengths (l ++ [x]) r 0 y
  · rw [insertZeroLine_middle]
    have h : insertZeroLine (l.length + 1) (listLengths (l ++ [0, 0] ++ r)) = listLengths (l ++
        [0, 0, 0] ++ r) := by
      have hh := insertZeroLine_listLengths (l ++ [0]) (0 :: r)
      rw [List.length_append, List.length_singleton, List.append_assoc, List.append_assoc] at hh
      simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using
          hh
    rw [h]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [update_listLengths l (0 :: 0 :: r) 0 x]
    simpa [List.append_assoc, Nat.add_assoc] using update_listLengths (l ++ [x, 0]) r 0 y

/-- The relation `integral_zero_line` with the signs, for two unit points between two parts of a
word. -/
theorem integral_signedIntegrand_zero_line {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {F : List (Factor ℝ)} {pr ki : Letter ℝ} {P Q : PhotonWord} (hp : P ≠ [])
    (hq : Q ≠ []) (hv : IsClosedCovered (P ++ Q)) (hF : HasClosedIndices F pr ki (P ++ Q))
    (l r : List ℝ) (hl : l.length = lineCount P) (hn : ∀ x ∈ l ++ 0 :: r, 0 ≤ x) :
    -(∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        signedIntegrand d t F pr ki (P ++ .unit :: .unit :: Q) (listLengths (l ++ [x, 0, y] ++ r)))
            =
      2 * (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        signedIntegrand d t F pr ki (P ++ .unit :: Q) (listLengths (l ++ [x, y] ++ r))) +
      ∫ x in Ioi (0 : ℝ), signedIntegrand d t F pr ki (P ++ Q) (listLengths (l ++ x :: r)) := by
  have hp' := List.length_pos_iff.mpr hp
  have hq' := List.length_pos_iff.mpr hq
  have hi : l.length < lineCount (P ++ Q) := by simp only [hl, lineCount, List.length_append]; omega
  have hpos : l.length + 1 = P.length := by unfold lineCount at hl; omega
  have h1 : insertPoint .unit (P ++ Q) l.length = P ++ .unit :: Q := by
    rw [insertPoint, hpos, insertIdx_length_append]
  have h2 : insertPoint .unit (insertPoint .unit (P ++ Q) l.length) l.length = P ++
      .unit :: .unit :: Q := by
    rw [h1, insertPoint, hpos, insertIdx_length_append]
  have h2' : insertPoint .unit (P ++ .unit :: Q) l.length = P ++ .unit :: .unit :: Q := h1 ▸ h2
  have hUpdate₀ (x : ℝ) : Function.update (listLengths (l ++ 0 :: r)) l.length x =
      listLengths (l ++ x :: r) := (update_middle_lengths l r x 0).1
  have hUpdate₁ (x y : ℝ) : Function.update
      (Function.update (insertZeroLine (l.length + 1) (listLengths (l ++ 0 :: r))) (l.length + 1) y)
      l.length x = listLengths (l ++ [x, y] ++ r) := by
    rw [← Function.update_comm (show l.length ≠ l.length + 1 by omega)]
    exact (update_middle_lengths l r x y).2.1
  have hUpdate₂ (x y : ℝ) : Function.update
      (Function.update (insertZeroLine (l.length + 1) (insertZeroLine (l.length + 1)
          (listLengths (l ++ 0 :: r))))
        (l.length + 2) y) l.length x = listLengths (l ++ [x, 0, y] ++ r) := by
    rw [← Function.update_comm (show l.length ≠ l.length + 2 by omega)]
    exact (update_middle_lengths l r x y).2.2
  have hj := integral_zero_line (P ++ Q) hv d hd t ht F pr ki hF _ (listLengths_nonneg hn) l.length
      hi
  simp only [h1, h2', hUpdate₀, hUpdate₁, hUpdate₂] at hj
  have hphot1 : photonsOf (P ++ .unit :: Q) = photonsOf (P ++ Q) := by ext i; simp [photonsOf]
  have hphot2 : photonsOf (P ++ .unit :: .unit :: Q) =
      photonsOf (P ++ Q) := by ext i; simp [photonsOf]
  have hg1 := (congrArg lineCount h1).symm.trans (lineCount_insertPoint _ _ hi)
  have hg2 := (congrArg lineCount h2).symm.trans (lineCount_insertPoint _ _
      (by rw [h1, hg1]; omega))
  simp only [h1, hg1] at hg2
  simp only [signedIntegrand, timeProduct, hphot1, hphot2, hg1, hg2, pow_succ, integral_const_mul,
      hj]
  ring

/-- The entries after the filling by zeros are not negative. -/
theorem nonneg_of_mem_padLengths {cs : List PhotonWord} {u : BoundaryLines cs → ℝ}
    (hu : u ∈ orth (BoundaryLines cs)) {x : ℝ} (hx : x ∈ padLengths 0 cs (List.ofFn u)) :
    0 ≤ x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  simpa only [paddedLength, List.getD_eq_getElem _ _ hj] using paddedLength_nonneg cs hu j

/-- **Two unit points between other parts**: minus the value is twice the value with one unit point
plus the value without it. -/
theorem partsIntegral_two_units {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} {p q : List PhotonWord} (hp : p ≠ []) (hq : q ≠ [])
    (hnp : ∀ C ∈ p, C ≠ []) (hnq : ∀ C ∈ q, C ≠ [])
    (hv₀ : IsClosedCovered (p ++ q).flatten) (hf₀ : HasClosedIndices F pr ki (p ++ q).flatten)
    (hv₁ : IsClosedCovered (p ++ [[(Point.unit : Point 4)]] ++ q).flatten)
    (hv₂ : IsClosedCovered (p ++ [[(Point.unit : Point 4), .unit]] ++ q).flatten) :
    -partsIntegral d t F pr ki (p ++ [[.unit, .unit]] ++ q) =
      2 * partsIntegral d t F pr ki (p ++ [[.unit]] ++ q) + partsIntegral d t F pr ki (p ++ q) := by
  let c₀ := p ++ q
  let c₁ := p ++ [[.unit]] ++ q
  let c₂ := p ++ [[.unit, .unit]] ++ q
  let a := p.length - 1
  let b := q.length - 1
  let Z := (Fin a → ℝ) × (Fin b → ℝ)
  let ν : Measure Z := (lengthMeasure a).prod (lengthMeasure b)
  have hplen := List.length_pos_iff.mpr hp
  have hqlen := List.length_pos_iff.mpr hq
  have hdim₀ : c₀.length - 1 = a + 1 + b := by simp [c₀, a, b]; omega
  have hdim₁ : c₁.length - 1 = a + 2 + b := by simp [c₁, a, b]; omega
  have hdim₂ : c₂.length - 1 = a + 2 + b := by simp [c₂, a, b]; omega
  have hn₀ : ∀ C ∈ c₀, C ≠ [] := by
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hnp C h
    · exact hnq C h
  have hn₁ : ∀ C ∈ c₁, C ≠ [] := by
    intro C hC
    simp only [c₁, List.mem_append, List.mem_singleton] at hC
    rcases hC with (h | rfl) | h
    · exact hnp C h
    · simp
    · exact hnq C h
  have hn₂ : ∀ C ∈ c₂, C ≠ [] := by
    intro C hC
    simp only [c₂, List.mem_append, List.mem_singleton] at hC
    rcases hC with (h | rfl) | h
    · exact hnp C h
    · simp
    · exact hnq C h
  let f := fun cs (r : List ℝ) => signedIntegrand d t F pr ki cs.flatten
      (listLengths (padLengths 0 cs r))
  let L := fun z : Z => padLengths 0 p (List.ofFn z.1)
  let R := fun z : Z => padLengths 0 q (List.ofFn z.2)
  let g₀ := fun z : Z × ℝ => signedIntegrand d t F pr ki (p.flatten ++ q.flatten)
    (listLengths (L z.1 ++ z.2 :: R z.1))
  let g₁ := fun z : Z × (ℝ × ℝ) => signedIntegrand d t F pr ki (p.flatten ++ .unit :: q.flatten)
    (listLengths (L z.1 ++ [z.2.1, z.2.2] ++ R z.1))
  let g₂ := fun z : Z × (ℝ × ℝ) => signedIntegrand d t F pr ki (p.flatten ++ .unit :: .unit ::
      q.flatten)
    (listLengths (L z.1 ++ [z.2.1, 0, z.2.2] ++ R z.1))
  have hlen (z : Z) : (List.ofFn z.1).length = p.length - 1 := by simp [a]
  have h₀ (z : Z × ℝ) : f c₀ (List.ofFn z.1.1 ++ [z.2] ++ List.ofFn z.1.2) = g₀ z := by
    have h := padLengths_append 0 hp hq (s := List.ofFn z.1.2) (hlen z.1) z.2
    simp only [f, c₀, g₀, List.flatten_append, List.append_assoc, List.singleton_append,
      h, L, R]
  have h₁ (z : Z × (ℝ × ℝ)) : f c₁ (List.ofFn z.1.1 ++ [z.2.1, z.2.2] ++ List.ofFn z.1.2) =
      g₁ z := by
    have h := padLengths_between 0 hp hq (r := List.ofFn z.1.2) (hlen z.1) [.unit] z.2.1 z.2.2
    simp only [List.append_assoc, List.singleton_append] at h
    simp only [f, c₁, g₁, List.flatten_append, List.flatten_cons, List.nil_append,
      List.cons_append, List.append_assoc, h, lineCount, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, List.replicate_zero, L, R]
  have h₂ (z : Z × (ℝ × ℝ)) : f c₂ (List.ofFn z.1.1 ++ [z.2.1, z.2.2] ++ List.ofFn z.1.2) =
      g₂ z := by
    have h := padLengths_between 0 hp hq (r := List.ofFn z.1.2) (hlen z.1) [.unit, .unit] z.2.1
        z.2.2
    simp only [List.append_assoc, List.singleton_append] at h
    simp only [f, c₂, g₂, List.flatten_append, List.flatten_cons, List.nil_append,
      List.cons_append, List.append_assoc, h, lineCount,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.replicate_succ,
      List.replicate_zero, L, R]
  obtain ⟨hi₀, he₀⟩ := integral_one_middle_line hdim₀ (f c₀) (integrableOn_signedIntegrand hd ht hn₀
      hv₀)
  obtain ⟨hi₁, he₁⟩ := integral_two_middle_lines hdim₁ (f c₁) (integrableOn_signedIntegrand hd ht
      hn₁ hv₁)
  obtain ⟨hi₂, he₂⟩ := integral_two_middle_lines hdim₂ (f c₂) (integrableOn_signedIntegrand hd ht
      hn₂ hv₂)
  simp only [h₀, h₁, h₂] at hi₀ hi₁ hi₂ he₀ he₁ he₂
  have houter : ∀ᵐ z ∂ν, z.1 ∈ orth (Fin a) ∧ z.2 ∈ orth (Fin b) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_orth.prod measurableSet_orth)).mpr
    filter_upwards [ae_restrict_mem measurableSet_orth] with u hu
    filter_upwards [ae_restrict_mem measurableSet_orth] with w hw
    exact ⟨hu, hw⟩
  have hpoint : ∀ᵐ z ∂ν,
      -(∫ xy, g₂ (z, xy) ∂positiveMeasure.prod positiveMeasure) =
        2 * (∫ xy, g₁ (z, xy) ∂positiveMeasure.prod positiveMeasure) + ∫ x,
            g₀ (z, x) ∂positiveMeasure := by
    filter_upwards [houter, hi₁.prod_right_ae, hi₂.prod_right_ae] with z hz hz₁ hz₂
    rw [integral_prod _ hz₁, integral_prod _ hz₂]
    have hleft : p.flatten ≠ [] := by
      obtain ⟨C, hC⟩ := List.length_pos_iff_exists_mem.mp hplen
      exact List.flatten_ne_nil_iff.mpr ⟨C, hC, hnp C hC⟩
    have hright : q.flatten ≠ [] := by
      obtain ⟨C, hC⟩ := List.length_pos_iff_exists_mem.mp hqlen
      exact List.flatten_ne_nil_iff.mpr ⟨C, hC, hnq C hC⟩
    have hnn : ∀ x ∈ L z ++ 0 :: R z, 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact nonneg_of_mem_padLengths hz.1 hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact nonneg_of_mem_padLengths hz.2 hx
    exact integral_signedIntegrand_zero_line hd ht hleft hright
        (by simpa only [List.flatten_append] using hv₀)
      (by simpa only [List.flatten_append] using hf₀) (L z) (R z) (length_padLengths 0 p _ hnp) hnn
  change -partsIntegral d t F pr ki c₂ = 2 * partsIntegral d t F pr ki c₁ + partsIntegral d t F pr
      ki c₀
  rw [partsIntegral_of_ne_nil d t F pr ki hn₀, partsIntegral_of_ne_nil d t F pr ki hn₁,
    partsIntegral_of_ne_nil d t F pr ki hn₂]
  change -(∫ u, f c₂ (List.ofFn u) ∂lengthMeasure (c₂.length - 1)) =
    2 * (∫ u, f c₁ (List.ofFn u) ∂lengthMeasure (c₁.length - 1)) +
      ∫ u, f c₀ (List.ofFn u) ∂lengthMeasure (c₀.length - 1)
  rw [he₀, he₁, he₂, integral_prod _ hi₀, integral_prod _ hi₁, integral_prod _ hi₂,
    ← integral_neg, ← integral_const_mul, ← integral_add (hi₁.integral_prod_left.const_mul 2)
        hi₀.integral_prod_left]
  exact integral_congr_ae hpoint

/-- The sum over one entry from each table: the product of the numbers times a function of the
words. -/
def tableSum : List (List (ℝ × PhotonWord)) → (List PhotonWord → ℝ) → ℝ
  | [], V => V []
  | T :: Ts, V => (T.map fun x => x.1 * tableSum Ts (fun cs => V (x.2 :: cs))).sum

/-- The sum over a list of lists. -/
theorem sum_flatMap {α : Type} (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The sum is additive in the function. -/
theorem tableSum_add (ts : List (List (ℝ × PhotonWord))) (U V : List PhotonWord → ℝ) :
    tableSum ts (fun cs => U cs + V cs) = tableSum ts U + tableSum ts V := by
  induction ts generalizing U V with
  | nil => rfl
  | cons t ts ih =>
    simp only [tableSum, ih, mul_add]
    induction t with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A constant factor of the function. -/
theorem tableSum_mul (ts : List (List (ℝ × PhotonWord))) (U : List PhotonWord → ℝ) (c : ℝ) :
    tableSum ts (fun cs => c * U cs) = c * tableSum ts U := by
  induction ts generalizing U with
  | nil => rfl
  | cons t ts ih =>
    simp only [tableSum, ih, mul_left_comm _ c, List.sum_map_mul_left]

/-- A finite sum of functions. -/
theorem tableSum_sum {A : Type} (ts : List (List (ℝ × PhotonWord))) (xs : List A)
    (V : A → List PhotonWord → ℝ) :
    tableSum ts (fun cs => (xs.map fun x => V x cs).sum) = (xs.map fun x =>
        tableSum ts (V x)).sum := by
  induction xs with
  | nil =>
    suffices hh : tableSum ts (fun _ => 0) = 0 by simpa using hh
    simpa using tableSum_mul ts (fun _ => 0) 0
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, tableSum_add, ih]

/-- The words of a choice of one entry from each table. -/
abbrev IsTableChoice (ts : List (List (ℝ × PhotonWord))) (cs : List PhotonWord) : Prop :=
  List.Forall₂ (fun T C => ∃ x ∈ T, x.2 = C) ts cs

/-- The sum depends only on the values of the function at the choices. -/
theorem tableSum_congr (ts : List (List (ℝ × PhotonWord))) {U V : List PhotonWord → ℝ}
    (h : ∀ cs, IsTableChoice ts cs → U cs = V cs) : tableSum ts U = tableSum ts V := by
  induction ts generalizing U V with
  | nil => exact h [] List.Forall₂.nil
  | cons T ts ih =>
    simp only [tableSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    congr 1
    apply ih
    intro cs hc
    exact h (x.2 :: cs) (List.Forall₂.cons ⟨x, hx, rfl⟩ hc)

/-- One table can be replaced by another if the sums over the two tables agree for all choices from
the other tables. -/
theorem tableSum_replace (p q : List (List (ℝ × PhotonWord))) (T U : List (ℝ × PhotonWord))
    (V : List PhotonWord → ℝ)
    (h : ∀ l r, IsTableChoice p l → IsTableChoice q r → (T.map (fun x => x.1 *
        V (l ++ x.2 :: r))).sum = (U.map (fun x => x.1 * V (l ++ x.2 :: r))).sum) :
    tableSum (p ++ T :: q) V = tableSum (p ++ U :: q) V := by
  induction p generalizing V with
  | nil =>
    simp only [List.nil_append, tableSum, ← tableSum_mul, ← tableSum_sum]
    exact tableSum_congr q (fun r hr => h [] r List.Forall₂.nil hr)
  | cons A p ih =>
    simp only [List.cons_append, tableSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    congr 1
    apply ih
    intro l r hl hr
    exact h (x.2 :: l) r (List.Forall₂.cons ⟨x, hx, rfl⟩ hl) hr

/-- The sum as a sum over the choices of the blocks. -/
theorem tableSum_eq_selections (n : ℕ) (A : Fin n → List Bool) (T : Fin n → Bool → ℝ × PhotonWord)
    (V : List PhotonWord → ℝ) :
    tableSum (List.ofFn fun i => (A i).map (T i)) V =
      ((selections n A).map fun a => (∏ i, (T i (a i)).1) * V (List.ofFn fun i =>
          (T i (a i)).2)).sum := by
  induction n generalizing V with
  | zero => simp [tableSum, selections]
  | succ n ih =>
    simp only [List.ofFn_succ, tableSum, List.map_map, Function.comp_def, selections,
      List.map_flatMap, sum_flatMap, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [ih]
    simp only [mul_assoc, List.sum_map_mul_left]

/-- The table of a block after the integration over its lines. -/
def integratedTable (d : ℝ) (t : Times) (S : Finset Photon) (B : PhotonWord) :
    List (ℝ × PhotonWord) :=
  (blockChoices S B).map fun a => (blockCoeff d t S B a, (chosenBlock d t S B 0 a).word)

/-- The integral of the limit as a sum over the tables of the blocks. -/
theorem integral_limitIntegrand_eq_tableSum (hL : WardIdentityUpTo N) {d : ℝ} (hd : d ∈ dimBand)
    {t : Times} (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hc : HasShortCores N S v) (hm : (hardBlocks S v).length ≠ 1) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
      tableSum ((hardBlocks S v).map (integratedTable d t S)) (partsIntegral d t F pr ki) := by
  rw [integral_limitIntegrand_eq_choices hL hd ht hv hc hm hF,
    ← List.ofFn_getElem_eq_map (hardBlocks S v) (integratedTable d t S)]
  simpa only [List.map_ofFn, Function.comp_def, integratedTable, chosenParts] using
    (tableSum_eq_selections (hardBlocks S v).length (fun i =>
        blockChoices S (hardBlocks S v)[i.val])
      (fun i a => (blockCoeff d t S (hardBlocks S v)[i.val] a,
        (chosenBlock d t S (hardBlocks S v)[i.val] 0 a).word)) (partsIntegral d t F pr ki)).symm

/-- For a block with one point or with another point the table is `replaceHardBlock`. -/
theorem integratedTable_eq_replaceHardBlock {d : ℝ} {t : Times} {S : Finset Photon}
    {v B : PhotonWord} (hL : WardIdentityUpTo N) (hd : d ∈ dimBand) (ht : t ∈ orth Photon)
    (hv : IsClosedCovered v) (hc : HasShortCores N S v) (hB : B ∈ hardBlocks S v)
    (h : B.length = 1 ∨ loosePoints S B ≠ []) :
    integratedTable d t S B = replaceHardBlock (hardNumbers d t) S B := by
  by_cases hn : B.length = 1
  · simp [integratedTable, blockChoices, hn, blockCoeff_of_length_one d t S B _ hn,
      replaceHardBlock, chosenBlock]
  · cases hl : loosePoints S B with
    | nil => exact (h.elim hn (fun k => k hl)).elim
    | cons x xs =>
      cases xs with
      | cons y ys => cases x <;> simp [integratedTable, blockChoices, replaceHardBlock, hn, hl]
      | nil =>
        rw [integratedTable, replaceHardBlock_eq_map_choices]
        apply List.map_congr_left
        intro a _
        have hh := blockCoeff_of_one_loose hL hd ht hv hc hB hn hl a
        cases x <;> simp [hh, chosenBlock, chosenReplacement, hn, hl]

/-- What is left of the first and of the last block is not empty. -/
theorem slowParts_ends_ne_nil {S : Finset Photon} {v : PhotonWord} {b₁ b₂ : List PhotonWord}
    {C D : PhotonWord} (hv : IsClosedCovered v) (hm : (hardBlocks S v).length ≠ 1)
    (h₁ : hardBlocks S v = C :: b₁) (h₂ : hardBlocks S v = b₂ ++ [D]) {x y : PhotonWord}
    (hx : IsSlowPart S C x) (hy : IsSlowPart S D y) : x ≠ [] ∧ y ≠ [] := by
  constructor
  · intro he
    obtain ⟨z, _, hz⟩ | ⟨hC, _⟩ := hx
    · simp [he] at hz
    · exact (ne_nil_of_closed_block hv h₁ hm hC).1 rfl
  · intro he
    obtain ⟨z, _, hz⟩ | ⟨hD, _⟩ := hy
    · simp [he] at hz
    · exact (ne_nil_of_closed_block hv h₂ hm hD).2 rfl

/-- Before and after a block without other points some points are left. -/
theorem filter_ne_nil_of_closed_block {S : Finset Photon} {v B : PhotonWord}
    {bp bq l r : List PhotonWord} (hv : IsClosedCovered v) (hm : (hardBlocks S v).length ≠ 1)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : loosePoints S B = [])
    (hl : List.Forall₂ (IsSlowPart S) bp l) (hr : List.Forall₂ (IsSlowPart S) bq r) :
    (l.filter fun C => C ≠ []) ≠ [] ∧ (r.filter fun C => C ≠ []) ≠ [] := by
  obtain ⟨hp, hq⟩ := ne_nil_of_closed_block hv hb hm hB
  obtain hnil | ⟨bqs, D, hqs⟩ := List.eq_nil_or_concat' bq
  · exact (hq hnil).elim
  have hr' : r ≠ [] := fun he => hq (List.forall₂_nil_right_iff.mp (he ▸ hr))
  obtain hnr | ⟨rs, y, hrs⟩ := List.eq_nil_or_concat' r
  · exact (hr' hnr).elim
  cases bp with
  | nil => exact (hp rfl).elim
  | cons C bps =>
    obtain ⟨x, xs, hCx, _, hxs⟩ := List.forall₂_cons_left_iff.mp hl
    have hyr := List.rel_reverse hr
    rw [hqs, hrs, List.reverse_append, List.reverse_append] at hyr
    have hDy : IsSlowPart S D y := by
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hyr
      cases hyr with | cons h _ => exact h
    have hfirst : hardBlocks S v = C :: (bps ++ B :: bq) := hb
    have hlast : hardBlocks S v = (C :: bps ++ B :: bqs) ++ [D] := by
      rw [hb, hqs]
      simp [List.append_assoc]
    obtain ⟨hx, hy⟩ := slowParts_ends_ne_nil hv hm hfirst hlast hCx hDy
    constructor
    · exact List.ne_nil_of_mem (a := x) (by simp [hxs, hx])
    · exact List.ne_nil_of_mem (a := y) (by simp [hrs, hy])

/-- The empty members can be left out. -/
theorem partsIntegral_filter (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (l r : List PhotonWord) (C : PhotonWord) : partsIntegral d t F pr ki (l ++ C :: r) =
      partsIntegral d t F pr ki ((l.filter fun C => C ≠ []) ++ (if C = [] then [] else [C]) ++
        (r.filter fun C => C ≠ [])) := by
  apply congrArg (fun bs : List PhotonWord =>
    ∫ r in orth (BoundaryLines bs), signedIntegrand d t F pr ki bs.flatten (paddedLength bs r))
  by_cases h : C = [] <;> simp [h, List.filter_filter, List.append_assoc]

/-- The relation for two unit points in place of a block without other points, for all parts of the
other blocks. -/
theorem partsIntegral_two_units_of_closed_block {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {S : Finset Photon} {v B : PhotonWord} {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hv : IsClosedCovered v) (hF : HasClosedIndices F pr ki v)
    (hm : (hardBlocks S v).length ≠ 1) {bp bq l r : List PhotonWord}
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : loosePoints S B = [])
    (hl : List.Forall₂ (IsSlowPart S) bp l) (hr : List.Forall₂ (IsSlowPart S) bq r) :
    -partsIntegral d t F pr ki (l ++ [.unit, .unit] :: r) =
      2 * partsIntegral d t F pr ki (l ++ [.unit] :: r) + partsIntegral d t F pr ki (l ++
          [] :: r) := by
  let p := l.filter fun C => C ≠ []
  let q := r.filter fun C => C ≠ []
  obtain ⟨hp, hq⟩ := filter_ne_nil_of_closed_block hv hm hb hB hl hr
  have hnp : ∀ C ∈ p, C ≠ [] := by simp [p]
  have hnq : ∀ C ∈ q, C ≠ [] := by simp [q]
  have hfit {C : PhotonWord} (hC : C = [] ∨ C = [.unit] ∨ C = [.unit, .unit]) :
      IsClosedCovered (l ++ C :: r).flatten ∧ HasClosedIndices F pr ki (l ++ C :: r).flatten := by
    have hh : List.Forall₂ (IsSlowPart S) (hardBlocks S v) (l ++ C :: r) := by
      rw [hb]
      exact List.rel_append hl (List.Forall₂.cons (Or.inr ⟨hB, hC⟩) hr)
    exact ⟨isClosedCovered_slowParts hv hm hh, hasClosedIndices_slowParts hv hm hh hF⟩
  have h₀ : (p ++ q).flatten = (l ++ [] :: r).flatten := by
    simp only [p, q, List.flatten_append, List.flatten_filter_ne_nil, List.flatten_cons,
        List.nil_append]
  have h₁ : (p ++ [[(Point.unit : Point 4)]] ++ q).flatten = (l ++ [.unit] :: r).flatten := by
    simp only [p, q, List.flatten_filter_ne_nil, List.flatten_append, List.flatten_cons,
      List.append_assoc, List.cons_append, List.nil_append]
  have h₂ : (p ++ [[(Point.unit : Point 4), .unit]] ++ q).flatten =
      (l ++ [.unit, .unit] :: r).flatten := by
    simp only [p, q, List.flatten_filter_ne_nil, List.flatten_append, List.flatten_cons,
      List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨hv₀, hf₀⟩ := hfit (Or.inl rfl)
  obtain ⟨hv₁, _⟩ := hfit (Or.inr (Or.inl rfl))
  obtain ⟨hv₂, _⟩ := hfit (Or.inr (Or.inr rfl))
  rw [partsIntegral_filter d t F pr ki l r [.unit, .unit], partsIntegral_filter d t F pr ki l r
      [.unit],
    partsIntegral_filter d t F pr ki l r []]
  simp only [List.cons_ne_nil, ite_false, ite_true, List.append_nil]
  exact partsIntegral_two_units hd ht hp hq hnp hnq (h₀.symm ▸ hv₀) (h₀.symm ▸ hf₀)
    (h₁.symm ▸ hv₁) (h₂.symm ▸ hv₂)

/-- If the tables of the blocks contain only parts of the blocks, so does each choice. -/
theorem forall₂_slowPart_of_tableChoice {S : Finset Photon} {bs cs : List PhotonWord}
    {table : PhotonWord → List (ℝ × PhotonWord)} (ht : ∀ B ∈ bs, ∀ x ∈ table B, IsSlowPart S B x.2)
    (h : IsTableChoice (bs.map table) cs) : List.Forall₂ (IsSlowPart S) bs cs := by
  induction bs generalizing cs with
  | nil => have he : cs = [] := List.forall₂_nil_left_iff.mp h; subst cs; exact List.Forall₂.nil
  | cons B Bs ih =>
    obtain ⟨C, cs, ⟨x, hx, rfl⟩, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
    exact List.Forall₂.cons (ht B List.mem_cons_self x hx)
      (ih (fun D hD => ht D (List.mem_cons_of_mem _ hD)) hrest)

/-- **The tables can be replaced by the rules**: the sum over the tables after the integration is
the sum over the tables `replaceHardBlock`. -/
theorem tableSum_integratedTable (hL : WardIdentityUpTo N) {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hc : HasShortCores N S v) (hm : (hardBlocks S v).length ≠ 1) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v) :
    tableSum ((hardBlocks S v).map (integratedTable d t S)) (partsIntegral d t F pr ki) =
      tableSum ((hardBlocks S v).map (replaceHardBlock (hardNumbers d t) S)) (partsIntegral d t F pr
          ki) := by
  let D := hardNumbers d t
  let V := partsIntegral d t F pr ki
  have step {p q : List PhotonWord} (hb : hardBlocks S v = p ++ q) :
      tableSum (p.map (replaceHardBlock D S) ++ q.map (integratedTable d t S)) V =
        tableSum ((hardBlocks S v).map (replaceHardBlock D S)) V := by
    induction q generalizing p with
    | nil => simp [hb]
    | cons B bs ih =>
      have hB : B ∈ hardBlocks S v := by simp [hb]
      have he : tableSum (p.map (replaceHardBlock D S) ++ integratedTable d t S B :: bs.map
          (integratedTable d t S)) V =
          tableSum (p.map (replaceHardBlock D S) ++ replaceHardBlock D S B :: bs.map
              (integratedTable d t S)) V := by
        by_cases h : B.length = 1 ∨ loosePoints S B ≠ []
        · rw [integratedTable_eq_replaceHardBlock hL hd ht hv hc hB h]
        push Not at h
        obtain ⟨hbig, hl⟩ := h
        apply tableSum_replace
        intro l r hleft hright
        have hp : List.Forall₂ (IsSlowPart S) p l := forall₂_slowPart_of_tableChoice
            (fun C hC x hx => by
          rw [replaceHardBlock_eq_map_choices] at hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact isSlowPart_chosenReplacement hv (by simp [hb, hC]) D ha) hleft
        have hq : List.Forall₂ (IsSlowPart S) bs r := forall₂_slowPart_of_tableChoice
            (fun C hC x hx => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact (isSlowPart_chosenBlock hv (by simp [hb, hC]) d t 0 ha).1) hright
        have hj : -V (l ++ [.unit, .unit] :: r) = 2 * V (l ++ [.unit] :: r) + V (l ++ [] :: r) :=
          partsIntegral_two_units_of_closed_block hd ht hv hF hm hb hl hp hq
        simp only [integratedTable, blockChoices, replaceHardBlock, hbig, ite_false, hl,
            List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, chosenBlock, Bool.false_eq_true, ite_true,
          blockCoeff_of_closed hL hd ht hv hc hB hbig hl]
        have hh : V (l ++ [.unit, .unit] :: r) =
            -(2 * V (l ++ [.unit] :: r) + V (l ++ [] :: r)) := by
          linarith only [hj]
        rw [hh]
        dsimp only [D]
        ring
      rw [List.map_cons, he]
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] using
        ih (p := p ++ [B]) (by simpa [List.append_assoc] using hb)
  simpa only [List.map_nil, List.nil_append] using step (p := []) (q := hardBlocks S v) rfl

/-- The entries of the list of finitely many lengths. -/
theorem listLengths_ofFn {n : ℕ} (s : Fin n → ℝ) : listLengths (List.ofFn s) = extendLengths s := by
  funext e
  by_cases h : e < n
  · rw [listLengths, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    simp [extendLengths, h]
  · simp [listLengths, extendLengths, h]

/-- If the members have at most one point, the value is that of the word. -/
theorem partsIntegral_eq_slowValue (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (cs : List PhotonWord) (hc : ∀ C ∈ cs, C.length ≤ 1) :
    partsIntegral d t F pr ki cs = slowValue d t F pr ki cs.flatten := by
  let bs := cs.filter fun C => C ≠ []
  have h₁ : ∀ C ∈ bs, C.length = 1 := by
    intro C hC
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hC
    have hl := List.length_pos_iff.mpr (of_decide_eq_true hn : C ≠ [])
    exact le_antisymm (hc C hm) hl
  have hne : ∀ C ∈ bs, C ≠ [] := fun C hC => by have := h₁ C hC; exact List.length_pos_iff.mp (by
    omega)
  have hz : (∑ i : Fin bs.length, lineCount bs[i.val]) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [lineCount, h₁ _ (List.getElem_mem i.isLt)]
  have hdim : bs.length - 1 = lineCount bs.flatten := by rw [lineCount_flatten bs hne, hz, zero_add]
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (lineCount bs.flatten) => ℝ) (finCongr hdim)
  have he (s : BoundaryLines bs → ℝ) : paddedLength bs s = extendLengths (E s) := by
    unfold paddedLength
    rw [padLengths_of_length_one 0 bs (List.ofFn s) h₁ (by simp)]
    have hf : List.ofFn s = List.ofFn (E s) := by
      rw [List.ofFn_congr hdim s]
      congr 1
    rw [hf]
    exact listLengths_ofFn _
  change (∫ r in orth (BoundaryLines bs), signedIntegrand d t F pr ki bs.flatten (paddedLength bs
      r)) = _
  simp_rw [he]
  rw [(measurePreserving_orth_piCongrLeft (finCongr hdim)).integral_comp' (fun s => signedIntegrand
      d t F pr ki bs.flatten (extendLengths s)),
    show bs.flatten = cs.flatten from List.flatten_filter_ne_nil]
  simp only [slowValue, wordIntegral, signedIntegrand, timeProduct, integral_const_mul,
      slowIntegrand, extendLengths_fin, mul_assoc]

/-- The words of `replaceHardBlock` have at most one point. -/
theorem length_le_one_of_mem_replaceHardBlock (D : HardNumbers) (S : Finset Photon)
    (B : PhotonWord) : ∀ x ∈ replaceHardBlock D S B, x.2.length ≤ 1 := by
  intro x hx
  rw [replaceHardBlock_eq_map_choices] at hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  by_cases h : B.length = 1
  · simp [chosenReplacement, h]
  · cases hl : loosePoints S B with
    | nil => cases a <;> simp [chosenReplacement, h, hl]
    | cons y ys => cases y <;> cases ys <;> simp [chosenReplacement, h, hl]

/-- The sum over the tables of the rules is the sum over `replaceBlocks`, for a function of the
whole word. -/
theorem tableSum_flatten (D : HardNumbers) (S : Finset Photon) (bs : List PhotonWord)
    (V : PhotonWord → ℝ) :
    tableSum (bs.map (replaceHardBlock D S)) (fun cs => V cs.flatten) =
      ((replaceBlocks D S bs).map fun x => x.1 * V x.2).sum := by
  induction bs generalizing V with
  | nil => simp [tableSum, replaceBlocks]
  | cons B Bs ih =>
    simp only [List.map_cons, tableSum, replaceBlocks, List.map_flatMap, sum_flatMap, List.map_map,
      Function.comp_def, List.flatten_cons]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [ih (fun w => V (a.2 ++ w))]
    simp only [List.sum_map_mul_left, mul_assoc]

/-- The sum over the tables of the rules with the values of the words. -/
theorem tableSum_partsIntegral (D : HardNumbers) (S : Finset Photon) (bs : List PhotonWord) (d : ℝ)
    (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    tableSum (bs.map (replaceHardBlock D S)) (partsIntegral d t F pr ki) =
      ((replaceBlocks D S bs).map fun x => x.1 * slowValue d t F pr ki x.2).sum := by
  rw [← tableSum_flatten]
  apply tableSum_congr
  intro cs hcs
  apply partsIntegral_eq_slowValue
  intro C hC
  have hsize {bs cs : List PhotonWord} (h : IsTableChoice (bs.map (replaceHardBlock D S)) cs) :
      ∀ C ∈ cs, C.length ≤ 1 := by
    induction bs generalizing cs with
    | nil => have he := List.forall₂_nil_left_iff.mp h; simp [he]
    | cons B Bs ih =>
      obtain ⟨X, xs, ⟨y, hy, rfl⟩, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact length_le_one_of_mem_replaceHardBlock D S B y hy
      · exact ih hrest C hC
  exact hsize hcs C hC

/-- The integral of the limit for a word with several blocks. -/
theorem integral_limitIntegrand_of_several_blocks (hL : WardIdentityUpTo N) {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) (hc : HasShortCores N S v) (hm : (hardBlocks S v).length ≠ 1)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
        hardLimitValue (hardNumbers d t) S (slowValue d t F pr ki) v := by
  rw [integral_limitIntegrand_eq_tableSum hL hd ht hv hc hm hF,
    tableSum_integratedTable hL hd ht hv hc hm hF, tableSum_partsIntegral, hardLimitValue]

/-- If a word has one block, the block is the word. -/
theorem hardBlocks_eq_singleton {S : Finset Photon} {v : PhotonWord}
    (h : (hardBlocks S v).length = 1) : hardBlocks S v = [v] := by
  obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp h
  have hf : (hardBlocks S v).flatten = v := flatten_hardBlocks S v
  rw [hB] at hf
  have hf' : B = v := by simpa using hf
  simpa [hf'] using hB

/-- The integral of the limit for a word with one point. -/
theorem integral_limitIntegrand_of_length_one {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) (hb : hardBlocks S v = [v]) (hlen : v.length = 1) {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : HasClosedIndices F pr ki v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
      slowValue d t F pr ki v := by
  rw [← integral_limitIntegrand_empty]
  apply setIntegral_congr_fun measurableSet_orth
  intro s hs
  rw [limitIntegrand_of_one_block hv hb hd ht hF hs]
  simp only [blockTerms, hlen, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul]
  congr
  have hg : lineCount v = 0 := by simp [lineCount, hlen]
  exact funext (fun i => (Nat.not_lt_zero i.val (hg ▸ i.isLt)).elim)

/-- If there are no terms, the integral is zero. -/
theorem integral_limitIntegrand_eq_zero {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v)
    (he : limitTerms d t S 0 (hardBlocks S v) = []) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) = 0 := by
  calc
    _ = ∫ _ : Fin (lineCount v) → ℝ in orth (Fin (lineCount v)), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_orth
      intro s hs
      simpa [he] using limitIntegrand_eq_sum S v hv d hd t ht F pr ki hF (extendLengths s)
          (extendLengths_nonneg hs)
    _ = _ := integral_zero _ _

/-- The integral of the limit for a word with the external point that is one block. -/
theorem integral_limitIntegrand_of_single_block {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hb : hardBlocks S v = [v]) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : HasClosedIndices F pr ki v) (hp : .external ∈ v) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F pr ki s) =
        hardLimitValue (hardNumbers d t) S (slowValue d t F pr ki) v := by
  by_cases hlen : v.length = 1
  · rw [integral_limitIntegrand_of_length_one hv hb hlen hd ht hF]
    simp [hardLimitValue, hb, replaceBlocks, replaceHardBlock, hlen]
  · have hp' : .external ∈ loosePoints S v := by simp [loosePoints, IsHardPoint, hp]
    cases hl : loosePoints S v with
    | nil => simp [hl] at hp'
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = .external := by simpa [hl, eq_comm] using hp'
        subst x
        rw [integral_limitIntegrand_of_one_loose hd ht hv hb hlen hl hF]
        simp [hardLimitValue, hb, replaceBlocks, replaceHardBlock, hlen, hl]
      | cons y ys =>
        obtain ⟨hg, he⟩ := limitTerms_and_replaceBlocks_eq_nil d t (hardNumbers d t) S 0 (bs :=
            hardBlocks S v)
          (B := v) (by simp [hb]) hlen (by simp [hl])
        rw [integral_limitIntegrand_eq_zero hv hd ht hF hg, hardLimitValue, he]
        rfl

/-- The number `g` of the empty word is one. -/
theorem hardNumbers_g_empty (d : ℝ) (t : Times) : (hardNumbers d t).g [] 0 = 1 := by
  have hw : insertPoint .unit ([] : PhotonWord) 0 = [] := rfl
  change timeProduct t [] * (∫ s in orth (Fin (lineCount (insertPoint .unit ([] : PhotonWord) 0))),
    masslessIntegrand (insertPoint .unit ([] : PhotonWord) 0) d [] ∅ t s / 4) = 1
  rw [hw, integral_orth_of_no_lines (lineCount ([] : PhotonWord)) rfl]
  have : IsEmpty (Fin (lineCount ([] : PhotonWord))) := by change IsEmpty (Fin 0); infer_instance
  have htime : photonTime ([] : PhotonWord) t = 1 := by funext i; simp [photonTime]
  have hA : gram ([] : PhotonWord) t (fun _ => 0) = 1 := by simp [gram, htime]
  have hlight : masslessIntegrand ([] : PhotonWord) d [] ∅ t (fun _ => 0) = 4 := by
    rw [masslessIntegrand, hA, Matrix.det_one, Real.one_rpow]
    simp [pairings_of_subsingleton 0, pairingsOff, wordFactors, wordTrace,
      FormalTrace.expand, letterTrace, lineCount]
    exact Finset.prod_eq_one (fun e _ => isEmptyElim e)
  rw [hlight]
  norm_num [timeProduct, photonsOf]

/-- The integral of the limit at rest for a self-energy that is one block. -/
theorem integral_limitIntegrand_rest_of_single_block (hL : WardIdentityUpTo N) {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) (hc : HasShortCores N S v) (hb : hardBlocks S v = [v])
    (hp : v.count .external = 0) (hk : v.count .transfer = 0) :
    (∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t [restFactor] (.idx 0) (.idx 1) s) / 4 =
      hardLimitAtRest (hardNumbers d t) S (fun w => slowValue d t [restFactor] (.idx 0) (.idx 1) w /
          4) v := by
  have hF := hasClosedIndices_rest hv hp hk
  have hslow : slowValue d t [restFactor] (.idx 0) (.idx 1) ([.unit] : PhotonWord) = 4 := by
    rw [← integral_limitIntegrand_empty, integral_orth_of_no_lines
        (lineCount ([.unit] : PhotonWord)) rfl]
    exact (limitIntegrand_units d t).1
  by_cases hlen : v.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    cases x with
    | photon i => have hv' := hv.2.1 i; simp at hv'
    | external => simp at hp
    | transfer => simp at hk
    | unit =>
      rw [integral_limitIntegrand_of_length_one hv hb hlen hd ht hF, hslow]
      simp [hardLimitAtRest, hb, loosePoints, IsHardPoint, hardCore, loosePosition,
          hardNumbers_g_empty]
  · cases hl : loosePoints S v with
    | nil =>
      simpa [hardLimitAtRest, hb, hl] using integral_limitIntegrand_of_closed_word hL hd ht hv hc hb
          hlen hl hp hF
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x ∈ loosePoints S v := by simp [hl]
        have hu : x = .unit := by
          cases x with
          | unit => rfl
          | external => exact (List.count_eq_zero.mp hp (List.filter_sublist.subset hx)).elim
          | transfer => exact (List.count_eq_zero.mp hk (List.filter_sublist.subset hx)).elim
          | photon i =>
            have hni : i ∉ S := by simpa [loosePoints, IsHardPoint] using (List.mem_filter.mp hx).2
            have hh := (count_loosePoints S v i).trans (ite_eq_right hni)
            have hh' := hv.2.1 i
            simp [hl] at hh
            omega
        subst x
        rw [integral_limitIntegrand_of_one_loose hd ht hv hb hlen hl hF, hslow]
        simp [hardLimitAtRest, hb, hl]
      | cons y ys =>
        obtain ⟨hg, _⟩ := limitTerms_and_replaceBlocks_eq_nil d t (hardNumbers d t) S 0 (bs :=
            hardBlocks S v)
          (B := v) (by simp [hb]) hlen (by simp [hl])
        rw [integral_limitIntegrand_eq_zero hv hd ht hF hg]
        cases x <;> cases y <;> simp [hardLimitAtRest, hb, hl]

/-- The hard limit for values divided by a number. -/
theorem hardLimitValue_div (D : HardNumbers) (S : Finset Photon) (v : PhotonWord) (b : ℝ)
    (V : PhotonWord → ℝ) :
    hardLimitValue D S (fun w => V w / b) v = hardLimitValue D S V v / b := by
  simp only [hardLimitValue, div_eq_mul_inv, ← mul_assoc, List.sum_map_mul_right]

end WordIntegral

open WordIntegral

/-- **The integral of the limit** is given by the rules for the hard blocks: for the vertex
projections and for the self-energy at rest. The hard words have at most `N` lines, and for these
the Ward identity holds. -/
theorem integral_limitIntegrand :
    ∀ N, WardIdentityUpTo N → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ S : Finset Photon,
      ∀ v, IsClosedCovered v → HasShortCores N S v →
        (∀ F a, IsOuterFactor v F a →
          ∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t F (.idx 0) a s =
            hardLimitValue (hardNumbers d t) S (slowValue d t F (.idx 0) a) v) ∧
        (v.count .external = 0 → v.count .transfer = 0 →
          (∫ s in orth (Fin (lineCount v)),
              limitIntegrand S v d t [restFactor] (.idx 0) (.idx 1) s) / 4 =
            hardLimitAtRest (hardNumbers d t) S
              (fun w => slowValue d t [restFactor] (.idx 0) (.idx 1) w / 4) v) := by
  intro N hL d hd t ht S v hv hc
  by_cases hm : (hardBlocks S v).length = 1
  · have hb := hardBlocks_eq_singleton hm
    refine ⟨?_, ?_⟩
    · intro F a h
      have hp := List.count_pos_iff.mp (by rw [h.2.1]; decide : 0 < v.count .external)
      exact integral_limitIntegrand_of_single_block hd ht hv hb (IsOuterFactor.hasClosedIndices hv
          h) hp
    · exact integral_limitIntegrand_rest_of_single_block hL hd ht hv hc hb
  · refine ⟨?_, ?_⟩
    · intro F a h
      exact integral_limitIntegrand_of_several_blocks hL hd ht hv hc hm
          (IsOuterFactor.hasClosedIndices hv h)
    · intro hpr hki
      rw [integral_limitIntegrand_of_several_blocks hL hd ht hv hc hm (hasClosedIndices_rest hv hpr
          hki),
        hardLimitAtRest, ite_eq_right hm, hardLimitValue_div]

/-- **The integral of the limit for the charge** is given by the rules for the hard blocks. -/
theorem integral_limitIntegrand_charge :
    ∀ N, WardIdentityUpTo N → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ S : Finset Photon,
      ∀ v, IsClosedCovered v → HasShortCores N S v →
        v.count .external = 1 → v.count .transfer = 0 →
          ∫ s in orth (Fin (lineCount v)), limitIntegrand S v d t [restFactor] (.vec 1) (.idx 1) s =
            hardLimitValue (hardNumbers d t) S
              (slowValue d t [restFactor] (.vec 1) (.idx 1)) v := by
  intro N hL d hd t ht S v hv hc hpr hki
  by_cases hm : (hardBlocks S v).length = 1
  · exact integral_limitIntegrand_of_single_block hd ht hv (hardBlocks_eq_singleton hm)
      (hasClosedIndices_charge hv hki)
      (List.count_pos_iff.mp (by rw [hpr]; decide : 0 < v.count .external))
  · exact integral_limitIntegrand_of_several_blocks hL hd ht hv hc hm (hasClosedIndices_charge hv
      hki)

end

end QED.FourLoop.GroupV.Word

end
