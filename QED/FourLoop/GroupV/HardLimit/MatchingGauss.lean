/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.GaussianLimit
public import QED.FourLoop.GroupV.HardLimit.ClosedTracePiece
public import QED.FourLoop.GroupV.HardLimit.WordLemmas
import QED.FourLoop.GroupV.WordReverse
public import Mathlib.Data.Sym.Sym2

/-!
# A hard block without loose points, 1: the doubled unit point, and pairings as sets of edges

Let `B` be a hard block without loose points in a word `P ++ B ++ Q`. In the limit such a block
leaves a unit point, or two unit points with a line of length zero between them. This file has the
tools for the proof.

* The word with the doubled unit point: its Gaussian data and its counts are those of the word with
  one unit point (`leadingGram_doubled`, `pairings_doubled`, `hardCounts_doubled`), and the new line
  has no hard photon (`innerPairing_newLine`).
* `traceIn_closed_piece`: the numbers that a closed piece of a trace leaves.
* A pairing of the lines as a set of edges (`IsMatching`, `sum_pairings_eq_sum_matchings`).
* `card_edgesInside_of_saturated`: if a matching has the largest possible number of hard edges,
  exactly one line of the block has no hard partner in the block. Then the matching is a matching in
  the block together with a matching outside (`sum_isSaturatedOn_eq`).
* `factorsWithLines`: the factors of a word for any factors of its lines, and how they change if one
  replaces the block by two unit points (`factorsWithLines_block`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF ev ev_append
  ev_site ev_prop ev_add ev_mul ev_congr wordTrace_eq_ev countF_append countF_idx countF_vec
  letterTrace_add)
open QED.FourLoop.ProperTime (pairings)
open scoped Classical Matrix

namespace QED.FourLoop.GroupV.Word.Matching

noncomputable section

/-- `P`, a unit point, `Q`. This is the term `P ++ [.unit] ++ Q`, which elaborates slowly if it is
written out. -/
local notation:65 P:65 " ++₁ " Q:66 => HAppend.hAppend (HAppend.hAppend P [Point.unit]) Q

/-- `P`, two unit points, `Q`. -/
local notation:65 P:65 " ++₂ " Q:66 =>
  HAppend.hAppend (HAppend.hAppend P [Point.unit, Point.unit]) Q

/-- The sum of the integrands of the coefficients `a` over the lines. -/
theorem sum_vectorCoeff (v : PhotonWord) (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (∑ e : Fin (lineCount v), vectorCoeff v d e t s) =
      ∑ e : Fin (lineCount v),
        (1 - ∑ f : Fin (lineCount v), s f * gramInv v t s (lineVector v e) (lineVector v f)) *
          vectorPart v d e t s := by
  simp only [vectorCoeff, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
    rw [gramInv_comm v t s (lineVector v f) (lineVector v e), mul_assoc]

/-- A block without loose points is its own core, its own unit block, and all its points are hard.
-/
theorem eq_of_loosePoints_nil {S : Finset Photon} {B : PhotonWord} (h : loosePoints S B = []) :
    hardCore S B = B ∧ unitBlock S B = B ∧ ∀ x ∈ B, IsHardPoint S x := by
  have hh : ∀ x ∈ B, IsHardPoint S x := by
    intro x hx
    by_contra hn
    have hm : x ∈ loosePoints S B := List.mem_filter.mpr ⟨hx, by simp [hn]⟩
    simp [h] at hm
  refine ⟨List.filter_eq_self.mpr (fun x hx => by simp [hh x hx]), ?_, hh⟩
  unfold unitBlock
  calc
    _ = B.map id := List.map_congr_left fun x hx => ite_eq_left (hh x hx)
    _ = B := List.map_id _

/-- If the word is closed with and without the block, each photon has both ends or none in the
block. -/
theorem count_photon_block {P B Q : PhotonWord}
    (h1 : IsClosedCovered (P ++ B ++ Q)) (h2 : IsClosedCovered (P ++₁ Q)) (i : Photon) :
    B.count (.photon i) = 0 ∨ B.count (.photon i) = 2 := by
  have hc := h1.2.1 i
  have hc' := h2.2.1 i
  have hu : ([.unit] : PhotonWord).count (.photon i) = 0 := List.count_eq_zero.mpr (by simp)
  simp only [List.count_append, hu, Nat.add_zero] at hc hc'
  omega

/-- A block without loose points has two points for each of its photons. -/
theorem length_block_eq {S : Finset Photon} {B : PhotonWord}
    (hl : loosePoints S B = []) (hc : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    B.length = 2 * (photonsOf B).card := by
  have hh := (eq_of_loosePoints_nil hl).2.2
  calc
    B.length = ∑ i : Photon, B.count (.photon i) :=
      length_eq_sum_count B fun x hx => (hh x hx).imp fun _ h => h.2
    _ = ∑ i ∈ photonsOf B, B.count (.photon i) := by
      rw [photonsOf, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        split_ifs with hi
        · rfl
        · exact List.count_eq_zero.mpr hi
    _ = 2 * (photonsOf B).card := by
      calc
        _ = ∑ _i ∈ photonsOf B, (2 : ℕ) := by
          refine Finset.sum_congr rfl fun i hi => (hc i).resolve_left ?_
          intro hz
          exact (List.count_eq_zero.mp hz) (Finset.mem_filter.mp hi).2
        _ = _ := by simp [Nat.mul_comm]

/-- No hard photon is open at a cut between two blocks. -/
private theorem count_prefix_ne_one (S : Finset Photon) (pre cur rest : PhotonWord)
    (bp bq : List PhotonWord) (h : blocksFrom S (pre ++ cur) cur rest = bp ++ bq) (hp : bp ≠ [])
    (hq : bq ≠ []) :
    ∀ i ∈ S, (pre ++ bp.flatten).count (.photon i) ≠ 1 := by
  induction rest generalizing pre cur bp with
  | nil =>
    have hle : (blocksFrom S (pre ++ cur) cur []).length ≤ 1 := by
      rw [blocksFrom]
      split <;> simp
    rw [h, List.length_append] at hle
    have hp' := List.length_pos_iff.mpr hp
    have hq' := List.length_pos_iff.mpr hq
    omega
  | cons x xs ih =>
    rw [blocksFrom] at h
    by_cases hc : ∃ i ∈ S, ((pre ++ cur) ++ [x]).count (.photon i) = 1
    · rw [ite_eq_left hc, List.append_assoc] at h
      exact ih pre (cur ++ [x]) bp h hp
    · rw [ite_eq_right hc] at h
      obtain ⟨B, bp, rfl⟩ := List.exists_cons_of_ne_nil hp
      have ⟨hB, htail⟩ := List.cons.inj h
      subst B
      intro i hi
      cases bp with
      | nil =>
        simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          using fun he => hc ⟨i, hi, he⟩
      | cons D bp =>
        have ht : blocksFrom S ((pre ++ (cur ++ [x])) ++ []) [] xs = (D :: bp) ++ bq := by
          rw [List.append_nil, ← List.append_assoc]
          exact htail
        simpa only [List.flatten_cons, List.append_assoc] using
          ih (pre ++ (cur ++ [x])) [] (D :: bp) ht (by simp) i hi

/-- No hard photon is open at the beginning of a block. -/
private theorem count_hardPhoton_prefix_ne_one (S : Finset Photon) (v : PhotonWord)
    (bp bq : List PhotonWord) (h : hardBlocks S v = bp ++ bq) (hq : bq ≠ []) (i : Photon)
    (hi : i ∈ S) :
    bp.flatten.count (.photon i) ≠ 1 := by
  by_cases hp : bp = []
  · simp [hp]
  · simpa only [List.nil_append] using count_prefix_ne_one S [] [] v bp bq h hp hq i hi

/-! ### The word with a doubled unit point -/

/-- A new point that is not an end of a photon does not change the parameters of the photons. -/
theorem photonTime_insert (P Q : PhotonWord) (x : Point 4) (hx : ∀ i, x ≠ .photon i)
    (t : Times) : photonTime (P ++ x :: Q) t = photonTime (P ++ Q) t := by
  funext i
  simp [photonTime, Ne.symm (hx i)]

/-- The photons over the new line are those that are open at the new point. -/
theorem photonsOver_insert_new (P Q : PhotonWord) (x : Point 4) (hx : ∀ i, x ≠ .photon i) :
    photonsOver (P ++ x :: Q) P.length = Finset.univ.filter (fun i => P.count (.photon i) = 1) := by
  simp [photonsOver, List.take_append, List.take_of_length_le (Nat.le_succ _), hx]

/-- Each old line is under the same photons after the insertion. -/
theorem photonsOver_insert_old (P Q : PhotonWord) (x : Point 4) (hx : ∀ i, x ≠ .photon i) (f : ℕ) :
    photonsOver (P ++ x :: Q) (lineAfterInsert P.length 1 f) = photonsOver (P ++ Q) f := by
  ext i
  simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hf : f < P.length
  · rw [lineAfterInsert, ite_eq_left hf, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  · have h : f + 1 + 1 - P.length = (f + 1 - P.length) + 1 := by omega
    rw [lineAfterInsert, ite_eq_right hf, List.take_append, List.take_append, h,
      List.take_of_length_le (by omega : P.length ≤ f + 1 + 1),
      List.take_of_length_le (by omega : P.length ≤ f + 1)]
    simp [hx i]

/-- The word with the doubled unit point has one line more. -/
theorem lineCount_doubled (P Q : PhotonWord) :
    lineCount (P ++₂ Q) = lineCount (P ++₁ Q) + 1 := by
  simp [lineCount]
  omega

/-- The line between the two unit points. -/
def newLine (P Q : PhotonWord) : Fin (lineCount (P ++₂ Q)) :=
  ⟨P.length, by simp [lineCount]⟩

/-- The lines of the word with the doubled unit point: the new line is `none`, the others are the
old lines. -/
def doubledLineEquiv (P Q : PhotonWord) :
    Fin (lineCount (P ++₂ Q)) ≃ Option (Fin (lineCount (P ++₁ Q))) :=
  (finCongr (lineCount_doubled P Q)).trans
    (finSuccEquiv' (Fin.cast (lineCount_doubled P Q) (newLine P Q)))

/-- The new line is `none`. -/
theorem doubledLineEquiv_symm_none (P Q : PhotonWord) :
    (doubledLineEquiv P Q).symm none = newLine P Q := by
  apply (doubledLineEquiv P Q).injective
  simp [doubledLineEquiv]

/-- The number of an old line after the insertion. -/
theorem doubledLineEquiv_symm_some (P Q : PhotonWord) (f : Fin (lineCount (P ++₁ Q))) :
    ((doubledLineEquiv P Q).symm (some f)).val = lineAfterInsert P.length 1 f := by
  simp only [doubledLineEquiv, Equiv.symm_trans_apply, finSuccEquiv'_symm_some,
    finCongr_symm_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, newLine,
    lineAfterInsert]
  split <;> rfl

/-- A sum over the lines is the term of the new line plus the sum over the old lines. -/
private theorem sum_doubled_lines {M : Type*} [AddCommMonoid M] (P Q : PhotonWord)
    (f : Fin (lineCount (P ++₂ Q)) → M) :
    (∑ i, f i) = f (newLine P Q) + ∑ j, f ((doubledLineEquiv P Q).symm (some j)) := by
  rw [← Equiv.sum_comp (doubledLineEquiv P Q).symm f, Fintype.sum_option]
  rfl

/-- The new line is not hard if the unit point is a block of its own. -/
private theorem not_isHardLine_newLine {S : Finset Photon} {bp bq : List PhotonWord}
    (h : hardBlocks S (bp.flatten ++₁ bq.flatten) = bp ++ [.unit] :: bq) :
    ¬ IsHardLine S (bp.flatten ++₂ bq.flatten) bp.flatten.length := by
  have hh := count_hardPhoton_prefix_ne_one S _ _ _ h (by simp)
  rw [IsHardLine]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [photonsOver_insert_new _ _ _ (by simp)]
  rintro ⟨i, hi⟩
  obtain ⟨hi', hs⟩ := Finset.mem_inter.mp hi
  exact hh i hs (Finset.mem_filter.mp hi').2

/-- The old lines keep their lengths. -/
theorem insertZeroLine_lineAfterInsert (p f : ℕ) (r : ℕ → ℝ) :
    insertZeroLine p r (lineAfterInsert p 1 f) = r f := by
  by_cases h : f < p
  · simp [lineAfterInsert, insertZeroLine, h]
  · have h1 : ¬ f + 1 < p := by omega
    have h2 : f + 1 ≠ p := by omega
    simp [lineAfterInsert, insertZeroLine, h, h1, h2]

/-- The new line is under the same photons as the line after the unit point. -/
theorem photonsOver_newLine (P Q : PhotonWord) :
    photonsOver (P ++₂ Q) P.length = photonsOver (P ++₁ Q) P.length := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [photonsOver_insert_new _ _ _ (by simp), photonsOver_insert_new _ _ _ (by simp)]

/-- A new line of length zero does not change the matrix and the linear term in the limit. -/
theorem leadingGram_doubled (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ) :
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let r₂ := insertZeroLine P.length r
    leadingGram S w₂ t (fun e => r₂ e) = leadingGram S w t (fun e => r e) ∧
      leadingSource S w₂ (fun e => r₂ e) = leadingSource S w (fun e => r e) := by
  dsimp only
  have hc e := photonsOver_insert_old P (.unit :: Q) .unit (by simp) e
  have hcover (f : Fin (lineCount (P ++₁ Q))) :
      photonsOver (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) =
        photonsOver (P ++₁ Q) f := by
    rw [doubledLineEquiv_symm_some]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc f
  have ht : photonTime (P ++₂ Q) t = photonTime (P ++₁ Q) t := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      photonTime_insert P (.unit :: Q) .unit (by simp) t
  have hrow (f : Fin (lineCount (P ++₁ Q))) :
      lineVector (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) =
        lineVector (P ++₁ Q) f := by
    funext i
    unfold lineVector
    rw [hcover]
  have hzero : insertZeroLine P.length r (newLine P Q) = 0 := by simp [newLine, insertZeroLine]
  constructor
  · unfold leadingGram
    rw [ht, sum_doubled_lines]
    simp only [hzero, zero_smul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    have hl : insertZeroLine P.length r ((doubledLineEquiv P Q).symm (some f)) = r f := by
      rw [doubledLineEquiv_symm_some, insertZeroLine_lineAfterInsert]
    have hh : hardPart S (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) =
        hardPart S (P ++₁ Q) f := by unfold hardPart; rw [hrow]
    have hg : IsHardLine S (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) ↔
        IsHardLine S (P ++₁ Q) f := by unfold IsHardLine; rw [hcover]
    by_cases hs : IsHardLine S (P ++₁ Q) f
    · simp only [hl, ite_eq_left hs, ite_eq_left (hg.mpr hs), hh]
    · simp only [hl, ite_eq_right hs, ite_eq_right (mt hg.mp hs), hrow]
  · unfold leadingSource
    rw [sum_doubled_lines]
    rw [show (if IsHardLine S (P ++₂ Q) (newLine P Q)
        then (0 : Photon → ℝ) else insertZeroLine P.length r (newLine P Q) •
          lineVector (P ++₂ Q) (newLine P Q)) = 0 by simp [hzero], zero_add]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hl : insertZeroLine P.length r ((doubledLineEquiv P Q).symm (some f)) = r f := by
      rw [doubledLineEquiv_symm_some, insertZeroLine_lineAfterInsert]
    have hg : IsHardLine S (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) ↔
        IsHardLine S (P ++₁ Q) f := by unfold IsHardLine; rw [hcover]
    by_cases hs : IsHardLine S (P ++₁ Q) f
    · simp only [ite_eq_left hs, ite_eq_left (hg.mpr hs)]
    · simp only [hl, ite_eq_right hs, ite_eq_right (mt hg.mp hs), hrow]

/-- The word with the doubled unit point has the same photons and as many hard photons and hard
lines. -/
theorem hardCounts_doubled {S : Finset Photon} {bp bq : List PhotonWord}
    (h : hardBlocks S (bp.flatten ++₁ bq.flatten) = bp ++ [.unit] :: bq) :
    let w := bp.flatten ++₁ bq.flatten
    let w₂ := bp.flatten ++₂ bq.flatten
    photonsOf w₂ = photonsOf w ∧ hardPhotonCount S w₂ = hardPhotonCount S w ∧
        hardLineCount S w₂ = hardLineCount S w := by
  let P := bp.flatten
  let Q := bq.flatten
  have hp : photonsOf (P ++₂ Q) = photonsOf (P ++₁ Q) := by
    ext i
    simp [photonsOf]
  refine ⟨hp, congrArg (fun T => (S ∩ T).card) hp, ?_⟩
  change hardLineCount S (P ++₂ Q) = hardLineCount S (P ++₁ Q)
  simp only [hardLineCount, Finset.card_filter]
  rw [sum_doubled_lines]
  have hn : ¬ IsHardLine S (P ++₂ Q) (newLine P Q) := not_isHardLine_newLine h
  rw [ite_eq_right hn, zero_add]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc (f : Fin (lineCount (P ++₁ Q))) :
      photonsOver (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) =
        photonsOver (P ++₁ Q) f := by
    rw [doubledLineEquiv_symm_some]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      photonsOver_insert_old P (.unit :: Q) .unit (by simp) f
  have hg : IsHardLine S (P ++₂ Q) ((doubledLineEquiv P Q).symm (some f)) ↔
      IsHardLine S (P ++₁ Q) f := by unfold IsHardLine; rw [hc]
  by_cases hs : IsHardLine S (P ++₁ Q) f
  · simp only [ite_eq_left hs, ite_eq_left (hg.mpr hs)]
  · simp only [ite_eq_right hs, ite_eq_right (mt hg.mp hs)]

/-- The exponent, the means and the pairings in the limit are the same in both words. The values for
a line depend only on its vector. -/
theorem pairings_doubled (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ) :
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let r₂ := insertZeroLine P.length r
    leadingExponent S w₂ t (fun e => r₂ e) = leadingExponent S w t (fun e => r e) ∧
    (∀ e₂ e, lineVector w₂ e₂ = lineVector w e →
      leadingMean S w₂ t (fun f => r₂ f) e₂ = leadingMean S w t (fun f => r f) e) ∧
    (∀ e₂ e f₂ f, lineVector w₂ e₂ = lineVector w e → lineVector w₂ f₂ = lineVector w f →
      innerPairing S w₂ t (fun g => r₂ g) e₂ f₂ = innerPairing S w t (fun g => r g) e f ∧
      outerPairing S w₂ t (fun g => r₂ g) e₂ f₂ = outerPairing S w t (fun g => r g) e f) := by
  let w := P ++₁ Q
  let w₂ := P ++₂ Q
  let r₂ := insertZeroLine P.length r
  obtain ⟨hA, hsrc⟩ := leadingGram_doubled S P Q t r
  change leadingGram S w₂ t (fun g => r₂ g) = leadingGram S w t (fun g => r g) at hA
  change leadingSource S w₂ (fun g => r₂ g) = leadingSource S w (fun g => r g) at hsrc
  have hlp (a b : Photon → ℝ) :
      leadingPairing S w₂ t (fun g => r₂ g) a b = leadingPairing S w t (fun g => r g) a b := by
    unfold leadingPairing
    rw [hA]
  have hrow (f : Fin (lineCount w)) : lineVector w₂ ((doubledLineEquiv P Q).symm (some f)) =
      lineVector w f := by
    have hc := photonsOver_insert_old P (.unit :: Q) .unit (by simp) f
    funext i
    unfold lineVector
    rw [doubledLineEquiv_symm_some]
    simp only [w, w₂, List.append_assoc, List.cons_append, List.nil_append, hc]
  have hInn (e₂ e f₂ f : ℕ) (he : lineVector w₂ e₂ = lineVector w e) (hf : lineVector w₂ f₂ =
      lineVector w f) :
      innerPairing S w₂ t (fun g => r₂ g) e₂ f₂ = innerPairing S w t (fun g => r g) e f := by
    have he' : hardPart S w₂ e₂ = hardPart S w e := by unfold hardPart; rw [he]
    have hf' : hardPart S w₂ f₂ = hardPart S w f := by unfold hardPart; rw [hf]
    rw [innerPairing, innerPairing, hlp, he', hf']
  have hzero : r₂ (newLine P Q) = 0 := by simp [r₂, newLine, insertZeroLine]
  have hr (f : Fin (lineCount w)) : r₂ ((doubledLineEquiv P Q).symm (some f)) = r f := by
    simp only [r₂, doubledLineEquiv_symm_some, insertZeroLine_lineAfterInsert]
  have hHat (e₂ e : ℕ) (he : lineVector w₂ e₂ = lineVector w e) :
      slowLine S w₂ t (fun g => r₂ g) e₂ = slowLine S w t (fun g => r g) e := by
    unfold slowLine
    rw [sum_doubled_lines]
    simp only [hzero, zero_mul, zero_smul, zero_add]
    congr 1
    · unfold slowPart; rw [he]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [hr, hInn _ _ _ _ he (hrow f)]
      unfold slowPart; rw [hrow]
  change leadingExponent S w₂ t (fun e => r₂ e) = leadingExponent S w t (fun e => r e) ∧ _ ∧ _
  refine ⟨by rw [leadingExponent, leadingExponent, hlp, hsrc], ?_, ?_⟩
  · intro e₂ e he
    have hsum :
        (∑ g : Fin (lineCount w₂), r₂ g * innerPairing S w₂ t (fun j => r₂ j) e₂ g) =
          ∑ g : Fin (lineCount w), r g * innerPairing S w t (fun j => r j) e g := by
      rw [sum_doubled_lines, hzero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hr, hInn _ _ _ _ he (hrow f)]
    unfold leadingMean
    rw [hsum, hlp, hHat _ _ he, hsrc]
  · intro e₂ e f₂ f he hf
    exact ⟨hInn _ _ _ _ he hf, by rw [outerPairing, outerPairing, hlp, hHat _ _ he, hHat _ _ hf]⟩

/-- The new line has no pairing through the hard photons. -/
theorem innerPairing_newLine {S : Finset Photon} {bp bq : List PhotonWord}
    (h : hardBlocks S (bp.flatten ++₁ bq.flatten) = bp ++ [.unit] :: bq)
    (t : Times) (r : ℕ → ℝ) (f : ℕ) :
    let P := bp.flatten
    let w₂ := P ++₂ bq.flatten
    let r₂ := insertZeroLine P.length r
    innerPairing S w₂ t (fun g => r₂ g) P.length f = 0 ∧
      innerPairing S w₂ t (fun g => r₂ g) f P.length = 0 := by
  dsimp only
  have hn := not_isHardLine_newLine h
  have hz : hardPart S (bp.flatten ++₂ bq.flatten) bp.flatten.length = 0 := by
    funext i
    by_cases hi : i ∈ S
    · have hi' : i ∉ photonsOver (bp.flatten ++₂ bq.flatten) bp.flatten.length :=
        fun hc => hn ⟨i, Finset.mem_inter.mpr ⟨hc, hi⟩⟩
      simp only [hardPart, lineVector, ite_eq_left hi, ite_eq_right hi', Pi.zero_apply]
    · simp only [hardPart, ite_eq_right hi, Pi.zero_apply]
  simp only [innerPairing, hz, leadingPairing, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
      and_self]

/-! ### The numbers of a closed piece of a trace -/

/-- The formal trace in dimension `d`. -/
abbrev traceIn (d : ℝ) := wordTrace d traceForm 1

/-- The factor of a line is `1` minus its slashed momentum. -/
theorem traceIn_prop (d m : ℝ) (a c : List (Factor ℝ)) :
    traceIn d (a ++ .prop m :: c) = traceIn d (a ++ c) - traceIn d (a ++ .site (.vec m) :: c) := by
  simp only [traceIn, wordTrace_eq_ev, ev_append, ev_site, ev_prop, one_mul]
  rw [sub_eq_add_neg, ← neg_one_mul, ← ev_mul, ← ev_add]
  congr 1
  funext l
  let X (k : List (Letter ℝ)) := QED.DimReg.FormalTrace.letterTrace d traceForm (l ++ k)
  let Y (k : List (Letter ℝ)) := QED.DimReg.FormalTrace.letterTrace d traceForm (l ++ .vec m :: k)
  change ev (fun k => X k - Y k) 1 c = ev X 1 c + -1 * ev Y 1 c
  calc
    _ = ev (fun k => X k + -1 * Y k) 1 c := by
      congr 1
      funext k
      ring
    _ = _ := by rw [ev_add, ev_mul]

/-- The trace is linear in the vector of a slash. -/
theorem traceIn_vec_mul (d c m : ℝ) (a b : List (Factor ℝ)) (h : PairedF (a ++ b)) :
    traceIn d (a ++ .site (.vec (c * m)) :: b) =
      c * traceIn d (a ++ .site (.vec m) :: b) := by
  simp only [traceIn, wordTrace_eq_ev, ev_append, ev_site, ← ev_mul]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  rw [letterTrace_add d (fun x y => by simp [traceForm, mul_comm]) l k
    (v₁ := m) (v₂ := m) (x := c) (y := 0) (fun y => by simp [traceForm, mul_assoc])
    (h.letters hl hk), zero_mul, add_zero]

/-- The trace of `γ_μ γ_μ` is `-4 d`. -/
private theorem traceIn_external_pair (d : ℝ) :
    traceIn d [externalFactor, .site (.idx 0)] = -(4 * d) := by
  simp [traceIn, externalFactor, wordTrace_eq_ev, ev_site, QED.DimReg.FormalTrace.ev_nil,
    QED.DimReg.FormalTrace.letterTrace, QED.DimReg.FormalTrace.pairing,
    QED.DimReg.FormalTrace.joined, mul_comm]

/-- **The two numbers of a closed piece** `l`, `r` of a trace, by traces of the piece alone: with
one letter between `l` and `r`, and without a letter. -/
theorem traceIn_closed_piece (d : ℝ) (hd : d ≠ 0)
    (l r : List (Factor ℝ)) (hn : ∀ x ∈ l ++ r, ∃ q, 2 ≤ q ∧ x = .site (.idx q))
    (hh : PairedF (l ++ r)) :
    (∀ (a b : List (Factor ℝ)) (z : Letter ℝ),
      (∀ q, countF q (l ++ r) ≠ 0 → countF q (a ++ .site z :: b) = 0) →
      PairedF (a ++ .site z :: b) →
      traceIn d (a ++ l ++ .site z :: r ++ b) =
        (traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) / (-(4 * d))) *
          traceIn d (a ++ .site z :: b)) ∧
    (∀ a b : List (Factor ℝ), (∀ q, countF q (l ++ r) ≠ 0 → countF q (a ++ b) = 0) →
      PairedF (a ++ b) →
      traceIn d (a ++ l ++ r ++ b) = (traceIn d (l ++ r) / 4) * traceIn d (a ++ b)) := by
  obtain ⟨⟨k, hk⟩, b, hb⟩ := wordTrace_closed_piece d l r (fun x hx => (hn x hx).imp fun _ h => h.2)
      hh
  have hzero : countF 0 (l ++ r) = 0 := by
    unfold countF
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hn x hx
    simp [show q ≠ 0 by omega]
  have hk' : traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) = k * (-(4 * d)) := by
    have ht := hk [externalFactor] [] (.idx 0)
      (fun q hq => by
        have hqn : 0 ≠ q := by
          rintro rfl
          exact hq hzero
        simp [externalFactor, countF_idx, hqn])
      (fun q => by
        by_cases hq : 0 = q <;> simp [externalFactor, countF_idx, hq])
    simp only [List.append_nil, List.cons_append] at ht
    change traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) =
      k * traceIn d [externalFactor, .site (.idx 0)] at ht
    rwa [traceIn_external_pair] at ht
  have hb' : traceIn d (l ++ r) = b * 4 := by
    have ht := hb [] [] (by simp) (by intro q; simp)
    simpa [traceIn, wordTrace_eq_ev, QED.DimReg.FormalTrace.ev_nil,
      QED.DimReg.FormalTrace.letterTrace] using ht
  rw [hk', hb', mul_div_cancel_right₀ _ (by positivity : (4 : ℝ) ≠ 0),
    mul_div_cancel_right₀ _ (neg_ne_zero.mpr (mul_ne_zero (by positivity) hd))]
  exact ⟨hk, hb⟩

/-- A closed piece around the factor of a line with the momentum `c * m`. -/
theorem traceIn_closed_piece_prop (d : ℝ) (hd : d ≠ 0)
    (l r a b : List (Factor ℝ)) (m c : ℝ)
    (hn : ∀ x ∈ l ++ r, ∃ q, 2 ≤ q ∧ x = .site (.idx q)) (hh : PairedF (l ++ r))
    (ha : PairedF (a ++ b)) (hsep : ∀ q, countF q (l ++ r) ≠ 0 → countF q (a ++ b) = 0) :
    let k₀ := traceIn d (l ++ r) / 4
    let k₁ := traceIn d ([externalFactor] ++ l ++ .site (.idx 0) :: r) / (-(4 * d))
    traceIn d (a ++ l ++ .prop (c * m) :: r ++ b) =
      k₀ * traceIn d (a ++ b) + (c * k₁) *
          (traceIn d (a ++ .prop m :: b) - traceIn d (a ++ b)) := by
  obtain ⟨hv, h₀⟩ := traceIn_closed_piece d hd l r hn hh
  have hv' := hv a b (.vec (c * m))
    (fun q hq => by simpa only [countF_append, countF_vec] using hsep q hq)
    (fun q => by simpa only [countF_append, countF_vec] using ha q)
  have ht := traceIn_prop d (c * m) (a ++ l) (r ++ b)
  simp only [List.append_assoc, List.cons_append] at ht hv' ⊢
  rw [ht]
  have h₀' := h₀ a b hsep ha
  simp only [List.append_assoc] at h₀'
  rw [h₀', hv', traceIn_vec_mul d c m a b ha, traceIn_prop d m a b]
  ring

/-! ### Pairings as sets of edges -/

/-- No edge is a loop, and no two edges meet. -/
def IsMatching {α : Type*} (E : Finset (Sym2 α)) : Prop :=
  (∀ a, s(a, a) ∉ E) ∧ ∀ a b c, s(a, b) ∈ E → s(a, c) ∈ E → b = c

/-- The other end of the edge at a line. A line without an edge is its own partner. -/
def partner {α : Type*} (E : Finset (Sym2 α)) (a : α) : α :=
  if h : ∃ b, s(a, b) ∈ E then h.choose else a

/-- The partner of a line is the other end of its edge. -/
theorem partner_of_mem {α : Type*} {E : Finset (Sym2 α)} (h : IsMatching E)
    {a b : α} (hab : s(a, b) ∈ E) : partner E a = b := by
  unfold partner
  have he : ∃ c, s(a, c) ∈ E := ⟨b, hab⟩
  rw [dite_eq_left he]
  exact h.2 a _ b he.choose_spec hab

/-- The edges of a matching from the partners. -/
theorem mem_iff_partner {α : Type*} {E : Finset (Sym2 α)} (h : IsMatching E)
    (a b : α) : s(a, b) ∈ E ↔ partner E a = b ∧ a ≠ b := by
  constructor
  · intro hab
    refine ⟨partner_of_mem h hab, ?_⟩
    rintro rfl
    exact h.1 a hab
  · rintro ⟨hm, hne⟩
    by_cases he : ∃ c, s(a, c) ∈ E
    · rw [partner, dite_eq_left he] at hm
      rw [← hm]
      exact he.choose_spec
    · rw [partner, dite_eq_right he] at hm
      exact (hne hm).elim

/-- The partner of the partner is the line itself. -/
theorem partner_involutive {α : Type*} {E : Finset (Sym2 α)} (h : IsMatching E) :
    Function.Involutive (partner E) := by
  intro a
  by_cases ha : partner E a = a
  · rw [ha, ha]
  · have he : s(a, partner E a) ∈ E := (mem_iff_partner h _ _).2 ⟨rfl, Ne.symm ha⟩
    rw [Sym2.eq_swap] at he
    exact partner_of_mem h he

/-- The first lines of the pairs of an involution. -/
def pairRepresentatives {N : ℕ} (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun i => i < σ i

/-- The pairs whose first lines are in `J`, as edges. -/
def edgesOfPairing {N : ℕ} (σ : Equiv.Perm (Fin N)) (J : Finset (Fin N)) :
    Finset (Sym2 (Fin N)) := J.image fun i => s(i, σ i)

/-- The edges from the involution and from the first lines. -/
theorem mem_edgesOfPairing {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : Function.Involutive σ)
    {J : Finset (Fin N)} (hJ : J ⊆ pairRepresentatives σ) (a b : Fin N) :
    s(a, b) ∈ edgesOfPairing σ J ↔ σ a = b ∧ min a b ∈ J := by
  constructor
  · intro hab
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hab
    have hlt : i < σ i := (Finset.mem_filter.mp (hJ hi)).2
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, by rwa [min_eq_left hlt.le]⟩
    · exact ⟨hσ i, by rwa [min_eq_right hlt.le]⟩
  · rintro ⟨rfl, hj⟩
    by_cases h : a ≤ σ a
    · rw [min_eq_left h] at hj
      exact Finset.mem_image.mpr ⟨a, hj, rfl⟩
    · rw [min_eq_right (le_of_not_ge h)] at hj
      exact Finset.mem_image.mpr ⟨σ a, hj, by rw [hσ a, Sym2.eq_swap]⟩

/-- The pairs of an involution are a matching. -/
theorem isMatching_edgesOfPairing {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : Function.Involutive σ) :
    IsMatching (edgesOfPairing σ (pairRepresentatives σ)) := by
  constructor
  · intro a ha
    obtain ⟨hs, hm⟩ := (mem_edgesOfPairing hσ Finset.Subset.rfl a a).mp ha
    simp [pairRepresentatives, hs] at hm
  · intro a b c hb hc
    exact ((mem_edgesOfPairing hσ Finset.Subset.rfl a b).mp hb).1.symm.trans
      ((mem_edgesOfPairing hσ Finset.Subset.rfl a c).mp hc).1

/-- There are as many edges as first lines. -/
theorem card_edgesOfPairing {N : ℕ} {σ : Equiv.Perm (Fin N)} {J : Finset (Fin N)}
    (hJ : J ⊆ pairRepresentatives σ) : (edgesOfPairing σ J).card = J.card := by
  unfold edgesOfPairing
  refine Finset.card_image_iff.mpr fun a ha b hb hab => ?_
  have ha' := (Finset.mem_filter.mp (hJ ha)).2
  have hb' := (Finset.mem_filter.mp (hJ hb)).2
  rcases Sym2.eq_iff.mp hab with ⟨h, _⟩ | ⟨h, h'⟩
  · exact h
  · rw [h'] at ha'
    rw [← h] at hb'
    exact (lt_asymm ha' hb').elim

/-- A pair is one of the edges if its first line is in `J`. -/
private theorem edge_mem_edgesOfPairing_iff {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : Function.Involutive σ) {J : Finset (Fin N)} (hJ : J ⊆ pairRepresentatives σ)
    {i : Fin N} (hi : i ∈ pairRepresentatives σ) : s(i, σ i) ∈ edgesOfPairing σ J ↔ i ∈ J := by
  rw [mem_edgesOfPairing hσ hJ, min_eq_left (Finset.mem_filter.mp hi).2.le]
  simp

/-- The partners of a matching give its edges back. -/
theorem edgesOfPairing_partner {N : ℕ} {E : Finset (Sym2 (Fin N))} (h : IsMatching E) :
    let σ := (partner_involutive h).toPerm
    edgesOfPairing σ (pairRepresentatives σ) = E := by
  dsimp only
  ext u
  induction u using Sym2.ind with
  | _ a b =>
    rw [mem_edgesOfPairing (partner_involutive h) Finset.Subset.rfl, mem_iff_partner h]
    change partner E a = b ∧ min a b ∈ pairRepresentatives (partner_involutive h).toPerm ↔
      partner E a = b ∧ a ≠ b
    refine and_congr_right fun he => ?_
    simp only [pairRepresentatives, Finset.mem_filter, Finset.mem_univ, true_and]
    change min a b < partner E (min a b) ↔ a ≠ b
    have hb : partner E b = a := by rw [← he, partner_involutive h]
    by_cases hab : a ≤ b
    · rw [min_eq_left hab]
      rw [he]
      exact (lt_iff_le_and_ne (a := a) (b := b)).trans (and_iff_right hab)
    · have hba : b < a := lt_of_not_ge hab
      simp [min_eq_right hba.le, hb, hba, hba.ne.symm]

/-- The edges of an involution give the involution back. -/
theorem partner_edgesOfPairing {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : Function.Involutive σ) :
    partner (edgesOfPairing σ (pairRepresentatives σ)) = σ := by
  funext a
  by_cases ha : σ a = a
  · unfold partner
    rw [dite_eq_right]
    · exact ha.symm
    · rintro ⟨b, hb⟩
      obtain ⟨rfl, hm⟩ := (mem_edgesOfPairing hσ Finset.Subset.rfl a b).mp hb
      simp [ha, pairRepresentatives] at hm
  · apply partner_of_mem (isMatching_edgesOfPairing hσ)
    rw [mem_edgesOfPairing hσ Finset.Subset.rfl a (σ a)]
    refine ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne (Ne.symm ha) with hl | hl
    · simp [min_eq_left hl.le, pairRepresentatives, hl]
    · simp [min_eq_right hl.le, pairRepresentatives, hσ a, hl]

/-- Every set of pairs comes from a set of first lines. -/
private theorem exists_edgesOfPairing_eq {N : ℕ} {σ : Equiv.Perm (Fin N)}
    {H : Finset (Sym2 (Fin N))}
    (hH : H ⊆ edgesOfPairing σ (pairRepresentatives σ)) :
    ∃ J ⊆ pairRepresentatives σ, edgesOfPairing σ J = H := by
  let J := (pairRepresentatives σ).filter (fun i => s(i, σ i) ∈ H)
  refine ⟨J, Finset.filter_subset _ _, Finset.Subset.antisymm ?_ ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hi).2
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hH hu)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hu⟩, rfl⟩

/-- A sum over sets of first lines is a sum over sets of pairs. -/
private theorem sum_powerset_edgesOfPairing {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : Function.Involutive σ) (np nl : ℕ) (T : Finset (Sym2 (Fin N)) → ℝ) :
    (∑ J ∈ (pairRepresentatives σ).powerset.filter (fun J => J.card + np = nl),
      T (edgesOfPairing σ J)) =
      ∑ H ∈ (edgesOfPairing σ (pairRepresentatives σ)).powerset.filter (fun H => H.card + np = nl),
          T H := by
  refine Finset.sum_bij (fun J _ => edgesOfPairing σ J) ?_ ?_ ?_ (by simp)
  · intro J hJ
    obtain ⟨hJs, hJc⟩ := Finset.mem_filter.mp hJ
    have hsub := Finset.mem_powerset.mp hJs
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_mono _ hsub), ?_⟩
    simpa only [card_edgesOfPairing hsub] using hJc
  · intro J hJ K hK h
    have hJs := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    have hKs := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    ext i
    by_cases hi : i ∈ pairRepresentatives σ
    · rw [← edge_mem_edgesOfPairing_iff hσ hJs hi, ← edge_mem_edgesOfPairing_iff hσ hKs hi, h]
    · simp [show i ∉ J from fun h => hi (hJs h), show i ∉ K from fun h => hi (hKs h)]
  · intro H hH
    obtain ⟨hHs, hHc⟩ := Finset.mem_filter.mp hH
    obtain ⟨J, hJ, he⟩ := exists_edgesOfPairing_eq (Finset.mem_powerset.mp hHs)
    refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ, ?_⟩, he⟩
    simpa [← he, card_edgesOfPairing hJ] using hHc

/-- **A sum over pairings with some chosen pairs is a sum over matchings with some chosen edges.**
-/
theorem sum_pairings_eq_sum_matchings (N np nl : ℕ)
    (T : Finset (Sym2 (Fin N)) → Finset (Sym2 (Fin N)) → ℝ) :
    (∑ σ ∈ pairings N,
      ∑ J ∈ (pairRepresentatives σ).powerset.filter (fun J => J.card + np = nl),
        T (edgesOfPairing σ (pairRepresentatives σ)) (edgesOfPairing σ J)) =
      ∑ E ∈ Finset.univ.filter IsMatching,
        ∑ H ∈ E.powerset.filter (fun H => H.card + np = nl), T E H := by
  refine Finset.sum_bij (fun σ _ => edgesOfPairing σ (pairRepresentatives σ)) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isMatching_edgesOfPairing (Finset.mem_filter.mp hσ).2⟩
  · intro σ hσ τ hτ he
    apply Equiv.ext
    intro i
    have hs := partner_edgesOfPairing (Finset.mem_filter.mp hσ).2
    have ht := partner_edgesOfPairing (Finset.mem_filter.mp hτ).2
    rw [he, ht] at hs
    exact congrFun hs.symm i
  · intro E hE
    have he := (Finset.mem_filter.mp hE).2
    refine ⟨(partner_involutive he).toPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact partner_involutive he
    · exact edgesOfPairing_partner he
  · intro σ hσ
    exact sum_powerset_edgesOfPairing (Finset.mem_filter.mp hσ).2 np nl
        (T (edgesOfPairing σ (pairRepresentatives σ)))

/-- A subset of a matching is a matching. -/
theorem IsMatching.mono {α : Type*} {H E : Finset (Sym2 α)}
    (hE : IsMatching E) (h : H ⊆ E) : IsMatching H :=
  ⟨fun a ha => hE.1 a (h ha), fun a b c hab hac => hE.2 a b c (h hab) (h hac)⟩

/-- The lines that have an edge. -/
def matchedLines {α : Type*} (E : Finset (Sym2 α)) : Finset α := E.biUnion Sym2.toFinset

/-- These lines are the ends of the edges. -/
theorem mem_matchedLines {α : Type*} {E : Finset (Sym2 α)} {a : α} :
    a ∈ matchedLines E ↔ ∃ b, s(a, b) ∈ E := by
  rw [matchedLines, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, ha⟩
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp ha)
    exact ⟨b, hu⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩

/-- A matching has two lines for each edge. -/
theorem card_matchedLines {α : Type*} {E : Finset (Sym2 α)} (h : IsMatching E) :
    (matchedLines E).card = 2 * E.card := by
  unfold matchedLines
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _e ∈ E, (2 : ℕ) := by
        refine Finset.sum_congr rfl fun u hu => Sym2.card_toFinset_of_not_isDiag u ?_
        induction u using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff]
          rintro rfl
          exact h.1 a hu
      _ = _ := by simp [Nat.mul_comm]
  · intro u hu v hv hne
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp ha)
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hb)
    exact hne (congrArg (Sym2.mk a) (h.2 a b c hu hv))

/-- The image under an injective map of the lines is a matching exactly if the set is one. -/
theorem isMatching_map {α β : Type*} (f : α ↪ β) (E : Finset (Sym2 α)) :
    IsMatching (E.map f.sym2Map) ↔ IsMatching E := by
  constructor
  · intro h
    have hm {u : Sym2 α} (hu : u ∈ E) : f.sym2Map u ∈ E.map f.sym2Map :=
      Finset.mem_map.mpr ⟨u, hu, rfl⟩
    refine ⟨fun a ha => h.1 (f a) (hm ha), fun a b c hb hc => ?_⟩
    exact f.injective (h.2 (f a) (f b) (f c) (hm hb) (hm hc))
  · intro h
    have hm {u : Sym2 β} (hu : u ∈ E.map f.sym2Map) := Finset.mem_map.mp hu
    constructor
    · intro a ha
      obtain ⟨u, hu, he⟩ := hm ha
      induction u using Sym2.ind with
      | _ x y =>
        change s(f x, f y) = s(a, a) at he
        obtain ⟨hx, hy⟩ := Sym2.eq_iff.mp he |>.elim id id
        obtain rfl := f.injective (hx.trans hy.symm)
        exact h.1 x hu
    · intro a b c hb hc
      have aux (z : β) (hz : s(a, z) ∈ E.map f.sym2Map) :
          ∃ x y, s(x, y) ∈ E ∧ f x = a ∧ f y = z := by
        obtain ⟨u, hu, he⟩ := hm hz
        induction u using Sym2.ind with
        | _ x y =>
          change s(f x, f y) = s(a, z) at he
          rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact ⟨x, y, hu, hx, hy⟩
          · exact ⟨y, x, Sym2.eq_swap ▸ hu, hy, hx⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := aux b hb
      obtain ⟨x', z, hxz, hx', hz⟩ := aux c hc
      obtain rfl := f.injective (hx.trans hx'.symm)
      rw [← hy, ← hz, h.2 x y z hxy hxz]

/-- A set of edges with all ends in the range of an embedding is an image under it. -/
theorem exists_map_eq {α β : Type*} (f : α ↪ β) (E : Finset (Sym2 β))
    (h : ∀ u ∈ E, ∀ b ∈ u, b ∈ Set.range f) : ∃ H : Finset (Sym2 α), H.map f.sym2Map = E := by
  let H := E.preimage f.sym2Map f.sym2Map.injective.injOn
  refine ⟨H, ?_⟩
  ext u
  constructor
  · rintro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_preimage.mp hv
  · intro hu
    induction u using Sym2.ind with
    | _ a b =>
      obtain ⟨x, hx⟩ := h _ hu a (Sym2.mem_mk_left a b)
      obtain ⟨y, hy⟩ := h _ hu b (Sym2.mem_mk_right a b)
      have he : f.sym2Map s(x, y) = s(a, b) := by change s(f x, f y) = _; rw [hx, hy]
      exact Finset.mem_map.mpr ⟨_, Finset.mem_preimage.mpr (he.symm ▸ hu), he⟩

/-! ### The lines of the block and the other lines -/

/-- The bound `card_innerPairs_le` for the number of hard pairs, for a matching. -/
private theorem card_hard_edges_le (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (t : Times) (ht : t ∈ orth Photon) (r : Fin (lineCount v) → ℝ) (hr : AllNonneg r)
    (H : Finset (Sym2 (Fin (lineCount v)))) (hH : IsMatching H)
    (hn : ∀ a b, s(a, b) ∈ H → innerPairing S v t r a b ≠ 0) :
    H.card + hardPhotonCount S v ≤ hardLineCount S v := by
  let σ := (partner_involutive hH).toPerm
  let J := pairRepresentatives σ
  have hσ : σ ∈ pairings (lineCount v) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, partner_involutive hH⟩
  have hJ : edgesOfPairing σ J = H := edgesOfPairing_partner hH
  have hnonzero (a : Fin (lineCount v)) (ha : a ∈ J) : innerPairing S v t r a (σ a) ≠ 0 :=
    hn a (σ a) (hJ ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hc : H.card = J.card := by
    rw [← hJ, card_edgesOfPairing (show J ⊆ pairRepresentatives σ from fun _ h => h)]
  rw [hc]
  exact (card_innerPairs_le S v hv t ht r hr σ hσ J (fun _ h => h) hnonzero).1

/-- The lines `p, …, p + k - 1` of the block. -/
def innerLine {k m N : ℕ} (p : ℕ) (hp : p ≤ m) (hN : N = k + m) : Fin k ↪ Fin N where
  toFun a := ⟨p + a, by have := a.isLt; omega⟩
  inj' a b h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The lines outside of the block. -/
def outerLine {k m N : ℕ} (p : ℕ) (hN : N = k + m) : Fin m ↪ Fin N where
  toFun a := ⟨lineAfterInsert p k a, by unfold lineAfterInsert; have := a.isLt; split <;> omega⟩
  inj' a b h := by
    apply Fin.ext
    have h' : lineAfterInsert p k a = lineAfterInsert p k b := congrArg Fin.val h
    unfold lineAfterInsert at h'
    split at h' <;> split at h' <;> omega

/-- The numbers of the lines of the block. -/
theorem mem_range_innerLine {k m N : ℕ} (p : ℕ) (hp : p ≤ m) (hN : N = k + m) (e : Fin N) :
    e ∈ Set.range (innerLine p hp hN) ↔ p ≤ e.val ∧ e.val < p + k := by
  constructor
  · rintro ⟨a, rfl⟩
    have := a.isLt
    change p ≤ p + a.val ∧ p + a.val < p + k
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨e.val - p, by omega⟩, Fin.ext ?_⟩
    change p + (e.val - p) = e.val
    omega

/-- The numbers of the lines outside. -/
theorem mem_range_outerLine {k m N : ℕ} (p : ℕ) (hp : p ≤ m) (hN : N = k + m)
    (e : Fin N) :
    e ∈ Set.range (outerLine p hN) ↔ e.val < p ∨ p + k ≤ e.val := by
  constructor
  · rintro ⟨a, rfl⟩
    change lineAfterInsert p k a < p ∨ p + k ≤ lineAfterInsert p k a
    unfold lineAfterInsert
    split <;> omega
  · intro h
    have he := e.isLt
    rcases h with h | h
    · exact ⟨⟨e.val, by omega⟩, Fin.ext (ite_eq_left h)⟩
    · have hh : ¬ e.val - k < p := by omega
      refine ⟨⟨e.val - k, by omega⟩, Fin.ext ?_⟩
      change lineAfterInsert p k (e.val - k) = e.val
      rw [lineAfterInsert, ite_eq_right hh]
      omega

/-- If a matching of `n` edges lies in a set of `2 n + 1` lines, exactly one of them has no edge. -/
private theorem existsUnique_unmatched {α : Type*} (E : Finset (Sym2 α)) (L : Finset α)
    (h : IsMatching E) (hL : matchedLines E ⊆ L) (hc : L.card = 2 * E.card + 1) :
    ∃! a, a ∈ L ∧ a ∉ matchedLines E := by
  have hcard := Finset.card_sdiff_add_card_eq_card hL
  rw [card_matchedLines h, hc] at hcard
  have h' : (L \ matchedLines E).card = 1 := by omega
  simpa only [Finset.mem_sdiff] using Finset.card_eq_one_iff_existsUnique.mp h'

/-- The edges with both ends in `L`. -/
def edgesInside {α : Type*} (L : Finset α) (H : Finset (Sym2 α)) :
    Finset (Sym2 α) := H.filter fun u => ∀ a ∈ u, a ∈ L

/-- The members of this set. -/
private theorem mem_edgesInside {α : Type*} {L : Finset α} {H : Finset (Sym2 α)}
    {u : Sym2 α} : u ∈ edgesInside L H ↔ u ∈ H ∧ ∀ a ∈ u, a ∈ L :=
  Finset.mem_filter

/-- These are some of the given edges. -/
private theorem edgesInside_subset {α : Type*} (L : Finset α) (H : Finset (Sym2 α)) :
    edgesInside L H ⊆ H := fun _ hu => (mem_edgesInside.mp hu).1

/-- **If the number of the hard edges is the largest possible one**, exactly one line of the block
has no hard edge in the block, and the hard edges outside have the largest possible number there.
Here `w` is the word without the block, with the same pairings outside. -/
theorem card_edgesInside_of_saturated (S S' : Finset Photon) (v w : PhotonWord)
    (hw : IsClosedCovered w) (t : Times) (ht : t ∈ orth Photon) (s : Fin (lineCount v) → ℝ)
    (r : Fin (lineCount w) → ℝ) (hr : AllNonneg r) (p k n : ℕ) (hp : p ≤ lineCount w)
    (hk : lineCount v = k + lineCount w) (hn : k + 1 = 2 * n)
    (hph : hardPhotonCount S v = n + hardPhotonCount S' w)
    (hlin : hardLineCount S v = k + hardLineCount S' w)
    (hcross : ∀ e < k, ∀ f < lineCount w, innerPairing S v t s (p + e) (lineAfterInsert p k f) = 0 ∧
      innerPairing S v t s (lineAfterInsert p k f) (p + e) = 0)
    (houter : ∀ a < lineCount w, ∀ b < lineCount w,
      innerPairing S v t s (lineAfterInsert p k a) (lineAfterInsert p k b) =
      innerPairing S' w t r a b)
    (H : Finset (Sym2 (Fin (lineCount v)))) (hH : IsMatching H)
    (hdegree : H.card + hardPhotonCount S v = hardLineCount S v)
    (hz : ∀ a b, s(a, b) ∈ H → innerPairing S v t s a b ≠ 0) :
    let L := Finset.univ.map (innerLine p hp hk)
    let H₀ := edgesInside L H
    H₀.card + 1 = n ∧ (H \ H₀).card + hardPhotonCount S' w = hardLineCount S' w ∧
      (∀ a ∈ matchedLines (H \ H₀), a ∉ L) ∧ ∃! a, a ∈ L ∧ a ∉ matchedLines H₀ := by
  let L := Finset.univ.map (innerLine p hp hk)
  let H₀ := edgesInside L H
  let H₁ := H \ H₀
  let o := outerLine p hk
  have hL (a : Fin (lineCount v)) : a ∈ L ↔ p ≤ a.val ∧ a.val < p + k := by
    rw [← mem_range_innerLine p hp hk]
    simp [L]
  have hOut (a : Fin (lineCount v)) : a ∉ L ↔ a ∈ Set.range o := by
    rw [hL, mem_range_outerLine p hp hk]
    omega
  have hNoMix (a b : Fin (lineCount v)) (hab : s(a, b) ∈ H) (ha : a ∈ L) : b ∈ L := by
    by_contra hb
    have ha' : a ∈ Set.range (innerLine p hp hk) :=
        (mem_range_innerLine p hp hk a).mpr ((hL a).mp ha)
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := (hOut b).mp hb
    exact hz _ _ hab (hcross i i.isLt j j.isLt).1
  have h₀ : H₀ ⊆ H := edgesInside_subset _ _
  have h₁ : H₁ ⊆ H := Finset.sdiff_subset
  have he (u : Sym2 (Fin (lineCount v))) (hu : u ∈ H₁) (a : Fin (lineCount v)) (ha : a ∈ u) :
      a ∈ Set.range o := by
    apply (hOut a).mp
    intro hLa
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
    have hHb := hNoMix a b (h₁ hu) hLa
    have hmem : s(a, b) ∈ H₀ :=
      mem_edgesInside.mpr ⟨h₁ hu, Sym2.ball.mpr ⟨hLa, hHb⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 hmem
  obtain ⟨K, hK⟩ := exists_map_eq o H₁ he
  have hKval : IsMatching K := (isMatching_map o K).mp (hK.symm ▸ (hH.mono h₁))
  have hKne (a b : Fin (lineCount w)) (hab : s(a, b) ∈ K) :
      innerPairing S' w t r a b ≠ 0 := by
    rw [← houter a a.isLt b b.isLt]
    have hmem : s(o a, o b) ∈ H₁ := hK ▸ Finset.mem_map.mpr ⟨_, hab, rfl⟩
    exact hz (o a) (o b) (h₁ hmem)
  have hbound := card_hard_edges_le S' w hw t ht r hr K hKval hKne
  have hCardK : K.card = H₁.card := by rw [← hK, Finset.card_map]
  rw [hCardK] at hbound
  have hLcard : L.card = k := by simp [L]
  have hsub : matchedLines H₀ ⊆ L := by
    intro a ha
    obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
    exact (mem_edgesInside.mp hb).2 a (Sym2.mem_mk_left a b)
  have hInside := Finset.card_le_card hsub
  have h₀val := hH.mono h₀
  rw [card_matchedLines h₀val, hLcard] at hInside
  have hsplit : H₁.card + H₀.card = H.card := Finset.card_sdiff_add_card_eq_card h₀
  have hc₀ : H₀.card + 1 = n := by omega
  have hc₁ : H₁.card + hardPhotonCount S' w = hardLineCount S' w := by omega
  refine ⟨hc₀, hc₁, ?_, existsUnique_unmatched H₀ L h₀val hsub (by omega)⟩
  intro a ha
  obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
  exact (hOut a).mpr (he _ hb _ (Sym2.mem_mk_left a b))

/-- The ends of these edges are in `L`. -/
private theorem matchedLines_edgesInside_subset {α : Type*} (L : Finset α) (H : Finset (Sym2 α)) :
    matchedLines (edgesInside L H) ⊆ L := by
  intro a ha
  obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
  exact (Finset.mem_filter.mp hb).2 a (Sym2.mem_mk_left a b)

/-- With fewer edges there are fewer ends. -/
theorem matchedLines_mono {α : Type*} {A B : Finset (Sym2 α)} (h : A ⊆ B) :
    matchedLines A ⊆ matchedLines B := by
  intro a ha
  obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
  exact mem_matchedLines.mpr ⟨b, h hb⟩

/-- The matching `E` with the hard edges `H`: exactly one line of the block `L` has no hard edge in
the block, and all other hard edges are outside. -/
def IsSaturatedOn {α : Type*} [DecidableEq α] (L : Finset α) (E H : Finset (Sym2 α)) : Prop :=
  IsMatching E ∧ H ⊆ E ∧
    (∃! a, a ∈ L ∧ a ∉ matchedLines (edgesInside L H)) ∧
    ∀ a ∈ matchedLines (H \ edgesInside L H), a ∉ L

/-- A matching `U` of all lines of the block except `e`, and a matching `V` that meets the block at
most in `e`, with hard edges `K` that do not meet the block. -/
def IsSplitAt {α : Type*} [DecidableEq α] (L : Finset α) (e : α)
    (U V K : Finset (Sym2 α)) : Prop :=
  e ∈ L ∧ IsMatching U ∧ IsMatching V ∧ K ⊆ V ∧ matchedLines U = L.erase e ∧
    (∀ a ∈ matchedLines V, a ∈ L → a = e) ∧ ∀ a ∈ matchedLines K, a ∉ L

/-- The two matchings have no line in common. -/
theorem IsSplitAt.disjoint_matchedLines {α : Type*} [DecidableEq α] {L : Finset α} {e : α}
    {U V K : Finset (Sym2 α)} (h : IsSplitAt L e U V K) :
    Disjoint (matchedLines U) (matchedLines V) := by
  rcases h with ⟨_, _, _, _, hU, hV, _⟩
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  rw [hU] at ha
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
  exact hne (hV a hb hmem)

/-- Sets of edges without common ends are disjoint. -/
theorem disjoint_of_disjoint_matchedLines {α : Type*} [DecidableEq α] {U V : Finset (Sym2 α)}
    (h : Disjoint (matchedLines U) (matchedLines V)) : Disjoint U V := by
  refine Finset.disjoint_left.mpr fun u hu hv => ?_
  induction u using Sym2.ind with
  | _ a b =>
    exact (Finset.disjoint_left.mp h) (mem_matchedLines.mpr ⟨b, hu⟩) (mem_matchedLines.mpr ⟨b, hv⟩)

/-- The union of two matchings without common ends is a matching. -/
theorem IsMatching.union {α : Type*} [DecidableEq α] {U V : Finset (Sym2 α)}
    (hU : IsMatching U) (hV : IsMatching V) (h : Disjoint (matchedLines U) (matchedLines V)) :
    IsMatching (U ∪ V) := by
  have hd := Finset.disjoint_left.mp h
  constructor
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (hU.1 a) (hV.1 a)
  · intro a b c hb hc
    rcases Finset.mem_union.mp hb with hb | hb <;> rcases Finset.mem_union.mp hc with hc | hc
    · exact hU.2 a b c hb hc
    · exact (hd (mem_matchedLines.mpr ⟨b, hb⟩) (mem_matchedLines.mpr ⟨c, hc⟩)).elim
    · exact (hd (mem_matchedLines.mpr ⟨c, hc⟩) (mem_matchedLines.mpr ⟨b, hb⟩)).elim
    · exact hV.2 a b c hb hc

/-- The hard edges in the block are `U`. -/
private theorem IsSplitAt.edgesInside_union {α : Type*} [DecidableEq α] {L : Finset α} {e : α}
    {U V K : Finset (Sym2 α)} (h : IsSplitAt L e U V K) :
    edgesInside L (U ∪ K) = U := by
  rcases h with ⟨_, _, _, _, hU, _, hK⟩
  have hUM : matchedLines U ⊆ L := by rw [hU]; exact Finset.erase_subset _ _
  refine Finset.Subset.antisymm ?_ ?_
  · intro u hu
    obtain ⟨hum, hloc⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp hum with hi | ho
    · exact hi
    · have ha : u.out.1 ∈ u := Sym2.out_fst_mem u
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp ha
      have hmb : u.out.1 ∈ matchedLines K := mem_matchedLines.mpr ⟨b, hb ▸ ho⟩
      exact (hK _ hmb (hloc _ ha)).elim
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, ?_⟩
    intro a ha
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
    exact hUM (mem_matchedLines.mpr ⟨b, hu⟩)

/-- The other edges are `V`, and the hard ones of them are `K`. -/
private theorem IsSplitAt.union_sdiff {α : Type*} [DecidableEq α] {L : Finset α} {e : α}
    {U V K : Finset (Sym2 α)} (h : IsSplitAt L e U V K) :
    (U ∪ V) \ U = V ∧ (U ∪ K) \ U = K := by
  have hd := disjoint_of_disjoint_matchedLines (IsSplitAt.disjoint_matchedLines h)
  have hk : K ⊆ V := h.2.2.2.1
  exact ⟨Finset.union_sdiff_cancel_left hd, Finset.union_sdiff_cancel_left (hd.mono_right hk)⟩

/-- The two matchings together have the property `IsSaturatedOn`. -/
theorem IsSplitAt.isSaturatedOn {α : Type*} [DecidableEq α] {L : Finset α} {e : α}
    {U V K : Finset (Sym2 α)} (h : IsSplitAt L e U V K) :
    IsSaturatedOn L (U ∪ V) (U ∪ K) := by
  have hd := IsSplitAt.disjoint_matchedLines h
  have hDiff := (IsSplitAt.union_sdiff h).2
  have hInt := IsSplitAt.edgesInside_union h
  rcases h with ⟨he, hU, hV, hsub, hl, -, hK⟩
  unfold IsSaturatedOn
  rw [hInt, hDiff, hl]
  refine ⟨IsMatching.union hU hV hd, Finset.union_subset_union_right hsub, ?_, hK⟩
  refine ⟨e, ⟨he, Finset.notMem_erase _ _⟩, ?_⟩
  intro a ha
  by_contra hne
  exact ha.2 (Finset.mem_erase.mpr ⟨hne, ha.1⟩)

/-- Every matching with this property comes from two matchings. -/
private theorem IsSaturatedOn.exists_isSplitAt {α : Type*} [DecidableEq α] {L : Finset α}
    {E H : Finset (Sym2 α)} (h : IsSaturatedOn L E H) :
    let U := edgesInside L H
    ∃ e, IsSplitAt L e U (E \ U) (H \ U) ∧ U ∪ (E \ U) = E ∧ U ∪ (H \ U) = H := by
  let U := edgesInside L H
  rcases h with ⟨hE, hHE, ⟨e, he, hu⟩, hOut⟩
  have hUH : U ⊆ H := Finset.filter_subset _ _
  have hUE : U ⊆ E := hUH.trans hHE
  refine ⟨e, ⟨he.1, hE.mono hUE, hE.mono Finset.sdiff_subset,
    Finset.sdiff_subset_sdiff_left U hHE, ?_, ?_, hOut⟩, ?_, ?_⟩
  · ext a
    constructor
    · intro ha
      refine Finset.mem_erase.mpr ⟨?_, matchedLines_edgesInside_subset L H ha⟩
      rintro rfl
      exact he.2 ha
    · intro ha
      obtain ⟨hna, ha⟩ := Finset.mem_erase.mp ha
      by_contra hmiss
      exact hna (hu a ⟨ha, hmiss⟩)
  · intro a ha hm
    apply hu a
    refine ⟨hm, ?_⟩
    intro hc
    obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
    obtain ⟨c, hc⟩ := mem_matchedLines.mp hc
    obtain ⟨hbE, hbU⟩ := Finset.mem_sdiff.mp hb
    have hbc := hE.2 a b c hbE (hUE hc)
    exact hbU (hbc.symm ▸ hc)
  · exact Finset.union_sdiff_of_subset hUE
  · exact Finset.union_sdiff_of_subset hUH

/-- **The sum over the matchings with the largest number of hard edges** is a sum over the open
line, the matching in the block and the matching outside. -/
theorem sum_isSaturatedOn_eq {α : Type*} [DecidableEq α] [Fintype α] (L : Finset α)
    (ok : Finset (Sym2 α) → Finset (Sym2 α) → Prop)
    (T : Finset (Sym2 α) → Finset (Sym2 α) → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Finset (Sym2 α) × Finset (Sym2 α) =>
      IsSaturatedOn L x.1 x.2 ∧ ok x.1 x.2), T x.1 x.2) =
      ∑ x ∈ Finset.univ.filter (fun x : α × Finset (Sym2 α) × Finset (Sym2 α) × Finset (Sym2 α) =>
        IsSplitAt L x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ ok (x.2.1 ∪ x.2.2.1) (x.2.1 ∪ x.2.2.2)),
        T (x.2.1 ∪ x.2.2.1) (x.2.1 ∪ x.2.2.2) := by
  symm
  refine Finset.sum_bij (fun x _ => (x.2.1 ∪ x.2.2.1, x.2.1 ∪ x.2.2.2)) ?_ ?_ ?_ (by simp)
  · rintro ⟨e, U, V, K⟩ hx
    obtain ⟨hs, hok⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsSplitAt.isSaturatedOn hs, hok⟩
  · rintro ⟨e, U, V, K⟩ hx ⟨e', U', V', K'⟩ hy he
    have hs : IsSplitAt L e U V K := (Finset.mem_filter.mp hx).2.1
    have hs' : IsSplitAt L e' U' V' K' := (Finset.mem_filter.mp hy).2.1
    obtain ⟨heV, heK⟩ := Prod.mk.inj he
    have hU : U = U' := by
      rw [← IsSplitAt.edgesInside_union hs, ← IsSplitAt.edgesInside_union hs', heK]
    subst U'
    have hV := (IsSplitAt.union_sdiff hs).1
    have hV' := (IsSplitAt.union_sdiff hs').1
    have hK := (IsSplitAt.union_sdiff hs).2
    have hK' := (IsSplitAt.union_sdiff hs').2
    have hv : V = V' := by rw [← hV, ← hV', heV]
    have hk : K = K' := by rw [← hK, ← hK', heK]
    subst V'
    subst K'
    have hn : e' ∉ matchedLines U := by rw [hs'.2.2.2.2.1]; exact Finset.notMem_erase _ _
    have hEe : e' = e := by
      by_contra hne
      apply hn
      rw [hs.2.2.2.2.1]
      exact Finset.mem_erase.mpr ⟨hne, hs'.1⟩
    subst e'
    rfl
  · rintro ⟨E, H⟩ hEH
    obtain ⟨hg, hok⟩ := (Finset.mem_filter.mp hEH).2
    obtain ⟨e, hs, he, hh⟩ := IsSaturatedOn.exists_isSplitAt hg
    let U := edgesInside L H
    refine ⟨(e, U, E \ U, H \ U), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ?_⟩, ?_⟩
    · change ok (U ∪ (E \ U)) (U ∪ (H \ U))
      exact he.symm ▸ hh.symm ▸ hok
    · exact Prod.ext he hh

/-! ### The factors of a word for given factors of the lines -/

/-- The factors of the points of a word from the last point to the first. Before the factors of
point `k` stand those of the line after it, `f (j + k)`. -/
def factorsWithLines (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (j : ℕ) (v : PhotonWord) :
    List (Factor ℝ) :=
  (List.ofFn fun k : Fin v.length => f (j + k.val) ++ pointFactors pr ki (v.get k)).reverse.flatten

/-- The word without points has no factors. -/
@[simp] theorem factorsWithLines_nil (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (j : ℕ) :
    factorsWithLines pr ki f j [] = [] := rfl

/-- The first point stands last. -/
theorem factorsWithLines_cons (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (j : ℕ)
    (x : Point 4) (v : PhotonWord) :
    factorsWithLines pr ki f j (x :: v) =
        factorsWithLines pr ki f (j + 1) v ++ f j ++ pointFactors pr ki x := by
  unfold factorsWithLines
  simp only [List.length_cons, List.ofFn_succ, List.reverse_cons, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, Fin.val_zero, Nat.add_zero,
    List.get_cons_zero, Fin.val_succ]
  simp only [← Nat.add_assoc, Nat.add_right_comm, List.append_assoc, List.get_eq_getElem,
    Fin.val_succ, List.getElem_cons_succ]

/-- The factors of two words, the second word first. -/
theorem factorsWithLines_append (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (j : ℕ)
    (v w : PhotonWord) :
    factorsWithLines pr ki f j (v ++ w) =
        factorsWithLines pr ki f (j + v.length) w ++ factorsWithLines pr ki f j v := by
  induction v generalizing j with
  | nil => simp
  | cons x v ih =>
    simp only [List.cons_append, factorsWithLines_cons, ih, List.length_cons, List.append_assoc]
    rw [Nat.add_right_comm j 1 v.length]
    rfl

/-- Only the factors of the lines of the word matter. -/
theorem factorsWithLines_congr (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ))
    (j : ℕ) (v : PhotonWord) (h : ∀ i, j ≤ i → i < j + v.length → f i = g i) :
    factorsWithLines pr ki f j v = factorsWithLines pr ki g j v := by
  unfold factorsWithLines
  congr 2
  apply congrArg List.ofFn
  funext k
  rw [h (j + k.val) (by omega) (by have := k.isLt; omega)]

/-- The factors after the last point stand first. -/
theorem factorsWithLines_last (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (j : ℕ)
    (v : PhotonWord) (hv : v ≠ []) :
    factorsWithLines pr ki f j v =
      f (j + lineCount v) ++ factorsWithLines pr ki (fun k => if k <
          j + lineCount v then f k else []) j v := by
  induction v generalizing j with
  | nil => exact (hv rfl).elim
  | cons x v ih =>
    rw [factorsWithLines_cons, factorsWithLines_cons]
    by_cases h : v = []
    · subst v
      simp [lineCount]
    · have hlen : 1 ≤ v.length := List.length_pos_iff.mpr h
      have he : j + lineCount (x :: v) = (j + 1) + lineCount v := by simp [lineCount]; omega
      have hj : j < j + lineCount (x :: v) := by simp [lineCount]; omega
      rw [he, ih _ h, List.append_assoc]
      simp only [← he, ite_eq_left hj, List.append_assoc]

/-- The factors of a word for a pairing in this form. -/
theorem wordFactorsWithMeans_eq (v : PhotonWord) (pr ki : Letter ℝ) (m : ℕ → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) :
    wordFactorsWithMeans v pr ki m σ = factorsWithLines pr ki
      (fun i => if h : i < lineCount v then
        [if σ ⟨i,h⟩ = ⟨i,h⟩ then .prop (m i)
         else .site (.idx (6 + (min (⟨i,h⟩ : Fin (lineCount v)) (σ ⟨i,h⟩)).val))]
        else []) 0 v := by
  simp only [wordFactorsWithMeans, factorsWithLines, Nat.zero_add]

/-- The indices in the factors of the points and of the lines. -/
theorem countF_factorsWithLines (q : ℕ) (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ))
    (j : ℕ) (v : PhotonWord) :
    countF q (factorsWithLines pr ki f j v) =
      countF q (v.flatMap (pointFactors pr ki)) +
        ∑ k ∈ Finset.range v.length, countF q (f (j + k)) := by
  induction v generalizing j with
  | nil => simp
  | cons x v ih =>
    simp only [factorsWithLines_cons, List.flatMap_cons, countF_append, ih, List.length_cons,
      Finset.sum_range_succ', Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    omega

/-- Two families of different names above the names of the photons differ by an injective change of
names. -/
theorem exists_rename {α : Type*} (E : Finset α) (a b : α → ℕ)
    (ha : Set.InjOn a E) (hb : Set.InjOn b E)
    (ha6 : ∀ x ∈ E, 6 ≤ a x) (hb6 : ∀ x ∈ E, 6 ≤ b x) :
    ∃ ρ : ℕ → ℕ, ρ.Injective ∧ (∀ i < 6, ρ i = i) ∧ ∀ x ∈ E, ρ (a x) = b x := by
  let M := 6 + E.sup b
  have hM : 6 ≤ M := by omega
  have hbM (x : α) (hx : x ∈ E) : b x < M := by
    have := Finset.le_sup (f := b) hx
    dsimp [M]
    omega
  let seen (i : ℕ) := ∃ x ∈ E, a x = i
  let ρ (i : ℕ) := if i < 6 then i else
    if h : seen i then b h.choose else M + i
  have hSmall (i : ℕ) (hi : i < 6) : ρ i = i := by simp [ρ, hi]
  have hLarge (i : ℕ) (hi : ¬ i < 6) : 6 ≤ ρ i := by
    unfold ρ
    rw [ite_eq_right hi]
    split
    · exact hb6 _ (Exists.choose_spec ‹seen i›).1
    · omega
  have hSeen (i : ℕ) (hi : ¬ i < 6) (hs : seen i) : ρ i = b hs.choose := by
    simp only [ρ, ite_eq_right hi, dite_eq_left hs]
  have hNew (i : ℕ) (hi : ¬ i < 6) (hs : ¬seen i) : ρ i = M + i := by
    simp only [ρ, ite_eq_right hi, dite_eq_right hs]
  refine ⟨ρ, ?_, hSmall, ?_⟩
  · intro i j h
    by_cases hi : i < 6
    · by_cases hj : j < 6
      · rwa [hSmall i hi, hSmall j hj] at h
      · have := hLarge j hj
        rw [hSmall i hi] at h
        omega
    · by_cases hj : j < 6
      · have := hLarge i hi
        rw [hSmall j hj] at h
        omega
      · by_cases his : seen i
        · have hbi := hbM his.choose his.choose_spec.1
          rw [hSeen i hi his] at h
          by_cases hjs : seen j
          · rw [hSeen j hj hjs] at h
            have hxy := hb his.choose_spec.1 hjs.choose_spec.1 h
            rw [← his.choose_spec.2, ← hjs.choose_spec.2, hxy]
          · rw [hNew j hj hjs] at h
            omega
        · rw [hNew i hi his] at h
          by_cases hjs : seen j
          · have hbj := hbM hjs.choose hjs.choose_spec.1
            rw [hSeen j hj hjs] at h
            omega
          · rw [hNew j hj hjs] at h
            omega
  · intro x hx
    have hax : ¬ a x < 6 := Nat.not_lt.mpr (ha6 x hx)
    have hx' : seen (a x) := ⟨x, hx, rfl⟩
    rw [hSeen _ hax hx', ha hx'.choose_spec.1 hx hx'.choose_spec.2]

/-- The factors of a word with one more point. -/
theorem factorsWithLines_insert (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ))
    (P Q : PhotonWord) (x : Point 4)
    (h : ∀ i < (P ++ Q).length, g (lineAfterInsert P.length 1 i) = f i) :
    factorsWithLines pr ki g 0 (P ++ x :: Q) =
      factorsWithLines pr ki f P.length Q ++ g P.length ++ pointFactors pr ki x ++ factorsWithLines
          pr ki f 0 P := by
  have hQ : factorsWithLines pr ki g (P.length + 1) Q = factorsWithLines pr ki f P.length Q := by
    unfold factorsWithLines
    congr 2
    apply congrArg List.ofFn
    funext i
    have hi : P.length + i.val < (P ++ Q).length := by
      rw [List.length_append]
      have := i.isLt
      omega
    have hup : lineAfterInsert P.length 1 (P.length + i.val) = P.length + 1 + i.val := by
      unfold lineAfterInsert
      rw [ite_eq_right (by omega)]
      omega
    rw [← hup, h _ hi]
  have hP : factorsWithLines pr ki g 0 P = factorsWithLines pr ki f 0 P := by
    refine factorsWithLines_congr pr ki g f 0 P fun i _ hi => ?_
    have hi' : i < (P ++ Q).length := by simp only [List.length_append]; omega
    have hpos : i < P.length := by omega
    simpa only [lineAfterInsert, ite_eq_left hpos] using h i hi'
  simp only [factorsWithLines_append, Nat.zero_add, factorsWithLines_cons, hQ, hP,
      List.append_assoc]

/-- A unit point whose line has no factor gives no factor. -/
theorem factorsWithLines_insert_unit (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ))
    (P Q : PhotonWord) (h : ∀ i < (P ++ Q).length, g (lineAfterInsert P.length 1 i) = f i)
    (hg : g P.length = []) :
    factorsWithLines pr ki g 0 (P ++ .unit :: Q) = factorsWithLines pr ki f 0 (P ++ Q) := by
  rw [factorsWithLines_insert pr ki f g P Q .unit h, hg, factorsWithLines_append]
  simp [pointFactors]

/-- **The factors of the word with the block, and of the word with two unit points in its place**,
between the same outer factors. -/
theorem factorsWithLines_block (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ))
    (F : List (Factor ℝ)) (P B Q : PhotonWord) (hB : B ≠ [])
    (hp : ∀ i < P.length, f i = g i)
    (hq : ∀ i < Q.length, f (P.length + B.length + i) = g (P.length + 2 + i))
    (hr : f (P.length + lineCount B) = g (P.length + 1)) :
    let a := F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1)
    let c := factorsWithLines pr ki g 0 P
    (F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q) =
      a ++ factorsWithLines pr ki (fun k => if k <
          P.length + lineCount B then f k else []) P.length B ++ c) ∧
      (F ++ factorsWithLines pr ki g 0 (P ++₂ Q) = a ++ g P.length ++ c) := by
  have hP : factorsWithLines pr ki f 0 P = factorsWithLines pr ki g 0 P :=
    factorsWithLines_congr pr ki f g 0 P (fun i _ hi => hp i (by omega))
  have hQ : factorsWithLines pr ki f (P.length + B.length) Q =
      factorsWithLines pr ki g (P.length + 2) Q := by
    unfold factorsWithLines
    congr 2
    apply congrArg List.ofFn
    funext i
    rw [hq i i.isLt]
  have hu : factorsWithLines pr ki g P.length [.unit, .unit] = g (P.length + 1) ++ g P.length := by
    simp [factorsWithLines_cons, pointFactors]
  constructor
  · simp only [← List.append_assoc, factorsWithLines_append, List.length_append, Nat.zero_add]
    rw [hP, hQ, factorsWithLines_last pr ki f P.length B hB, hr]
    simp only [List.append_assoc]
  · simp only [factorsWithLines_append, List.length_cons, List.length_nil, Nat.zero_add, hu,
      List.append_assoc]

/-- The factors of a word around one of its lines. -/
theorem factorsWithLines_split (pr ki : Letter ℝ) (f : ℕ → List (Factor ℝ)) (p : ℕ)
    (L R : PhotonWord) (hL : L ≠ []) :
    factorsWithLines pr ki f p (L ++ R) =
        factorsWithLines pr ki f (p + L.length) R ++ f (p + lineCount L) ++
      factorsWithLines pr ki (fun k => if k < p + lineCount L then f k else []) p L := by
  rw [factorsWithLines_append, factorsWithLines_last pr ki f p L hL, List.append_assoc]

end

end QED.FourLoop.GroupV.Word.Matching

end
