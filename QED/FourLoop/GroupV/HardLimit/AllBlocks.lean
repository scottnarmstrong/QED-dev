/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.BlockPoint
public import QED.FourLoop.GroupV.HardLimit.BlockClosed

/-!
# The limit of the integrand of a word with all its hard blocks

`limitIntegrand_eq_sum`: the limit is a finite sum of coefficients times limits for words without
hard photons (`limitTerms`), and these are the integrands of the words (`limitIntegrand_empty`). The
proof replaces the blocks one after the other: a block with one other point by
`limitIntegrand_block_of_loose`, a block without other points by `limitIntegrand_block_of_closed`. A
word with a block that has two other points has the limit zero.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### Words without hard photons -/

/-- A photon that does not belong to the word is over none of its lines. -/
private theorem lineVector_of_not_mem {v : PhotonWord} {i : Photon} (hi : Point.photon i ∉ v)
    (e : ℕ) : lineVector v e i = 0 := by
  have hn : Point.photon i ∉ v.take (e + 1) := fun h => hi (List.mem_of_mem_take h)
  simp [lineVector, photonsOver, List.count_eq_zero_of_not_mem hn]

/-- If no hard photon belongs to the word, the leading Gaussian data are the Gaussian data of the
word. -/
private theorem leading_of_no_hard {S : Finset Photon} {v : PhotonWord}
    (h : ∀ i ∈ S, Point.photon i ∉ v) (t : Times) (s : Fin (lineCount v) → ℝ) :
    hardPhotonCount S v = 0 ∧ hardLineCount S v = 0 ∧ leadingGram S v t s = gram v t s ∧
    leadingExponent S v t s = exponent v t s ∧ (∀ e : Fin (lineCount v), leadingMean S v t s e =
        lineMean v t s e) ∧
    ∀ e f : ℕ, outerPairing S v t s e f = gramInv v t s (lineVector v e) (lineVector v f) := by
  have hslow (e : ℕ) : ¬ IsHardLine S v e := by
    rintro ⟨i, hi⟩
    obtain ⟨hc, hS⟩ := Finset.mem_inter.mp hi
    simpa [lineVector, hc] using lineVector_of_not_mem (h i hS) e
  have hph : S ∩ photonsOf v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hS, hv⟩ := Finset.mem_inter.mp hi
    exact h i hS (by simpa [photonsOf] using hv)
  have hhin (e : ℕ) : hardPart S v e = 0 := by
    funext i
    by_cases hi : i ∈ S
    · simp [hardPart, hi, lineVector_of_not_mem (h i hi)]
    · simp [hardPart, hi]
  have hin0 (e f : ℕ) : innerPairing S v t s e f = 0 := by
    simp [innerPairing, hhin, leadingPairing]
  have hhat (e : ℕ) : slowLine S v t s e = lineVector v e := by
    simp only [slowLine, hin0, mul_zero, zero_smul, Finset.sum_const_zero, sub_zero]
    funext i
    by_cases hi : i ∈ S
    · simp [slowPart, hi, lineVector_of_not_mem (h i hi)]
    · simp [slowPart, hi]
  have hlead : leadingGram S v t s = gram v t s := by simp [leadingGram, gram, hslow]
  have hsrc : leadingSource S v s = source v s := by simp [leadingSource, source, hslow]
  refine ⟨by simp [hardPhotonCount, hph], by simp [hardLineCount, hslow], hlead, ?_, ?_, ?_⟩
  · simp [leadingExponent, exponent, hsrc, leadingPairing, gramInv, hlead]
  · intro e
    simp [leadingMean, lineMean, hin0, hhat, hsrc, leadingPairing, gramInv, hlead]
  · intro e f
    simp [outerPairing, hhat, leadingPairing, gramInv, hlead]

/-- If no hard photon belongs to the word, the limit is the integrand of the word. -/
private theorem limitIntegrand_of_no_hard {S : Finset Photon} {v : PhotonWord}
    (h : ∀ i ∈ S, Point.photon i ∉ v) (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (s : ℕ → ℝ) :
    limitIntegrand S v d t F pr ki (fun e => s e) =
      (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v * slowIntegrand v d t F pr ki s := by
  obtain ⟨hnPh, hnLine, hlead, hQ, hm, slowPart⟩ :=
    leading_of_no_hard h t (fun e => s e)
  have hs (σ : Equiv.Perm (Fin (lineCount v))) :
      wordFactorsWithMeans v pr ki (leadingMean S v t (fun e => s e)) σ =
        wordFactors v pr ki t 1 (fun e => s e) σ := by
    unfold wordFactorsWithMeans wordFactors
    congr 2
    apply List.ofFn_inj.mpr
    funext k
    by_cases hk : k.val < lineCount v
    · simp [hk, lineNumerator, hm (⟨k.val, hk⟩ : Fin (lineCount v))]
    · simp [hk]
  have hJ (E : Finset (Fin (lineCount v))) :
      E.powerset.filter (fun J => J.card + hardPhotonCount S v = hardLineCount S v) = {∅} := by
    ext J
    simp [hnPh, hnLine]
    rintro rfl
    exact Finset.empty_subset _
  simp only [limitIntegrand, hlead, hQ, hJ, Finset.sum_singleton, Finset.prod_empty,
      Finset.sdiff_empty,
    one_mul, slowPart, hs, Finset.prod_filter, slowIntegrand, gaussianWeight, one_pow, sub_self,
        mul_zero, zero_add,
    traceMoment]
  exact mul_assoc _ _ _

/-- Without hard photons the limit is the integrand of the word, times the photon parameters and the
sign. -/
theorem limitIntegrand_empty :
    ∀ v d t F pr ki, ∀ s : ℕ → ℝ,
      limitIntegrand ∅ v d t F pr ki (fun e => s e) =
        (∏ i ∈ photonsOf v, t i) * (-1) ^ lineCount v * slowIntegrand v d t F pr ki s := by
  intro v d t F pr ki s
  exact limitIntegrand_of_no_hard (by simp) d t F pr ki s

/-! ### Blocks and their replacement -/

/-- A hard photon has exactly one end in this part of the word. -/
def HasOpenPhoton (S : Finset Photon) (w : PhotonWord) : Prop :=
  ∃ i ∈ S, w.count (.photon i) = 1

/-- A nonempty part of a word that is one block: a hard photon is open after each of its points
except the last one. -/
def IsSingleBlock (S : Finset Photon) (B : PhotonWord) : Prop :=
  B ≠ [] ∧ ¬ HasOpenPhoton S B ∧
    ∀ k, 0 < k → k < B.length → HasOpenPhoton S (B.take k)

/-- If no hard photon is open after the first part, the open photons are those of the second part.
-/
private theorem hasOpenPhoton_append_iff {S : Finset Photon} {p u : PhotonWord}
    (hp : ¬ HasOpenPhoton S p) (hc : ∀ i : Photon, (p ++ u).count (.photon i) ≤ 2) :
    HasOpenPhoton S (p ++ u) ↔ HasOpenPhoton S u := by
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have hpre : p.count (.photon i) ≠ 1 := fun h => hp ⟨i, hi, h⟩
  have hb := hc i
  simp only [List.count_append] at hb ⊢
  omega

/-- The blocks from a position on: together they are the rest of the word, and each is a single
block. -/
private theorem blocksFrom_spec (S : Finset Photon) (p cur xs : PhotonWord)
    (hp : ¬ HasOpenPhoton S p) (hc : ∀ i : Photon, ((p ++ cur) ++ xs).count (.photon i) ≤ 2)
    (he : ¬ HasOpenPhoton S ((p ++ cur) ++ xs))
    (ho : ∀ k, 0 < k → k ≤ cur.length → HasOpenPhoton S (cur.take k)) :
    let bs := blocksFrom S (p ++ cur) cur xs
    bs.flatten = cur ++ xs ∧ ∀ B ∈ bs, IsSingleBlock S B := by
  induction xs generalizing p cur with
  | nil =>
    by_cases h : cur = []
    · simp [blocksFrom, h]
    · have hh : ¬ HasOpenPhoton S cur :=
        (hasOpenPhoton_append_iff hp (by simpa using hc)).not.mp (by simpa using he)
      simpa [blocksFrom, h] using show IsSingleBlock S cur from
        ⟨h, hh, fun k hk hkc => ho k hk hkc.le⟩
  | cons x xs ih =>
    let B := cur ++ [x]
    have hd : (p ++ cur) ++ [x] = p ++ B := by simp [B, List.append_assoc]
    have htail : ((p ++ B) ++ xs) = ((p ++ cur) ++ x :: xs) := by
      simp [B, List.append_assoc]
    have hc' : ∀ i : Photon, (p ++ B).count (.photon i) ≤ 2 := by
      intro i
      have hb : ((p ++ B) ++ xs).count (.photon i) ≤ 2 := by rw [htail]; exact hc i
      rw [List.count_append] at hb
      omega
    have hproper (k : ℕ) (hk : 0 < k) (hB : k < B.length) : HasOpenPhoton S (B.take k) := by
      have hle : k ≤ cur.length := by simp [B] at hB; omega
      rw [show B.take k = cur.take k from List.take_append_of_le_length hle]
      exact ho k hk hle
    change (blocksFrom S (p ++ cur) cur (x :: xs)).flatten = cur ++ x :: xs ∧
      ∀ A ∈ blocksFrom S (p ++ cur) cur (x :: xs), IsSingleBlock S A
    rw [blocksFrom, hd]
    by_cases hB : HasOpenPhoton S (p ++ B)
    · have hlo (k : ℕ) (hk : 0 < k) (hle : k ≤ B.length) : HasOpenPhoton S (B.take k) := by
        rcases hle.lt_or_eq with hlt | rfl
        · exact hproper k hk hlt
        · simpa using (hasOpenPhoton_append_iff hp hc').mp hB
      have hr := ih p B hp (by rwa [htail]) (by rwa [htail]) hlo
      have htest := hB
      unfold HasOpenPhoton at htest
      simp only [ite_eq_left htest]
      simpa only [B, List.append_assoc, List.singleton_append] using hr
    · have hlocal : IsSingleBlock S B :=
        ⟨by simp [B], (hasOpenPhoton_append_iff hp hc').not.mp hB, hproper⟩
      have hr := ih (p ++ B) [] hB (by simpa [htail] using hc)
        (by simpa [htail] using he) (by intro k h₁ h₂; simp at h₂; omega)
      simp only [List.append_nil, List.nil_append] at hr
      unfold HasOpenPhoton at hB
      simp only [ite_eq_right hB, List.flatten_cons]
      change (B ++ (blocksFrom S (p ++ B) [] xs).flatten = cur ++ x :: xs) ∧
        ∀ A ∈ B :: blocksFrom S (p ++ B) [] xs, IsSingleBlock S A
      rw [hr.1]
      refine ⟨by simp [B, List.append_assoc], ?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact hlocal
      · exact hr.2 A hA

/-- A part of the word that ends at the first position without open photons is the next block. -/
private theorem blocksFrom_append (S : Finset Photon) (done cur B tail : PhotonWord) (hn : B ≠ [])
    (he : ¬ HasOpenPhoton S (done ++ B))
    (ho : ∀ k, 0 < k → k < B.length → HasOpenPhoton S (done ++ B.take k)) :
    blocksFrom S done cur (B ++ tail) = (cur ++ B) :: blocksFrom S (done ++ B) [] tail := by
  induction B generalizing done cur with
  | nil => exact (hn rfl).elim
  | cons x B ih =>
    by_cases hb : B = []
    · subst B
      change blocksFrom S done cur (x :: tail) = _
      rw [blocksFrom]
      exact ite_eq_right he
    · have hx : HasOpenPhoton S (done ++ [x]) := by
        simpa using ho 1 (by decide) (by simpa using List.length_pos_of_ne_nil hb)
      have ho' (k : ℕ) (hk : 0 < k) (hlt : k < B.length) :
          HasOpenPhoton S ((done ++ [x]) ++ B.take k) := by
        simpa [List.append_assoc] using ho (k + 1) (by omega) (by simpa using hlt)
      change blocksFrom S done cur (x :: (B ++ tail)) = _
      unfold HasOpenPhoton at hx
      rw [blocksFrom, ite_eq_left hx, ih (done ++ [x]) (cur ++ [x]) hb
        (by simpa [List.append_assoc] using he) ho']
      simp [List.append_assoc]

/-- A word that is put together from single blocks has these blocks. -/
private theorem blocksFrom_flatten (S : Finset Photon) (p : PhotonWord) (bs : List PhotonWord)
    (hp : ¬ HasOpenPhoton S p) (hc : ∀ i : Photon, (p ++ bs.flatten).count (.photon i) ≤ 2)
    (hb : ∀ B ∈ bs, IsSingleBlock S B) :
    blocksFrom S p [] bs.flatten = bs := by
  induction bs generalizing p with
  | nil => simp [blocksFrom]
  | cons B bs ih =>
    have hB := hb B (List.mem_cons_self)
    have hcap (i : Photon) : (p ++ B).count (.photon i) ≤ 2 := by
      have h := hc i
      simp only [List.flatten_cons, List.count_append] at h ⊢
      omega
    have hclose : ¬ HasOpenPhoton S (p ++ B) := (hasOpenPhoton_append_iff hp hcap).not.mpr hB.2.1
    have hopen (k : ℕ) (hk : 0 < k) (hl : k < B.length) :
        HasOpenPhoton S (p ++ B.take k) := by
      apply (hasOpenPhoton_append_iff hp ?_).mpr (hB.2.2 k hk hl)
      intro i
      have ht := (List.take_sublist k B).count_le (.photon i)
      have hh := hcap i
      simp only [List.count_append] at hh ⊢
      omega
    rw [List.flatten_cons, blocksFrom_append S p [] B bs.flatten hB.1 hclose hopen, List.nil_append,
      ih (p ++ B) hclose (by simpa [List.append_assoc] using hc)]
    exact fun A hA => hb A (List.mem_cons_of_mem _ hA)

/-- The blocks of a word: together they are the word, and each is a single block. -/
theorem hardBlocks_spec {v : PhotonWord} (S : Finset Photon)
    (hv : ∀ i : Photon, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) :
    (hardBlocks S v).flatten = v ∧ ∀ B ∈ hardBlocks S v, IsSingleBlock S B := by
  have hc (i : Photon) : v.count (.photon i) ≤ 2 := (hv i).elim (by omega) (by omega)
  have he : ¬ HasOpenPhoton S v := by
    rintro ⟨i, _, hi⟩
    rcases hv i with h | h <;> omega
  simpa [hardBlocks] using blocksFrom_spec S [] [] v (by simp [HasOpenPhoton])
    (by simpa using hc) (by simpa using he) (by intro k h₁ h₂; simp at h₂; omega)

/-- The words that replace a block: its only other point, or one or two unit points. -/
private inductive IsReplacement (S : Finset Photon) (B : PhotonWord) : PhotonWord → Prop
  | point (x : Point 4) (h : loosePoints S B = [x]) : IsReplacement S B [x]
  | unit (h : loosePoints S B = []) : IsReplacement S B [.unit]
  | two (h : loosePoints S B = []) : IsReplacement S B [.unit, .unit]

/-- An end of a photon is a hard point if the photon is hard. -/
@[simp] private theorem isHardPoint_photon (S : Finset Photon) (i : Photon) :
    IsHardPoint S (.photon i) ↔ i ∈ S := by
  simp [IsHardPoint]

/-- The points that belong to no hard photon. -/
theorem count_loosePoints (S : Finset Photon) (B : PhotonWord) (i : Photon) :
    (loosePoints S B).count (.photon i) = if i ∈ S then 0 else B.count (.photon i) := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, List.count_eq_zero]
    simp [loosePoints, hi]
  · simp [loosePoints, hi]

/-- A replacement of a block has the points of the block that belong to no hard photon. -/
private theorem count_replacement {S : Finset Photon} {B R : PhotonWord} (hR : IsReplacement S B R)
    (i : Photon) : R.count (.photon i) = if i ∈ S then 0 else B.count (.photon i) := by
  cases hR with
  | point x hx => simpa only [hx] using count_loosePoints S B i
  | unit hx => simpa [hx] using count_loosePoints S B i
  | two hx => simpa [hx, List.count_cons] using count_loosePoints S B i

/-- Both ends of a hard photon are in the same block. -/
private theorem count_hardPhoton {S : Finset Photon} {a B c : PhotonWord} {i : Photon}
    (hcap : (a ++ B ++ c).count (.photon i) ≤ 2)
    (hB : IsSingleBlock S B) (hi : i ∈ S) (hmem : Point.photon i ∈ B) :
    B.count (.photon i) = 2 ∧ Point.photon i ∉ a ∧ Point.photon i ∉ c := by
  have hp := List.count_pos_iff.mpr hmem
  have hn : B.count (.photon i) ≠ 1 := fun h => hB.2.1 ⟨i, hi, h⟩
  simp only [List.count_append] at hcap
  refine ⟨by omega, List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩

/-- The number of ends of a photon in the first part of a word does not change by the replacement,
or drops from two to zero. -/
private theorem count_append_replacement {S : Finset Photon} {a B c R u : PhotonWord}
    (hB : IsSingleBlock S B) (hR : IsReplacement S B R) (hu : List.Sublist u c) (i : Photon)
    (hcap : (a ++ B ++ c).count (.photon i) ≤ 2) :
    (a ++ R ++ u).count (.photon i) = (a ++ B ++ u).count (.photon i) ∨
      ((a ++ R ++ u).count (.photon i) = 0 ∧ (a ++ B ++ u).count (.photon i) = 2) := by
  have hr := count_replacement hR i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at hr
    by_cases hb : Point.photon i ∈ B
    · obtain ⟨h₂, ha, hc⟩ := count_hardPhoton hcap hB hi hb
      have hnu : Point.photon i ∉ u := fun h => hc (hu.subset h)
      right
      simp [List.count_append, hr, h₂, List.count_eq_zero_of_not_mem ha,
        List.count_eq_zero_of_not_mem hnu]
    · left
      simp [List.count_append, hr, List.count_eq_zero_of_not_mem hb]
  · left
    rw [ite_eq_right hi] at hr
    simp [List.count_append, hr]

/-- After the replacement each photon has two ends or none. -/
private theorem count_replacement_eq {S : Finset Photon} {a B c R : PhotonWord}
    (hB : IsSingleBlock S B) (hR : IsReplacement S B R)
    (hc : ∀ i : Photon, (a ++ B ++ c).count (.photon i) = 0 ∨ (a ++ B ++ c).count (.photon i) = 2) :
    ∀ i : Photon, (a ++ R ++ c).count (.photon i) = 0 ∨ (a ++ R ++ c).count (.photon i) = 2 := by
  intro i
  have hcap : (a ++ B ++ c).count (.photon i) ≤ 2 := (hc i).elim (by omega) (by omega)
  rcases count_append_replacement hB hR (List.Sublist.refl c) i hcap with he | ⟨he, _⟩
  · rw [he]; exact hc i
  · exact Or.inl he

/-- The points of a concatenation up to a position in the second part. -/
private theorem take_length_add (a c : PhotonWord) (k : ℕ) :
    (a ++ c).take (a.length + k) = a ++ c.take k := by
  rw [List.take_append]
  simp

/-- Each line has a photon over it if and only if after each point except the last one a photon is
open. -/
private theorem photonsOver_nonempty_iff (v : PhotonWord) :
    (∀ e < lineCount v, (photonsOver v e).Nonempty) ↔
      ∀ k, 0 < k → k < v.length → ∃ i : Photon, (v.take k).count (.photon i) = 1 := by
  constructor
  · intro h k hk hl
    have he : k - 1 < lineCount v := by unfold lineCount; omega
    have he' : k - 1 + 1 = k := by omega
    simpa [Finset.Nonempty, photonsOver, he'] using h (k - 1) he
  · intro h e he
    have hl : e + 1 < v.length := by unfold lineCount at he; omega
    simpa [Finset.Nonempty, photonsOver] using h (e + 1) (by omega) hl

/-- The conditions on the photons hold after the replacement, except for the word of two unit
points. -/
private theorem isClosedCovered_replacement {S : Finset Photon} {a B c R : PhotonWord}
    (hB : IsSingleBlock S B) (hR : IsReplacement S B R) (hv : IsClosedCovered (a ++ B ++ c)) :
    IsClosedCovered (a ++ R ++ c) ∨ a ++ R ++ c = [.unit, .unit] := by
  by_cases he : a ++ R ++ c = [.unit, .unit]
  · exact Or.inr he
  left
  have hBn := List.length_pos_of_ne_nil hB.1
  have hRn : 0 < R.length := by cases hR <;> simp
  have hcap (i : Photon) : (a ++ B ++ c).count (.photon i) ≤ 2 :=
    (hv.2.1 i).elim (by omega) (by omega)
  have hcount (j : ℕ) (i : Photon) :
      (a ++ R ++ c.take j).count (.photon i) = 1 ↔
        (a ++ B ++ c.take j).count (.photon i) = 1 := by
    rcases count_append_replacement hB hR (List.take_sublist j c) i (hcap i) with h | ⟨h, h'⟩
    · rw [h]
    · rw [h, h']
      decide
  refine ⟨by exact List.ne_nil_of_length_pos (by simp; omega),
    count_replacement_eq hB hR hv.2.1, (photonsOver_nonempty_iff _).mpr ?_⟩
  have hcov := (photonsOver_nonempty_iff _).mp hv.2.2
  intro k hk hl
  by_cases ha : k ≤ a.length
  · rcases hcov k hk (by simp; omega) with ⟨i, hi⟩
    simp only [List.take_append_of_le_length (show k ≤ (a ++ R).length by simp; omega),
      List.take_append_of_le_length (show k ≤ (a ++ B).length by simp; omega),
      List.take_append_of_le_length ha] at hi ⊢
    exact ⟨i, hi⟩
  by_cases hc : (a ++ R).length ≤ k
  · let j := k - (a ++ R).length
    have hj : k = (a ++ R).length + j := by omega
    rcases hcov ((a ++ B).length + j) (by simp; omega)
      (by
        simp only [List.length_append] at hl hj ⊢
        omega) with ⟨i, hi⟩
    rw [take_length_add] at hi
    rw [hj, take_length_add]
    exact ⟨i, (hcount j i).mpr hi⟩
  have htwo : R = [.unit, .unit] := by
    cases hR <;> simp_all
  have hmid : k = a.length + 1 := by simp [htwo] at hc; omega
  by_cases han : a = []
  · have hcn : c ≠ [] := by intro h; subst c; simp [han, htwo] at he
    rcases hcov (a ++ B).length (by simp; omega)
      (by simpa using List.length_pos_of_ne_nil hcn) with ⟨i, hi⟩
    rw [List.take_append_length] at hi
    have hi' := (hcount 0 i).mpr (by simpa only [List.take_zero, List.append_nil] using hi)
    simp [han, htwo] at hi'
  · rcases hcov a.length (List.length_pos_of_ne_nil han) (by simp; omega) with ⟨i, hi⟩
    rw [List.append_assoc, List.take_append_length] at hi
    rw [hmid, List.append_assoc, take_length_add, List.take_append_of_le_length
      (show 1 ≤ R.length by omega)]
    exact ⟨i, by simpa [htwo, List.count_append] using hi⟩

/-- Outside the block, the hard points are the same without the photons of the block. -/
private theorem isHardPoint_sdiff_iff {S : Finset Photon} {bp bq : List PhotonWord} {B : PhotonWord}
    (hB : IsSingleBlock S B)
    (hc : ∀ i : Photon, (bp.flatten ++ B ++ bq.flatten).count (.photon i) ≤ 2) :
    ∀ A ∈ bp ++ bq, ∀ x ∈ A, IsHardPoint S x ↔ IsHardPoint (S \ photonsOf B) x := by
  intro A hA x hx
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, rfl⟩
    intro h
    have ⟨_, hl, hr⟩ := count_hardPhoton (hc i) hB hi (by simpa [photonsOf] using h)
    rcases List.mem_append.mp hA with hA | hA
    · exact hl (List.mem_flatten.mpr ⟨A, hA, hx⟩)
    · exact hr (List.mem_flatten.mpr ⟨A, hA, hx⟩)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (Finset.mem_sdiff.mp hi).1, rfl⟩

/-- After one point a hard photon is open if this point is an end of a hard photon. -/
private theorem hasOpenPhoton_singleton (S : Finset Photon) (x : Point 4) :
    HasOpenPhoton S [x] ↔ IsHardPoint S x := by
  simp [HasOpenPhoton, IsHardPoint, List.count_singleton]

/-- A part of a word is a single block for each set of hard photons that agrees on its points. -/
private theorem IsSingleBlock.congr {S T : Finset Photon} {A : PhotonWord}
    (h : ∀ x ∈ A, IsHardPoint S x ↔ IsHardPoint T x) (hA : IsSingleBlock S A) :
    IsSingleBlock T A := by
  have hop {u : PhotonWord} (hu : List.Sublist u A) : HasOpenPhoton S u ↔ HasOpenPhoton T u := by
    constructor
    · rintro ⟨i, hi, hc⟩
      have hm := hu.subset (List.count_pos_iff.mp (show 0 < u.count (.photon i) by omega))
      exact ⟨i, by simpa using (h (.photon i) hm).mp (by simpa using hi), hc⟩
    · rintro ⟨i, hi, hc⟩
      have hm := hu.subset (List.count_pos_iff.mp (show 0 < u.count (.photon i) by omega))
      exact ⟨i, by simpa using (h (.photon i) hm).mpr (by simpa using hi), hc⟩
  exact ⟨hA.1, (hop (List.Sublist.refl A)).not.mp hA.2.1,
    fun k hk hl => (hop (List.take_sublist k A)).mp (hA.2.2 k hk hl)⟩

/-- The blocks after the replacement: the other blocks do not change, and each new point is a block.
-/
private theorem hardBlocks_replacement {S : Finset Photon} {bp bq : List PhotonWord}
    {B R : PhotonWord} (hA : ∀ A ∈ bp ++ B :: bq, IsSingleBlock S A) (hR : IsReplacement S B R)
    (hc : ∀ i : Photon, (bp.flatten ++ B ++ bq.flatten).count (.photon i) = 0 ∨ (bp.flatten ++ B ++
        bq.flatten).count (.photon i) = 2) :
    hardBlocks (S \ photonsOf B) (bp.flatten ++ R ++ bq.flatten) =
      bp ++ R.map (fun x => [x]) ++ bq := by
  let T := S \ photonsOf B
  let bs := bp ++ R.map (fun x => [x]) ++ bq
  have hflat : bs.flatten = bp.flatten ++ R ++ bq.flatten := by cases hR <;> simp [bs]
  have hB := hA B (List.mem_append_right _ List.mem_cons_self)
  have hcap (i : Photon) : (bp.flatten ++ B ++ bq.flatten).count (.photon i) ≤ 2 :=
    (hc i).elim (by omega) (by omega)
  have hmark := isHardPoint_sdiff_iff hB hcap
  have hp := count_replacement_eq hB hR hc
  change hardBlocks T _ = bs
  rw [← hflat]
  apply blocksFrom_flatten T [] bs (by simp [HasOpenPhoton])
  · intro i
    simp only [List.nil_append, hflat]
    exact (hp i).elim (by omega) (by omega)
  · intro A h
    have hm : A ∈ bp ++ bq ∨ A ∈ R.map (fun x => [x]) := by
      simpa only [bs, List.mem_append, or_assoc, or_left_comm, or_comm] using h
    rcases hm with h | h
    · apply IsSingleBlock.congr (hmark A h)
      rcases List.mem_append.mp h with h | h
      · exact hA A (List.mem_append_left _ h)
      · exact hA A (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      refine ⟨by simp, (hasOpenPhoton_singleton T x).not.mpr ?_, ?_⟩
      swap
      · intro k hk hl
        simp at hl
        omega
      rintro ⟨i, hi, rfl⟩
      have hr := count_replacement hR i
      rw [ite_eq_left (Finset.mem_sdiff.mp hi).1] at hr
      exact (List.count_eq_zero.mp hr) hx

/-- The ends of the hard photons do not contribute to the other indices. -/
private theorem countF_loosePoints {S : Finset Photon} (pr ki : Letter ℝ) (q : ℕ)
    (hq : ∀ i ∈ S, 2 + i.val ≠ q) (B : PhotonWord) :
    countF q ((loosePoints S B).flatMap (pointFactors pr ki)) =
        countF q (B.flatMap (pointFactors pr ki)) := by
  induction B with
  | nil => rfl
  | cons x B ih =>
    by_cases hx : IsHardPoint S x
    · obtain ⟨i, hi, rfl⟩ := hx
      simpa [loosePoints, hi, pointFactors, countF_append, hq i hi] using ih
    · simpa [loosePoints, hx, countF_append] using
        congrArg (fun n => countF q (pointFactors pr ki x) + n) ih

/-- The word after the replacement has closed indices. -/
private theorem hasClosedIndices_replacement {S : Finset Photon} {a B c R : PhotonWord}
    (hR : IsReplacement S B R) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hf : HasClosedIndices F pr ki (a ++ B ++ c))
    (hp : ∀ i : Photon, (a ++ R ++ c).count (.photon i) = 0 ∨ (a ++ R ++ c).count (.photon i) = 2) :
    HasClosedIndices F pr ki (a ++ R ++ c) := by
  refine ⟨hf.1, ?_⟩
  intro q
  by_cases h : ∃ i ∈ S, q = 2 + i.val
  · obtain ⟨i, _, rfl⟩ := h
    obtain ⟨hh, hpr, hki⟩ := hf.1 (2 + i.val) (by omega)
    simpa [countF_append, hh, countF_pointFactors_photon _ i hpr hki] using hp i
  · have hq : ∀ i ∈ S, 2 + i.val ≠ q := fun i hi h' => h ⟨i, hi, h'.symm⟩
    have hs : R.flatMap (pointFactors pr ki) = (loosePoints S B).flatMap (pointFactors pr ki) := by
      cases hR <;> simp [*, pointFactors]
    simpa only [List.flatMap_append, countF_append, hs,
      countF_loosePoints pr ki q hq B] using hf.2 q

/-- If a block has two points that belong to no hard photon, the limit is zero. -/
private theorem limitIntegrand_eq_zero_of_loose {S : Finset Photon} {v : PhotonWord}
    (hv : IsClosedCovered v) {d : ℝ} {t : Times} (ht : t ∈ orth Photon) {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} {s : ℕ → ℝ} (hs : ∀ e, 0 ≤ s e)
    (hB : ∃ B ∈ hardBlocks S v, 2 ≤ (loosePoints S B).length) :
    limitIntegrand S v d t F pr ki (fun e => s e) = 0 := by
  unfold limitIntegrand
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro σ hσ
  apply Finset.sum_eq_zero
  intro J hJ
  obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hJ
  have hz : (∏ e ∈ J, innerPairing S v t (fun e => s e) e (σ e) / 2) = 0 := by
    by_contra hn
    have hne (e : Fin (lineCount v)) (he : e ∈ J) :
        innerPairing S v t (fun e => s e) e (σ e) ≠ 0 := by
      intro hz
      exact hn (Finset.prod_eq_zero he (by simp [hz]))
    have hlt := (card_innerPairs_le S v hv t ht (fun e => s e) (fun e => hs e) σ hσ J
      (Finset.mem_powerset.mp hsub) hne).2 hB
    exact (ne_of_lt hlt) hcard
  rw [hz, zero_mul, zero_mul]

/-! ### The sum of the terms -/

/-- The length of a line that is taken from the word, or zero for a new line. -/
private def lengthAt (s : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => s k

/-- A term of the limit at given lengths. -/
private structure EvaluatedTerm where
  coeff : ℝ
  word : PhotonWord
  lineLengths : List ℝ

/-- The terms of one block at given lengths. -/
private def blockValues (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (B : PhotonWord)
    (s : ℕ → ℝ) : List EvaluatedTerm :=
  (blockTerms d t S B p).map fun x => ⟨x.coeff s, x.word, x.lineSource.map (lengthAt s)⟩

/-- The line between a block and the next one, if there is a next one. -/
private def lengthBetween (bs : List PhotonWord) (l : ℝ) : List ℝ :=
  if bs = [] then [] else [l]

/-- The sum over the terms of all blocks, for a function of the word and its lengths. -/
private def termSum (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (bs : List PhotonWord)
    (s : ℕ → ℝ) (f : PhotonWord → List ℝ → ℝ) : ℝ :=
  ((limitTerms d t S p bs).map fun x => x.coeff s * f x.word (x.lineSource.map (lengthAt s))).sum

/-- The sum over the terms: the first block and the sum for the rest of the word. -/
private theorem termSum_cons (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (B : PhotonWord)
    (bs : List PhotonWord) (s : ℕ → ℝ) (f : PhotonWord → List ℝ → ℝ) :
    termSum d t S p (B :: bs) s f =
      ((blockValues d t S p B s).map fun x =>
        x.coeff * termSum d t S (p + B.length) bs s
          (fun w ls => f (x.word ++ w)
            (x.lineLengths ++ lengthBetween bs (s (p + B.length - 1)) ++ ls))).sum := by
  have hseam : (if bs = [] then [] else [some (p + B.length - 1)]).map (lengthAt s) =
      lengthBetween bs (s (p + B.length - 1)) := by
    by_cases h : bs = [] <;> simp [h, lengthBetween, lengthAt]
  rw [termSum, limitTerms, List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [termSum, blockValues, List.map_map, Function.comp_def, List.map_append, hseam,
    ← List.sum_map_mul_left, mul_assoc]

/-- A block with one point keeps its point and the line after it. -/
private theorem termSum_single (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ) (x : Point 4)
    (bs : List PhotonWord) (s : ℕ → ℝ) (f : PhotonWord → List ℝ → ℝ) :
    termSum d t S p ([x] :: bs) s f =
      termSum d t S (p + 1) bs s (fun w ls => f (x :: w) (lengthBetween bs (s p) ++ ls)) := by
  simp [termSum_cons, blockValues, blockTerms]

/-- The parts of a block depend only on which of its points are hard. -/
private theorem loosePoints_congr {S T : Finset Photon} {B : PhotonWord}
    (h : ∀ x ∈ B, IsHardPoint S x ↔ IsHardPoint T x) :
    loosePoints S B = loosePoints T B ∧ hardCore S B = hardCore T B ∧ loosePosition S B =
        loosePosition T B := by
  have hw : (B.takeWhile fun x => IsHardPoint S x) = (B.takeWhile fun x => IsHardPoint T x) := by
    induction B with
    | nil => rfl
    | cons x B ih =>
      have hx := h x List.mem_cons_self
      have hb := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp [List.takeWhile_cons, hx, hb]
  refine ⟨List.filter_congr ?_, List.filter_congr ?_, by simp [loosePosition, hw]⟩
  · intro x hx
    simp [h x hx]
  · intro x hx
    simp [h x hx]

/-- The coefficient of a block with one other point depends only on the lengths of the lines of the
block. -/
private theorem onePointCoeff_congr {S : Finset Photon} {B : PhotonWord} {x : Point 4}
    (hx : loosePoints S B = [x]) (d : ℝ) (t : Times) (s r : ℕ → ℝ)
    (h : ∀ j < lineCount B, s j = r j) :
    onePointCoeff d t (hardCore S B) x (loosePosition S B) s = onePointCoeff d t (hardCore S B) x
        (loosePosition S B) r := by
  have hm : x ∈ loosePoints S B := by simp [hx]
  obtain ⟨hm, hx'⟩ := List.mem_filter.mp hm
  have hc : (hardCore S B).length < B.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x, hm, by simpa using hx'⟩
  have hlen (z : Point 4) : lineCount (insertPoint z (hardCore S B) (loosePosition S B)) ≤
      lineCount B := by
    have hl : (insertPoint z (hardCore S B) (loosePosition S B)).length ≤ (hardCore S B).length +
        1 :=
      List.length_insertIdx_le_succ
    simp only [lineCount]
    omega
  have hg (z : Point 4) :
      (fun e : Fin (lineCount (insertPoint z (hardCore S B) (loosePosition S B))) => s e) =
        (fun e : Fin (lineCount (insertPoint z (hardCore S B) (loosePosition S B))) => r e) :=
    funext fun e => h e (e.isLt.trans_le (hlen z))
  unfold onePointCoeff
  rw [hg .unit, hg .external]

/-- The terms of a block depend only on which of its points are hard, and on the lengths of its
lines. -/
private theorem blockValues_congr (d : ℝ) (t : Times) {S T : Finset Photon} {p q : ℕ}
    {B : PhotonWord} {s r : ℕ → ℝ} (hm : ∀ x ∈ B, IsHardPoint S x ↔ IsHardPoint T x)
    (hl : ∀ j < lineCount B, s (p + j) = r (q + j)) :
    blockValues d t S p B s = blockValues d t T q B r := by
  obtain ⟨hloose, hcore, hplace⟩ := loosePoints_congr hm
  by_cases h : B.length = 1
  · simp [blockValues, blockTerms, h]
  cases hL : loosePoints S B with
  | nil =>
    have hf : (fun e : Fin (lineCount B) => s (p + e)) = (fun e : Fin (lineCount B) => r (q + e)) :=
      funext fun e => hl e e.isLt
    simp [blockValues, blockTerms, h, ← hloose, hL, lengthAt, vectorCoeffSum, scalarCoeffSum, hf]
  | cons x xs =>
    cases xs with
    | nil =>
      have hf := onePointCoeff_congr hL d t (fun j => s (p + j)) (fun j => r (q + j)) hl
      simp [blockValues, blockTerms, h, ← hloose, hL, ← hcore, ← hplace, hf]
    | cons y xs => simp [blockValues, blockTerms, h, ← hloose, hL]

/-- The sum does not change if the numbers of all lines are shifted together with their lengths. -/
private theorem termSum_congr (d : ℝ) (t : Times) {S T : Finset Photon} (bs : List PhotonWord)
    {s r : ℕ → ℝ} (p q : ℕ)
    (hn : ∀ B ∈ bs, B ≠ []) (hm : ∀ B ∈ bs, ∀ x ∈ B, IsHardPoint S x ↔ IsHardPoint T x)
    (hl : ∀ j, s (p + j) = r (q + j)) (f : PhotonWord → List ℝ → ℝ) :
    termSum d t S p bs s f = termSum d t T q bs r f := by
  induction bs generalizing p q f with
  | nil => simp [termSum, limitTerms]
  | cons B bs ih =>
    rw [termSum_cons, termSum_cons, blockValues_congr d t
      (hm B List.mem_cons_self) (fun j _ => hl j)]
    have hB := List.length_pos_of_ne_nil (hn B List.mem_cons_self)
    have hseam : s (p + B.length - 1) = r (q + B.length - 1) := by
      rw [show p + B.length - 1 = p + (B.length - 1) by omega,
        show q + B.length - 1 = q + (B.length - 1) by omega, hl]
    rw [hseam]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    congr 1
    exact ih (p + B.length) (q + B.length)
      (fun A hA => hn A (List.mem_cons_of_mem _ hA))
      (fun A hA => hm A (List.mem_cons_of_mem _ hA))
      (fun j => by simpa only [Nat.add_assoc] using hl (B.length + j)) _

/-- A linear relation for the rest of a word holds with any blocks before it. -/
private theorem termSum_append (d : ℝ) (t : Times) {S T : Finset Photon} (bp : List PhotonWord)
    {b₀ b₁ b₂ : List PhotonWord} (hn₀ : b₀ ≠ []) (hn₁ : b₁ ≠ []) (hn₂ : b₂ ≠ [])
    (a b : ℝ) {s r₁ r₂ : ℕ → ℝ} (p : ℕ)
    (hn : ∀ B ∈ bp, B ≠ []) (hm : ∀ B ∈ bp, ∀ x ∈ B, IsHardPoint S x ↔ IsHardPoint T x)
    (hl₁ : ∀ j < p + bp.flatten.length, s j = r₁ j)
    (hl₂ : ∀ j < p + bp.flatten.length, s j = r₂ j)
    (h : ∀ f, termSum d t S (p + bp.flatten.length) b₀ s f =
      a * termSum d t T (p + bp.flatten.length) b₁ r₁ f +
      b * termSum d t T (p + bp.flatten.length) b₂ r₂ f) (f : PhotonWord → List ℝ → ℝ) :
    termSum d t S p (bp ++ b₀) s f =
      a * termSum d t T p (bp ++ b₁) r₁ f + b * termSum d t T p (bp ++ b₂) r₂ f := by
  induction bp generalizing p f with
  | nil => simpa using h f
  | cons B bp ih =>
    have hB := List.length_pos_of_ne_nil (hn B List.mem_cons_self)
    have hlen : p + (B :: bp).flatten.length = p + B.length + bp.flatten.length := by
      simp [Nat.add_assoc]
    have hcut (j : ℕ) (hj : j < lineCount B) : p + j < p + (B :: bp).flatten.length := by
      simp only [lineCount] at hj
      omega
    have hseam : p + B.length - 1 < p + (B :: bp).flatten.length := by omega
    simp only [List.cons_append, termSum_cons,
      ← blockValues_congr d t (hm B List.mem_cons_self) (fun j hj => hl₁ _ (hcut j hj)),
      ← blockValues_congr d t (hm B List.mem_cons_self) (fun j hj => hl₂ _ (hcut j hj)),
      lengthBetween, List.append_eq_nil_iff, hn₀, hn₁, hn₂, and_false, ite_false,
      ← hl₁ _ hseam, ← hl₂ _ hseam, ← List.sum_map_mul_left, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [ih (p + B.length) (fun A hA => hn A (List.mem_cons_of_mem _ hA))
      (fun A hA => hm A (List.mem_cons_of_mem _ hA))
      (by simpa only [hlen] using hl₁) (by simpa only [hlen] using hl₂)
      (by simpa only [hlen] using h)]
    ring

/-- After one new point the line behind the block keeps its length. -/
private theorem termSum_after_point (d : ℝ) (t : Times) {S T : Finset Photon} {B : PhotonWord}
    (hB : B ≠ []) (bs : List PhotonWord) (hn : ∀ A ∈ bs, A ≠ [])
    (hm : ∀ A ∈ bs, ∀ x ∈ A, IsHardPoint S x ↔ IsHardPoint T x)
    (p : ℕ) (s : ℕ → ℝ) (x : Point 4) (f : PhotonWord → List ℝ → ℝ) :
    termSum d t T p ([x] :: bs) (removeLines p (lineCount B) s) f =
      termSum d t S (p + B.length) bs s
        (fun w ls => f (x :: w) (lengthBetween bs (s (p + B.length - 1)) ++ ls)) := by
  have hp := List.length_pos_of_ne_nil hB
  have hr : removeLines p (lineCount B) s p = s (p + B.length - 1) := by
    simp [removeLines, lineCount, show p + (B.length - 1) = p + B.length - 1 by omega]
  rw [termSum_single, hr]
  symm
  apply termSum_congr d t bs _ _ hn hm
  intro e
  simp only [removeLines, ite_eq_right (show ¬ (p + 1 + e < p) by omega), lineCount]
  rw [show p + 1 + e + (B.length - 1) = p + B.length + e by omega]

/-- Between two new unit points there is a line of length zero. -/
private theorem termSum_after_two_units (d : ℝ) (t : Times) {S T : Finset Photon} {B : PhotonWord}
    (hB : B ≠ []) (bs : List PhotonWord) (hn : ∀ A ∈ bs, A ≠ [])
    (hm : ∀ A ∈ bs, ∀ x ∈ A, IsHardPoint S x ↔ IsHardPoint T x) (p : ℕ) (s : ℕ → ℝ)
    (f : PhotonWord → List ℝ → ℝ) :
    termSum d t T p ([.unit] :: [.unit] :: bs) (insertZeroLine p (removeLines p (lineCount B) s)) f
        =
      termSum d t S (p + B.length) bs s
        (fun w ls => f (.unit :: .unit :: w) (0 :: (lengthBetween bs (s (p + B.length - 1)) ++
            ls))) := by
  have hp := List.length_pos_of_ne_nil hB
  have h₀ : lengthBetween ([.unit] :: bs) (insertZeroLine p (removeLines p (lineCount B) s) p) =
      [0] := by
    simp [lengthBetween, insertZeroLine]
  have h₁ : insertZeroLine p (removeLines p (lineCount B) s) (p + 1) = s (p + B.length - 1) := by
    simp [insertZeroLine, removeLines, lineCount, show p + (B.length - 1) = p + B.length -
        1 by omega]
  rw [termSum_single, termSum_single, h₀, h₁]
  symm
  apply termSum_congr d t bs _ _ hn hm
  intro e
  simp only [insertZeroLine, ite_eq_right (show ¬ (p + 1 + 1 + e < p) by omega),
    ite_eq_right (show p + 1 + 1 + e ≠ p by omega), removeLines,
    ite_eq_right (show ¬ (p + 1 + 1 + e - 1 < p) by omega), lineCount]
  rw [show p + 1 + 1 + e - 1 + (B.length - 1) = p + B.length + e by omega]

/-- The sum with a block that has one other point. -/
private theorem termSum_block_of_loose (d : ℝ) (t : Times) {S T : Finset Photon}
    (bp bq : List PhotonWord) {B : PhotonWord} (hB : B ≠ []) (hlen : B.length ≠ 1) {x : Point 4}
    (hx : loosePoints S B = [x]) (hn : ∀ A ∈ bp ++ bq, A ≠ [])
    (hm : ∀ A ∈ bp ++ bq, ∀ y ∈ A, IsHardPoint S y ↔ IsHardPoint T y) (s : ℕ → ℝ)
    (f : PhotonWord → List ℝ → ℝ) : let p := bp.flatten.length
    let r := removeLines p (lineCount B) s
    let a := onePointCoeff d t (hardCore S B) x (loosePosition S B) (fun e => s (p + e))
    termSum d t S 0 (bp ++ B :: bq) s f =
      a * termSum d t T 0 (bp ++ [x] :: bq) r f := by
  intro p r a
  have hn' : ∀ A ∈ bq, A ≠ [] := fun A hA => hn A (List.mem_append_right _ hA)
  have hm' : ∀ A ∈ bq, ∀ y ∈ A, IsHardPoint S y ↔ IsHardPoint T y :=
    fun A hA => hm A (List.mem_append_right _ hA)
  have hr (j : ℕ) (hj : j < p) : s j = r j := by simp [r, removeLines, hj]
  have hhead (f' : PhotonWord → List ℝ → ℝ) : termSum d t S p (B :: bq) s f' =
      a * termSum d t T p ([x] :: bq) r f' + 0 * termSum d t T p ([x] :: bq) r f' := by
    rw [zero_mul, add_zero, show r = removeLines p (lineCount B) s from rfl,
      termSum_after_point d t hB bq hn' hm', termSum_cons]
    simp [blockValues, blockTerms, hlen, hx, a]
  have hh := termSum_append d t bp (by simp : B :: bq ≠ [])
    (by simp : [x] :: bq ≠ []) (by simp : [x] :: bq ≠ []) a 0 0
    (fun A hA => hn A (List.mem_append_left _ hA))
    (fun A hA => hm A (List.mem_append_left _ hA))
    (by simpa only [Nat.zero_add] using hr) (by simpa only [Nat.zero_add] using hr)
    (by simpa only [Nat.zero_add] using hhead) f
  simpa only [zero_mul, add_zero] using hh

/-- The sum with a block that has no other point. -/
private theorem termSum_block_of_closed (d : ℝ) (t : Times) {S T : Finset Photon}
    (bp bq : List PhotonWord) {B : PhotonWord} (hB : B ≠ []) (hlen : B.length ≠ 1)
    (hx : loosePoints S B = []) (hn : ∀ A ∈ bp ++ bq, A ≠ [])
    (hm : ∀ A ∈ bp ++ bq, ∀ y ∈ A, IsHardPoint S y ↔ IsHardPoint T y) (s : ℕ → ℝ)
    (f : PhotonWord → List ℝ → ℝ) : let p := bp.flatten.length
    let h := fun e => s (p + e)
    let r := removeLines p (lineCount B) s
    termSum d t S 0 (bp ++ B :: bq) s f =
      (scalarCoeffSum d t B h - vectorCoeffSum d t B h) * termSum d t T 0 (bp ++ [.unit] :: bq) r f
          -
      vectorCoeffSum d t B h * termSum d t T 0 (bp ++ [.unit] :: [.unit] :: bq) (insertZeroLine p r)
          f := by
  intro p h r
  have hn' : ∀ A ∈ bq, A ≠ [] := fun A hA => hn A (List.mem_append_right _ hA)
  have hm' : ∀ A ∈ bq, ∀ y ∈ A, IsHardPoint S y ↔ IsHardPoint T y :=
    fun A hA => hm A (List.mem_append_right _ hA)
  have hr (j : ℕ) (hj : j < p) : s j = r j := by simp [r, removeLines, hj]
  have hz (j : ℕ) (hj : j < p) : s j =
      insertZeroLine p r j := by simpa [insertZeroLine, hj] using hr j hj
  have hhead (f' : PhotonWord → List ℝ → ℝ) : termSum d t S p (B :: bq) s f' =
      (scalarCoeffSum d t B h - vectorCoeffSum d t B h) * termSum d t T p ([.unit] :: bq) r f' +
      (-vectorCoeffSum d t B h) * termSum d t T p ([.unit] :: [.unit] :: bq) (insertZeroLine p r)
          f' := by
    rw [show r = removeLines p (lineCount B) s from rfl, termSum_after_point d t hB bq hn' hm',
      termSum_after_two_units d t hB bq hn' hm', termSum_cons]
    simp [blockValues, blockTerms, hlen, hx, lengthAt, h]
  have hh := termSum_append d t bp (by simp : B :: bq ≠ [])
    (by simp : [.unit] :: bq ≠ []) (by simp : [.unit] :: [.unit] :: bq ≠ [])
    (scalarCoeffSum d t B h - vectorCoeffSum d t B h) (-vectorCoeffSum d t B h) 0
    (fun A hA => hn A (List.mem_append_left _ hA))
    (fun A hA => hm A (List.mem_append_left _ hA))
    (by simpa only [Nat.zero_add] using hr) (by simpa only [Nat.zero_add] using hz)
    (by simpa only [Nat.zero_add] using hhead) f
  simpa only [neg_mul, ← sub_eq_add_neg] using hh

/-- A block with two points that belong to no hard photon has no terms. -/
private theorem limitTerms_eq_nil (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ)
    (bs : List PhotonWord) (h : ∃ B ∈ bs, 2 ≤ (loosePoints S B).length) :
    limitTerms d t S p bs = [] := by
  induction bs generalizing p with
  | nil => simp at h
  | cons A bs ih =>
    obtain ⟨B, hB, hlarge⟩ := h
    rcases List.mem_cons.mp hB with rfl | hB
    · have hlen := hlarge.trans (List.length_filter_le _ B)
      have hnone : blockTerms d t S B p = [] := by
        rw [blockTerms, ite_eq_right (show B.length ≠ 1 by omega)]
        cases hl : loosePoints S B with
        | nil => simp [hl] at hlarge
        | cons _ tail =>
          cases tail with
          | nil => simp [hl] at hlarge
          | cons _ _ => rfl
      simp [limitTerms, hnone]
    · simp [limitTerms, ih (p + A.length) ⟨B, hB, hlarge⟩]

/-- If all blocks have one point, there is one term, the word itself. -/
private theorem termSum_of_single_points (d : ℝ) (t : Times) (S : Finset Photon) (p : ℕ)
    (bs : List PhotonWord) (s : ℕ → ℝ) (hb : ∀ B ∈ bs, B.length = 1) :
    ∃ ls : List ℝ, (∀ j < lineCount bs.flatten, ls[j]?.getD 0 = s (p + j)) ∧
      ∀ f, termSum d t S p bs s f = f bs.flatten ls := by
  induction bs generalizing p with
  | nil =>
    use []
    simp [lineCount, termSum, limitTerms]
  | cons B bs ih =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hb B List.mem_cons_self)
    obtain ⟨ls, hl, hf⟩ := ih (p + 1) (fun A hA => hb A (List.mem_cons_of_mem _ hA))
    refine ⟨lengthBetween bs (s p) ++ ls, ?_, ?_⟩
    · intro j hj
      have hne : bs ≠ [] := by rintro rfl; simp [lineCount] at hj
      rw [lengthBetween, ite_eq_right hne, List.singleton_append]
      cases j with
      | zero => simp
      | succ j =>
        have hj' : j < lineCount bs.flatten := by
          simp only [lineCount, List.flatten_cons, List.length_append, List.length_singleton]
              at hj ⊢
          omega
        simpa [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hl j hj'
    · intro f
      rw [termSum_single, hf]
      rfl

/-- The limit for a word without hard photons at a list of lengths. -/
private def limitAtLengths (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (w : PhotonWord) (ls : List ℝ) : ℝ :=
  limitIntegrand ∅ w d t F pr ki (fun e => ls[e.val]?.getD 0)

/-- The sum for the limits of the words is the sum in `limitIntegrand_eq_sum`. -/
private theorem termSum_limitAtLengths (d : ℝ) (t : Times) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (S : Finset Photon) (bs : List PhotonWord) (s : ℕ → ℝ) :
    termSum d t S 0 bs s (limitAtLengths d t F pr ki) =
      ((limitTerms d t S 0 bs).map fun x => x.coeff s *
        limitIntegrand ∅ x.word d t F pr ki (fun e => x.lengths s e)).sum := by
  have hlen (x : LimitTerm) :
      (fun e : Fin (lineCount x.word) => (x.lineSource.map (lengthAt s))[e.val]?.getD 0) =
        (fun e : Fin (lineCount x.word) => x.lengths s e) := by
    funext e
    rw [List.getElem?_map]
    cases h : x.lineSource[e.val]? with
    | none => simp [LimitTerm.lengths, h]
    | some k => cases k <;> simp [LimitTerm.lengths, h, lengthAt]
  simp only [termSum, limitAtLengths, hlen]

/-- If all blocks have one point, no hard photon belongs to the word. -/
private theorem limitIntegrand_of_single_points {S : Finset Photon} {v : PhotonWord}
    (hv : ∀ i : Photon, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2)
    (hb : ∀ B ∈ hardBlocks S v, B.length = 1) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (s : ℕ → ℝ) :
    limitIntegrand S v d t F pr ki (fun e => s e) =
      termSum d t S 0 (hardBlocks S v) s (limitAtLengths d t F pr ki) := by
  obtain ⟨hflat, hspec⟩ := hardBlocks_spec S hv
  have hi (i : Photon) (hi : i ∈ S) : Point.photon i ∉ v := by
    intro hv'
    rw [← hflat] at hv'
    obtain ⟨B, hB, hm⟩ := List.mem_flatten.mp hv'
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hb B hB)
    have hx : Point.photon i = x := by simpa using hm
    subst x
    exact (hspec _ hB).2.1 ((hasOpenPhoton_singleton _ _).mpr ((isHardPoint_photon _ _).mpr hi))
  obtain ⟨ls, hls, hf⟩ := termSum_of_single_points d t S 0 (hardBlocks S v) s hb
  rw [hf, hflat, limitIntegrand_of_no_hard hi d t F pr ki s, ← limitIntegrand_empty v d t F pr ki s]
  unfold limitAtLengths
  apply congrArg (limitIntegrand ∅ v d t F pr ki)
  funext e
  have he : e.val < lineCount (hardBlocks S v).flatten := by rw [hflat]; exact e.isLt
  simpa only [Nat.zero_add] using (hls e he).symm

/-- The number of blocks with more than one point. -/
private def blockCount (bs : List PhotonWord) : ℕ := bs.countP fun B => decide (B.length ≠ 1)

/-- A replacement lowers the number of blocks with more than one point. -/
private theorem blockCount_replacement_lt (bp bq : List PhotonWord) {B R : PhotonWord}
    (hB : B.length ≠ 1) :
    blockCount (bp ++ R.map (fun x => [x]) ++ bq) < blockCount (bp ++ B :: bq) := by
  have hz : blockCount (R.map (fun x => [x])) = 0 := by
    simp [blockCount]
  have hc : blockCount (B :: bq) = blockCount bq + 1 := by
    simp [blockCount, hB]
  simp only [blockCount, List.countP_append] at hz hc ⊢
  rw [hz, hc]
  omega

/-- The limit as a sum over the terms, by induction over the number of blocks with more than one
point. -/
private theorem limitIntegrand_eq_termSum (d : ℝ) (hd : d ∈ dimBand) (t : Times)
    (ht : t ∈ orth Photon) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    ∀ n (S : Finset Photon) (v : PhotonWord), blockCount (hardBlocks S v) = n →
      (IsClosedCovered v ∨ v = [.unit, .unit]) → HasClosedIndices F pr ki v → ∀ s : ℕ → ℝ,
          (∀ e, 0 ≤ s e) →
      limitIntegrand S v d t F pr ki (fun e => s e) =
        termSum d t S 0 (hardBlocks S v) s (limitAtLengths d t F pr ki) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S v hn hv hf s hs
    rcases hv with hv | rfl
    swap
    · apply limitIntegrand_of_single_points (by simp) _ d t F pr ki s
      simp [hardBlocks, blocksFrom]
    by_cases hb : ∀ B ∈ hardBlocks S v, B.length = 1
    · exact limitIntegrand_of_single_points hv.2.1 hb d t F pr ki s
    by_cases hlarge : ∃ B ∈ hardBlocks S v, 2 ≤ (loosePoints S B).length
    · rw [limitIntegrand_eq_zero_of_loose hv ht hs hlarge]
      simp [termSum, limitTerms_eq_nil d t S 0 _ hlarge]
    obtain ⟨B, hmB, hlB⟩ : ∃ B ∈ hardBlocks S v, B.length ≠ 1 := by
      simpa only [not_forall, not_imp, exists_prop] using hb
    obtain ⟨bp, bq, hsplit⟩ := List.append_of_mem hmB
    obtain ⟨hflat, hspec⟩ := hardBlocks_spec S hv.2.1
    have hv' : v = bp.flatten ++ B ++ bq.flatten := by
      simpa [hsplit, List.append_assoc] using hflat.symm
    have hB := hspec B hmB
    have hpaired : ∀ i : Photon, (bp.flatten ++ B ++ bq.flatten).count (.photon i) = 0 ∨
        (bp.flatten ++ B ++ bq.flatten).count (.photon i) = 2 := by
      rw [← hv']
      exact hv.2.1
    have hcap (i : Photon) : (bp.flatten ++ B ++ bq.flatten).count (.photon i) ≤ 2 :=
      (hpaired i).elim (by omega) (by omega)
    have hmark := isHardPoint_sdiff_iff hB hcap
    have hn' (A : PhotonWord) (hA : A ∈ bp ++ bq) : A ≠ [] := by
      apply (hspec A ?_).1
      rw [hsplit]
      rcases List.mem_append.mp hA with hA | hA
      · exact List.mem_append_left _ hA
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hA)
    have huse {R : PhotonWord} (hR : IsReplacement S B R) (r : ℕ → ℝ) (hr : ∀ e, 0 ≤ r e) :
        limitIntegrand (S \ photonsOf B) (bp.flatten ++ R ++ bq.flatten) d t F pr ki (fun e => r e)
            =
          termSum d t (S \ photonsOf B) 0 (bp ++ R.map (fun y => [y]) ++ bq) r
            (limitAtLengths d t F pr ki) := by
      have hb' := hardBlocks_replacement (by simpa only [← hsplit] using hspec) hR hpaired
      have hlt : blockCount (hardBlocks (S \ photonsOf B) (bp.flatten ++ R ++ bq.flatten)) < n := by
        rw [hb', ← hn, hsplit]
        exact blockCount_replacement_lt bp bq hlB
      have hg := isClosedCovered_replacement hB hR (by rwa [← hv'])
      have hf' := hasClosedIndices_replacement hR (by rwa [← hv']) (count_replacement_eq hB hR
          hpaired)
      rw [← hb']
      exact ih _ hlt _ _ rfl hg hf' r hr
    let p := bp.flatten.length
    let r := removeLines p (lineCount B) s
    have hr (e : ℕ) : 0 ≤ r e := by
      unfold r removeLines
      split <;> exact hs _
    have hz (e : ℕ) : 0 ≤ insertZeroLine p r e := by
      unfold insertZeroLine
      split
      · exact hr _
      · split
        · exact le_rfl
        · exact hr _
    have hsmall : (loosePoints S B).length < 2 :=
      Nat.lt_of_not_ge (fun h => hlarge ⟨B, hmB, h⟩)
    cases hloose : loosePoints S B with
    | nil =>
      have he := Matching.limitIntegrand_block_of_closed S v hv bp B bq hsplit hlB hloose d hd t ht
          F pr ki hf s hs
      rw [he, huse (IsReplacement.unit hloose) r hr, huse (IsReplacement.two hloose) (insertZeroLine
          p r) hz,
        hsplit]
      simpa [p, r, List.append_assoc] using
        (termSum_block_of_closed d t bp bq hB.1 hlB hloose hn' hmark s (limitAtLengths d t F pr
            ki)).symm
    | cons x xs =>
      have hxs : xs = [] := by
        rw [hloose, List.length_cons] at hsmall
        exact List.length_eq_zero_iff.mp (by omega)
      subst xs
      have he := limitIntegrand_block_of_loose S v hv bp B bq hsplit hlB x hloose d hd t ht F pr ki
          hf s hs
      rw [he, huse (IsReplacement.point x hloose) r hr, hsplit]
      simpa [p, r, List.append_assoc] using
        (termSum_block_of_loose d t bp bq hB.1 hlB hloose hn' hmark s (limitAtLengths d t F pr
            ki)).symm

/-- **All blocks**: the limit of the integrand is a finite sum of coefficients times limits for
words without hard photons. -/
theorem limitIntegrand_eq_sum :
    ∀ S v, IsClosedCovered v → ∀ d ∈ dimBand, ∀ t ∈ orth Photon,
      ∀ F pr ki, HasClosedIndices F pr ki v → ∀ s : ℕ → ℝ, (∀ e, 0 ≤ s e) →
        limitIntegrand S v d t F pr ki (fun e => s e) =
          ((limitTerms d t S 0 (hardBlocks S v)).map fun x =>
            x.coeff s * limitIntegrand ∅ x.word d t F pr ki (fun e => x.lengths s e)).sum := by
  intro S v hv d hd t ht F pr ki hf s hs
  rw [← termSum_limitAtLengths]
  exact limitIntegrand_eq_termSum d hd t ht F pr ki _ S v rfl (.inl hv) hf s hs

end

end QED.FourLoop.GroupV.Word

end
