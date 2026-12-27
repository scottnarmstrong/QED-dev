/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.SectorsTwo
public import QED.FourLoop.SetOneD.Num.WordExist

/-!
# The labels of the words with one photon have values

`OneWord.valued_of_prob`: the comparison of a sector with the sectors of any list that has common
rows. `OneWord.valued`: the labels of a word with two loop momenta have values.
`OneWord.Fits`: the checks of the data of a word.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ThreeLoopE.ThmR (Data)

namespace QED.FourLoop.QuenchedLoop.Num.OneWord

noncomputable section

/-- The rows of a sector, by comparison with a sector of a list with common rows. -/
theorem rows_of_prob {P : Prob} {l : List Sector} (hP : Rel.Same P l) (hq : ∀ t, P.sq t = t)
    {k : ℕ} (hk : k < l.length) (hF : P.Fams k) {S : Sector}
    (h : S.likeOK (l.getD k ⟨0, [], []⟩) = true) {s : ℝ}
    (hs : 0 < s ∨ S.still = true ∧ (l.getD k ⟨0, [], []⟩).still = true) :
    S.loopy = true ∧ Sector.Rows S.loops S.lines.length S.detAt (S.phiAt s) := by
  obtain ⟨h1, h2⟩ := hP.sec hk
  have key {t : ℝ} (ht : 0 < t) : Sector.Rows (l.getD k ⟨0, [], []⟩).loops
      (l.getD k ⟨0, [], []⟩).lines.length (l.getD k ⟨0, [], []⟩).detAt
        ((l.getD k ⟨0, [], []⟩).phiAt t) := by
    have A := hF.2.choose t ht
    rw [hq] at A
    revert A
    rw [h1, ← h2]
    exact Sector.rows_of_family
  refine ⟨?_, ?_⟩
  · simp only [Sector.likeOK, Bool.and_eq_true] at h
    exact h.1.2
  · rcases hs with hs | h3
    · exact Sector.rows_congr h (.inl rfl) (key hs)
    · exact Sector.rows_congr h (.inr h3) (key one_pos)

/-- **The labels of a sector have values**, by comparison with a sector of a list with common
rows. -/
theorem valued_of_prob {P : Prob} {l : List Sector} (hP : Rel.Same P l) (hq : ∀ t, P.sq t = t)
    {k : ℕ} (hk : k < l.length) (hF : P.Fams k) {S : Sector}
    (h : S.likeOK (l.getD k ⟨0, [], []⟩) = true) {d s : ℝ} (hd : Irr d)
    (hs : 0 < s ∨ 0 ≤ s ∧ S.still = true ∧ (l.getD k ⟨0, [], []⟩).still = true) :
    (toForm S).Valued (lineEmb S) d s := by
  obtain ⟨h1, h2⟩ := rows_of_prob hP hq hk hF h (s := s) (hs.imp_right And.right)
  exact Sector.valued_of_rows (hs.elim le_of_lt And.left) h1 hd h2

/-- The checks for the existence of the values: the lines are those of the sector `j`, and at rest
those of the sector `0`. -/
def likeOK (W : WordData) (j : ℕ) : Bool := decide (j < 8) &&
  W.loop.likeOK (RelTwo.sectors.getD j ⟨0, [], []⟩) &&
  W.rest.likeOK (RelTwo.sectors.getD 0 ⟨0, [], []⟩) && W.rest.still

/-- **The labels of a word with one photon have values.** -/
theorem valued {W : WordData} {j : ℕ} (h : W.shapeOK = true) (hR : W.restOK = true)
    (hW : likeOK W j = true) {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : W.Valued d s := by
  simp only [likeOK, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨hj, h1⟩, h2⟩, h3⟩ := hW
  obtain ⟨-, hR1, hR2⟩ := WordData.rest_split hR
  have a1 := valued_of_prob RelTwo.same_sectors (fun _ => RelTwo.prob_sq) hj
    (RelTwo.prob_fams j hj) h1 (Rel.irr_of_mem hd) (.inl hs)
  have a2 := valued_of_prob RelTwo.same_sectors (fun _ => RelTwo.prob_sq) (k := 0) (by decide)
    RelTwo.fams0 h2 (Rel.irr_of_mem hd) (.inr ⟨le_rfl, h3, by decide +kernel⟩)
  have key {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) :
      (W.restLabel t).HasValue d 0 := by
    simp only [WordData.termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
    refine Label.hasValue _ (fun i hi => ?_) ht.1.1.2 a2
    have h4 : i < (W.restDen t.1).length := by
      rw [WordData.restDen, List.length_map, List.length_range]
      exact hi
    change 1 ≤ (W.restDen t.1).getD i 0
    rw [List.getD, List.getElem?_eq_getElem h4]
    exact ht.1.1.1.1.2 _ (List.getElem_mem h4)
  exact ⟨fun t ht => Label.hasValue _ (fun i hi => WordData.den_pos h ⟨i, hi⟩)
    (WordData.shape_H h ht).1 a1, fun t ht => key (hR1 t ht), fun t ht => key (hR2 t ht)⟩

/-- **The data of a word pass the checks** against its table: the exponent, the coefficients, the
expansion at rest and the existence of the values. -/
structure Fits (S : Data) (W : WordData) : Prop where
  size : W.line.length = 6 ∧ W.loop.loops = 2
  shape : W.shapeOK = true
  exp : W.expOK S = true
  num : W.numOK S = true
  rest : W.restOK = true
  zero : W.zeroOK = true
  slope : W.slopeOK = true
  like : ∃ j, likeOK W j = true

end

end QED.FourLoop.QuenchedLoop.Num.OneWord
end
