/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.OneTermWords
public import QED.FourLoop.SetOneD.Num.WordOneCheckA
public import QED.FourLoop.SetOneD.Num.WordOneCheckB
public import QED.FourLoop.SetOneD.Num.WordOneCheckC

/-!
# The words with one photon and one mass insertion as combinations of values

`oneComb l` is the explicit combination of the word `l`: the labels of the function `H` of the word
at the momentum `s`, and those of `H 0` and `H' 0` at rest.

* `wordOne`: for each of the twelve words, `s` times the integral of term 0 of the table, divided
  by the factors `loopGamma`, is this combination.
-/

@[expose] public section

open MeasureTheory
open QED.ThreeLoopE.ThmR (Data)
open QED.ChainProof.SetEThree (posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- A word whose data pass the checks is the combination of the data. -/
theorem OneWord.Fits.wordOne {l : List (Letter 1)} {S : Data} {W : WordData}
    (h : OneWord.Fits S W) (hl : l ∈ loopWords 1 1) (hS : oneTableD l = S) :
    WordOne oneTableD l W.comb := by
  have hI : ∀ d ∈ Dims, ∀ s, 0 < s →
      IntegrableOn (pieceAt (only S 0) d s) (posT W.line.length) := by
    intro d hd s hs
    rw [h.size.1, ← hS]
    exact (termsIntegrable d hd s hs).2 l hl 0
  obtain ⟨j, hj⟩ := h.like
  have := WordData.expands h.shape h.exp h.num h.rest h.zero h.slope hI
    fun d hd s hs => OneWord.valued h.shape h.rest hj hd hs
  rw [h.size.1, h.size.2] at this
  rw [WordOne, hS]
  exact this

/-- The words and their data. -/
def oneWordData : List (List ℕ × WordData) := [
  (M00113.word.map massCode, OneWord.data00113),
  (M00131.word.map massCode, OneWord.data00131),
  (M00311.word.map massCode, OneWord.data00311),
  (M01013.word.map massCode, OneWord.data01013),
  (M01031.word.map massCode, OneWord.data01031),
  (M01103.word.map massCode, OneWord.data01103),
  (M01130.word.map massCode, OneWord.data01130),
  (M01301.word.map massCode, OneWord.data01301),
  (M01310.word.map massCode, OneWord.data01310),
  (M03011.word.map massCode, OneWord.data03011),
  (M03101.word.map massCode, OneWord.data03101),
  (M03110.word.map massCode, OneWord.data03110)]

/-- **The combination of a word with one photon and one mass insertion.** -/
def oneComb (l : List (Letter 1)) : Comb :=
  ((oneWordData.lookup (l.map massCode)).map WordData.comb).getD []

/-- **The twelve words with one photon and one mass insertion are combinations of values.** -/
theorem wordOne : ∀ l ∈ loopWords 1 1, WordOne oneTableD l (oneComb l) := by
  intro l hl
  have h := oneWords l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OneWord.fits00113.wordOne hl rfl
  · exact OneWord.fits00131.wordOne hl rfl
  · exact OneWord.fits00311.wordOne hl rfl
  · exact OneWord.fits01013.wordOne hl rfl
  · exact OneWord.fits01031.wordOne hl rfl
  · exact OneWord.fits01103.wordOne hl rfl
  · exact OneWord.fits01130.wordOne hl rfl
  · exact OneWord.fits01301.wordOne hl rfl
  · exact OneWord.fits01310.wordOne hl rfl
  · exact OneWord.fits03011.wordOne hl rfl
  · exact OneWord.fits03101.wordOne hl rfl
  · exact OneWord.fits03110.wordOne hl rfl

end

end QED.FourLoop.QuenchedLoop.Num
end
