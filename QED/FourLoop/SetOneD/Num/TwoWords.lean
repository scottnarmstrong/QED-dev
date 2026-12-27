/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TwoPack
public import QED.FourLoop.SetOneD.Num.WordOne

/-!
# The sum of the words with one photon and one mass insertion

`photonOne_total`: the sum of the twelve words as sums over three lists of labels, at the momentum
`s` and at rest.
-/

@[expose] public section

open QED.FourLoop.QuenchedLoop.Electron
open QED.ThreeLoopE.ThmR (Data)

namespace QED.FourLoop.QuenchedLoop.Num.TwoLoop

open OneWord

noncomputable section

/-- The twelve words. -/
def letters : List (List (Letter 1)) := [M00113.word, M00131.word, M00311.word, M01013.word,
  M01031.word, M01103.word, M01130.word, M01301.word, M01310.word, M03011.word, M03101.word,
  M03110.word]

/-- The data of the twelve words. -/
def words : List WordData := [data00113, data00131, data00311, data01013, data01031, data01103,
  data01130, data01301, data01310, data03011, data03101, data03110]

/-- The labels of the words at the momentum `s`. -/
def labelsS : List (Label × List (ℕ × ℕ × ℤ)) := words.flatMap termsS

/-- The labels of the words at rest. -/
def labelsZero : List (Label × List (ℕ × ℕ × ℤ)) := words.flatMap fun W => termsR W W.H₀

/-- The labels of the derivatives of the words at rest. -/
def labelsOne : List (Label × List (ℕ × ℕ × ℤ)) := words.flatMap fun W => termsR W W.H₁

theorem loops_labels : (∀ t ∈ labelsS, t.1.sector.loops = 2) ∧
    (∀ t ∈ labelsZero, t.1.sector.loops = 2) ∧ ∀ t ∈ labelsOne, t.1.sector.loops = 2 := by
  have h : ∀ W ∈ words, W.loop.loops = 2 ∧ W.rest.loops = 2 := by decide +kernel
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;>
    obtain ⟨W, hW, ht⟩ := List.mem_flatMap.1 ht <;> obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
  · exact (h W hW).1
  · exact (h W hW).2
  · exact (h W hW).2

theorem letters_eq : loopWords 1 1 = letters.toFinset ∧ letters.Nodup := by decide +kernel

/-- A word and its data. -/
def Fit (l : List (Letter 1)) (W : WordData) : Prop :=
  WordOne oneTableD l W.comb ∧ W.shapeOK = true ∧ W.restOK = true ∧
    W.loop.loops = 2 ∧ W.rest.loops = 2

theorem Fit.of {S : Data} {W : WordData} (h : Fits S W) {l : List (Letter 1)}
    (hl : l ∈ loopWords 1 1) (hS : oneTableD l = S) (h2 : W.loop.loops = 2 ∧ W.rest.loops = 2) :
    Fit l W := ⟨h.wordOne hl hS, h.shape, h.rest, h2⟩

theorem fit_words : List.Forall₂ Fit letters words := by
  have h : ∀ l ∈ letters, l ∈ loopWords 1 1 := fun l hl => by
    rw [letters_eq.1]; exact List.mem_toFinset.2 hl
  simp only [letters, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact .cons (.of fits00113 a1 rfl ⟨rfl, rfl⟩) <| .cons (.of fits00131 a2 rfl ⟨rfl, rfl⟩) <|
    .cons (.of fits00311 a3 rfl ⟨rfl, rfl⟩) <| .cons (.of fits01013 a4 rfl ⟨rfl, rfl⟩) <|
    .cons (.of fits01031 a5 rfl ⟨rfl, rfl⟩) <| .cons (.of fits01103 a6 rfl ⟨rfl, rfl⟩) <|
    .cons (.of fits01130 a7 rfl ⟨rfl, rfl⟩) <| .cons (.of fits01301 a8 rfl ⟨rfl, rfl⟩) <|
    .cons (.of fits01310 a9 rfl ⟨rfl, rfl⟩) <| .cons (.of fits03011 a10 rfl ⟨rfl, rfl⟩) <|
    .cons (.of fits03101 a11 rfl ⟨rfl, rfl⟩) <| .cons (.of fits03110 a12 rfl ⟨rfl, rfl⟩) .nil

/-- **The sum of the twelve words** from the lists of their labels. -/
theorem photonOne_total {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    12 * s * photonOne oneTableD (only · 0) d s = (total labelsS d s false -
      total labelsZero d s true - s / (2 * d) * total labelsOne d s true) / loopGamma d ^ 2 := by
  have key {ls : List (List (Letter 1))} {Ws : List WordData} (h : List.Forall₂ Fit ls Ws) :
      (ls.map fun l => s * tableInt 6 (only (oneTableD l) 0) d s / loopGamma d ^ 2).sum =
        (total (Ws.flatMap termsS) d s false -
          total (Ws.flatMap fun W => termsR W W.H₀) d s true -
          s / (2 * d) * total (Ws.flatMap fun W => termsR W W.H₁) d s true) /
            loopGamma d ^ 2 := by
    induction h with
    | nil => simp [total]
    | cons h1 _ ih =>
      obtain ⟨a1, a2, a3, a4⟩ := h1
      have b := a1 d hd s hs
      simp only at b
      rw [List.map_cons, List.sum_cons, ih, b, comb_total a2 a3 a4]
      simp only [List.flatMap_cons, total_append]
      ring
  rw [labelsS, labelsZero, labelsOne, ← key fit_words, photonOne, letters_eq.1,
    List.sum_toFinset _ letters_eq.2]
  simp only [mul_div_assoc, List.sum_map_mul_left]
  simp only [div_eq_mul_inv, List.sum_map_mul_right]
  ring

end

end QED.FourLoop.QuenchedLoop.Num.TwoLoop
