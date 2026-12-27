/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.DimReg.GaussCert.Prod
public import QED.DimReg.GaussCert.Route
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# A label of `f3i` with a numerator is a label of `f3a`

The certificate of `f3i` with the massive photon 0 has a master with a numerator. The change of the
loop momenta `k₂ → k₂ - k₀` maps its four lines and its numerator to lines and a numerator of the
family `f3a`, so it has the value of a label of that family (`labelVal_i0_a0`).

The two sectors have different sets of lines. Therefore both labels are compared with a label of a
third sector, which has only the four lines; the other five variables of `f3a` are its numerators.
`linkProb` has the sectors of `prob` and this one, with the number 31.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- The sectors of `prob`, and the sector of the four lines. -/
def linkProb : Prob := ⟨3, -1, 0, prob.secs ++ [⟨4, 5, [⟨0, 1, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨1, 0,
  [1, 1, 0, 1], [1, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩, ⟨1, 0, [0, 0, 1, 1], [0, 0, 1,
  1]⟩, ⟨0, 0, [0, 0, 1, 0], [0, 0, 1, 0]⟩, ⟨0, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [1, 0, 0,
  1], [1, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 1], [0, 1, 0, 1]⟩, ⟨0, 0, [1, 0, 1, 0], [1, 0, 1, 0]⟩]⟩]⟩

theorem linkProb_sec {k : ℕ} (hk : k < 31) : linkProb.sec k = prob.sec k := by
  rw [Prob.sec, Prob.sec, linkProb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk]

/-- A label of `prob` has the same value in `linkProb`. -/
theorem value_linkProb (d t : ℝ) {κ : ℕ} (hκ : κ / 16 ^ 9 < 31) :
    linkProb.value d t κ = prob.value d t κ := by
  have h := Prob.value_shift (P := linkProb) (P₁ := prob) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (linkProb_sec hκ) (prob_le _)
  rwa [zero_mul, add_zero] at h

theorem fine_linkProb {d t : ℝ} (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 31) :
    linkProb.Fine d t k := by
  have h := (fams k hk).fine hd ht
  unfold Prob.Fine at h ⊢
  rw [linkProb_sec hk]
  exact h

/-- The polynomials of the sector of the four lines. -/
def tabLink : Tab := ⟨[([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0],
  1)], [([0, 1, 1, 2], 1, 0), ([0, 1, 2, 1], 1, 0), ([0, 2, 1, 1], 1, 0), ([1, 0, 1, 2], 1, 0),
  ([1, 0, 2, 1], 1, 0), ([1, 1, 0, 2], 1, 0), ([1, 1, 1, 1], 2, 1), ([1, 1, 2, 0], 1, 0), ([1, 2,
  0, 1], 1, 0), ([1, 2, 1, 0], 1, 0), ([2, 0, 1, 1], 0, 1), ([2, 1, 0, 1], 0, 1), ([2, 1, 1, 0],
  0, 1)]⟩

/-- The rows of the sector of the four lines. -/
def rowsLink : List (List ℤ) := [[-1, -1, -1, -1, 4], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1,
  1, -1], [0, 1, 0, 0, 0], [0, 1, 0, 1, -1], [0, 1, 1, 0, -1], [0, 1, 1, 1, -2], [1, 0, 0, 0, 0],
  [1, 0, 0, 1, -1], [1, 0, 1, 0, -1], [1, 0, 1, 1, -2], [1, 1, 0, 0, -1], [1, 1, 0, 1, -2], [1, 1,
  1, 0, -2], [1, 1, 1, 1, -3]]

/-- The completeness of these rows. -/
def coneLink : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, -3], [[0, 0, 0, 3, 1], [0, 0, 3, 0,
  1], [0, 3, 0, 0, 1], [3, 0, 0, 0, 1]]), ([0, 1, 1, 1, -2], [[1, 0, 0, 2, 1], [1, 0, 2, 0, 1],
  [1, 2, 0, 0, 1], [2, 0, 0, 2, 1], [2, 0, 2, 0, 1], [2, 2, 0, 0, 1]]), ([1, 0, 0, 1, -1], [[0, 0,
  2, 1, 1], [0, 0, 3, 1, 1], [0, 2, 0, 1, 1], [0, 3, 0, 1, 1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]),
  ([1, 1, 1, 0, -2], [[0, 0, 2, 2, 1], [0, 2, 0, 2, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1, 1]]), ([0,
  1, 1, 0, -1], [[1, 0, 1, 2, 1], [1, 1, 0, 2, 1], [2, 0, 1, 1, 1], [2, 1, 0, 1, 1]]), ([0, 0, 1,
  1, -1], [[1, 1, 1, 0, 1], [1, 2, 1, 0, 1], [2, 1, 1, 0, 1]]), ([1, 0, 1, 1, -2], [[0, 1, 1, 1,
  1], [0, 2, 1, 1, 1], [1, 2, 0, 1, 1]]), ([1, 0, 1, 0, -1], [[0, 1, 1, 2, 1]]), ([0, 1, 0, 1,
  -1], [[1, 1, 2, 0, 1]]), ([1, 1, 0, 1, -2], [[0, 1, 2, 1, 1], [1, 0, 2, 1, 1]]), ([1, 1, 0, 0,
  -1], [])]

theorem famsOnLink :
    linkProb.FamsOn 31 ((tabLink.polyU ++ tabLink.polyΦ).map Prod.fst) rowsLink :=
  Prob.famsOn_of_check (τ := tabLink) (U := rowsLink) (w := [1, 2, 2, 2])
    (h := 2) (C := coneLink) (D := 1)
    (A := [[1, 0, 0, 0], [-1, 1, 0, 0], [1, -1, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The change of the momenta `k₂ → k₂ - k₀` from `f3i` with the massive photon 0. -/
def linkI0 : Route := ⟨18, 31, [.kept 0, .lin ⟨[(5, 1)], 0, 0, 0⟩, .lin ⟨[(0, 2), (4, 2), (8,
  -1)], 0, 0, -2⟩, .lin ⟨[(6, 1)], 0, 0, 0⟩, .kept 1, .kept 2, .kept 3, .lin ⟨[(0, 1), (1, 1), (5,
  1), (6, -1), (7, -1)], 1, 1, -1⟩, .lin ⟨[(4, 1)], 0, 0, 0⟩], [0, 4, 5, 6], [[1, 0, 0, 0], [0, 1,
  0, 0], [1, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [-1, 0, 1]], [([1, 0, 0, 0], [1, 0,
  0, 0]), ([1, 1, 0, 1], [1, 1, 0, 1]), ([1, 1, 1, 1], [1, 1, 1, 1]), ([1, 0, 1, 1], [1, 0, 1,
  1]), ([1, 0, 1, 0], [1, 0, 1, 0]), ([0, 1, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 1], [1, 0, 0, 1]),
  ([0, 1, 0, 1], [0, 1, 0, 1]), ([2, 0, 1, 0], [2, 0, 1, 0])]⟩

/-- The four lines in `f3a` with the massive photon 0. The momenta do not change. -/
def linkA0 : Route := ⟨0, 31, [.kept 0, .lin ⟨[(5, 1)], 0, 0, 0⟩, .lin ⟨[(4, 1)], 0, 0, 0⟩, .lin
  ⟨[(6, 1)], 0, 0, 0⟩, .kept 1, .lin ⟨[(7, 1)], 0, 0, 0⟩, .kept 2, .kept 3, .lin ⟨[(8, 1)], 0, 0,
  0⟩], [0, 4, 6, 7], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1,
  0], [0, 0, 1]], [([1, 0, 0, 0], [1, 0, 0, 0]), ([1, 1, 0, 1], [1, 1, 0, 1]), ([0, 1, 1, 1], [0,
  1, 1, 1]), ([0, 0, 1, 1], [0, 0, 1, 1]), ([0, 0, 1, 0], [0, 0, 1, 0]), ([0, 1, 0, 0], [0, 1, 0,
  0]), ([1, 0, 0, 1], [1, 0, 0, 1]), ([0, 1, 0, 1], [0, 1, 0, 1]), ([1, 0, 1, 0], [1, 0, 1, 0])]⟩

theorem linkI0_ok : linkI0.ok linkProb = true := by decide +kernel

theorem linkA0_ok : linkA0.ok linkProb = true := by decide +kernel

/-- **The label `[1, 0, 0, 0, 1, 1, 1, 0, -1]` of `f3i` has the value of the label
`[1, 0, -1, 0, 1, 0, 1, 1, 0]` of `f3a`**, both with the massive photon 0. -/
theorem value_i0_a0 {d t : ℝ} (h0 : 0 < d) (hd : Irr d) (ht : 0 < t) :
    prob.value d t 1260161295975 = prob.value d t 27773068647 := by
  have hs : linkProb.Fine d t 31 := famsOnLink.fams.fine hd ht
  rw [← value_linkProb d t (κ := 1260161295975) (by norm_num),
    ← value_linkProb d t (κ := 27773068647) (by norm_num),
    Route.relation (κ' := 2157791573879) linkI0_ok h0 (fine_linkProb hd ht (by decide +kernel)) hs
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp [Fits, linkI0, dgt]),
    Route.relation (κ' := 2157791573879) linkA0_ok h0 (fine_linkProb hd ht (by decide +kernel)) hs
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp [Fits, linkA0, dgt])]
  rfl

/-- **The same for the real parts**, in the form of the statement. -/
theorem labelVal_i0_a0 {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    labelVal prob d T 1260161295975 = labelVal prob d T 27773068647 := by
  rw [labelVal, labelVal, value_i0_a0 (zero_lt_four.trans hd.1) (irr_of_dims hd) hT]

end QED.FourLoop.SetThree.Num
