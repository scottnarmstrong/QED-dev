/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8BananaSector
public import QED.DimReg.ThreeLoopVal8D8SectorDecode

/-!
# Sector decomposition for the I8 face

The active order is `[3, 6, 4, 7, 5]`. The affine
bounds certify continuation and convergence on the comparison strip.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

/-- The active Schwinger parameters of the master. -/
def d8I8Emb : Fin 5 ↪ Fin 9 where
  toFun := ![3, 6, 4, 7, 5]
  inj' := by decide +kernel

/-- Restriction of the Lee–Pomeransky polynomial to the active I8 coordinates. -/
def d8I8Poly : NPoly :=
  [([0, 1, 0, 1, 1],1), ([0, 1, 0, 2, 1],1), ([0, 2, 0, 1, 1],1), ([0, 1, 0, 1, 2],1), ([0, 1,
    1, 1, 0],1), ([0, 1, 1, 2, 0],1), ([0, 2, 1, 1, 0],1), ([0, 1, 1, 0, 1],1), ([0, 1, 1, 1,
    1],2), ([0, 2, 1, 0, 1],1), ([0, 1, 1, 0, 2],1), ([0, 1, 2, 1, 0],1), ([0, 1, 2, 0, 1],1),
    ([1, 1, 0, 1, 0],1), ([1, 1, 0, 2, 0],1), ([1, 2, 0, 1, 0],1), ([1, 0, 0, 1, 1],1), ([1, 0,
    0, 2, 1],1), ([1, 1, 0, 1, 1],2), ([1, 0, 0, 1, 2],1), ([1, 0, 1, 1, 0],1), ([1, 0, 1, 2,
    0],1), ([1, 1, 1, 0, 0],1), ([1, 1, 1, 1, 0],4), ([1, 2, 1, 0, 0],1), ([1, 0, 1, 0, 1],1),
    ([1, 0, 1, 1, 1],2), ([1, 1, 1, 0, 1],2), ([1, 0, 1, 0, 2],1), ([1, 0, 2, 1, 0],1), ([1, 1,
    2, 0, 0],1), ([1, 0, 2, 0, 1],1), ([2, 1, 0, 1, 0],1), ([2, 0, 0, 1, 1],1), ([2, 0, 1, 1,
    0],1), ([2, 1, 1, 0, 0],1), ([2, 0, 1, 0, 1],1)]

/-- The partial degrees on the I8 face. -/
def d8I8Degrees : List ℕ := [2, 2, 2, 2, 2]

/-- A direction of absolute convergence for the shifted contour. -/
def d8I8Weight : Fin 5 → ℕ := ![1, 2, 1, 2, 1]

def d8I8Trees : List (List ℕ) :=
  [
  [1, 15, 4, 16, 36, 22, 36, 36, 10, 2, 3, 36, 22, 36, 36, 16, 36, 22, 36, 36, 2, 3, 36, 9, 36,
  36, 8, 9, 36, 36, 36, 4, 16, 36, 22, 36, 36, 10, 2, 3, 36, 22, 36, 36, 16, 36, 22, 36, 36, 2,
  3, 36, 9, 36, 36, 8, 9, 36, 36, 36, 15, 4, 16, 36, 22, 36, 36, 10, 2, 3, 36, 22, 36, 36, 16,
  36, 22, 36, 36, 2, 3, 36, 9, 36, 36, 8, 9, 36, 36, 36, 4, 16, 36, 22, 36, 36, 10, 2, 3, 36,
  22, 36, 36, 16, 36, 22, 36, 36, 2, 3, 36, 9, 36, 36, 8, 9, 36, 36, 36], [15, 10, 16, 36, 22,
  36, 36, 8, 9, 36, 36, 36, 10, 16, 36, 22, 36, 36, 8, 9, 36, 36, 36], [15, 4, 16, 36, 22, 36,
  36, 2, 3, 36, 36, 36, 4, 16, 36, 22, 36, 36, 2, 3, 36, 36, 36], [1, 15, 36, 36, 15, 36, 36],
  [1, 22, 4, 36, 10, 36, 36, 3, 36, 9, 36, 36, 22, 4, 36, 10, 36, 36, 3, 36, 9, 36, 36], [2, 9,
  22, 36, 36, 10, 36, 36, 9, 22, 36, 36, 10, 36, 36], [8, 3, 22, 36, 36, 4, 36, 36, 3, 22, 36,
  36, 4, 36, 36], [1, 2, 36, 8, 36, 36, 2, 36, 8, 36, 36], [1, 16, 4, 36, 10, 36, 36, 2, 36, 8,
  36, 36, 16, 4, 36, 10, 36, 36, 2, 36, 8, 36, 36], [3, 8, 16, 36, 36, 10, 36, 36, 8, 16, 36,
  36, 10, 36, 36], [9, 2, 16, 36, 36, 4, 36, 36, 2, 16, 36, 36, 4, 36, 36], [1, 3, 36, 9, 36,
  36, 3, 36, 9, 36, 36], [1, 15, 36, 36, 15, 36, 36], [2, 3, 36, 15, 36, 36, 3, 36, 15, 36, 36],
  [8, 9, 36, 15, 36, 36, 9, 36, 15, 36, 36], [1, 15, 9, 2, 36, 8, 36, 36, 2, 3, 36, 36, 36, 8,
  3, 36, 9, 36, 36, 2, 3, 36, 36, 36, 15, 3, 2, 36, 8, 36, 36, 8, 9, 36, 36, 36, 2, 3, 36, 9,
  36, 36, 8, 9, 36, 36, 36], [1, 15, 36, 36, 15, 36, 36], [4, 15, 36, 36, 15, 36, 36], [10, 15,
  36, 36, 15, 36, 36], [1, 15, 10, 36, 4, 36, 36, 10, 36, 4, 36, 36, 15, 4, 36, 10, 36, 36, 4,
  36, 10, 36, 36], [1, 16, 36, 36, 16, 36, 36], [2, 4, 36, 16, 36, 36, 4, 36, 16, 36, 36], [8,
  10, 36, 16, 36, 36, 10, 36, 16, 36, 36], [1, 10, 2, 36, 8, 36, 16, 36, 36, 4, 2, 36, 8, 36,
  16, 36, 36, 2, 36, 8, 36, 16, 36, 36, 4, 2, 36, 8, 36, 16, 36, 36, 10, 2, 36, 8, 36, 16, 36,
  36, 2, 36, 8, 36, 16, 36, 36], [1, 22, 36, 36, 22, 36, 36], [3, 4, 36, 22, 36, 36, 4, 36, 22,
  36, 36], [9, 10, 36, 22, 36, 36, 10, 36, 22, 36, 36], [1, 10, 3, 36, 9, 36, 22, 36, 36, 4, 3,
  36, 9, 36, 22, 36, 36, 3, 36, 9, 36, 22, 36, 36, 4, 3, 36, 9, 36, 22, 36, 36, 10, 3, 36, 9,
  36, 22, 36, 36, 3, 36, 9, 36, 22, 36, 36], [15, 1, 22, 36, 16, 36, 36, 22, 36, 16, 36, 36, 1,
  16, 36, 22, 36, 36, 16, 36, 22, 36, 36], [15, 22, 2, 3, 4, 36, 36, 36, 36, 16, 2, 3, 4, 36,
  36, 36, 36, 2, 3, 4, 36, 36, 36, 36, 16, 2, 3, 4, 36, 36, 36, 36, 22, 2, 3, 4, 36, 36, 36, 36,
  2, 3, 4, 36, 36, 36, 36], [15, 22, 8, 9, 10, 36, 36, 36, 36, 16, 8, 9, 10, 36, 36, 36, 36, 8,
  9, 10, 36, 36, 36, 36, 16, 8, 9, 10, 36, 36, 36, 36, 22, 8, 9, 10, 36, 36, 36, 36, 8, 9, 10,
  36, 36, 36, 36], [1, 15, 10, 2, 9, 36, 22, 3, 36, 36, 36, 9, 8, 36, 16, 36, 36, 22, 36, 16,
  36, 36, 4, 2, 9, 36, 22, 3, 36, 36, 36, 9, 8, 36, 16, 36, 36, 22, 36, 16, 36, 36, 3, 2, 36, 8,
  36, 16, 36, 36, 9, 8, 36, 16, 36, 36, 22, 36, 16, 36, 36, 10, 3, 8, 36, 16, 2, 36, 36, 36, 8,
  9, 36, 22, 36, 36, 16, 36, 22, 36, 36, 4, 3, 8, 36, 16, 2, 36, 36, 36, 8, 9, 36, 22, 36, 36,
  16, 36, 22, 36, 36, 2, 3, 36, 9, 36, 22, 36, 36, 8, 9, 36, 22, 36, 36, 16, 36, 22, 36, 36, 15,
  4, 8, 3, 36, 22, 9, 36, 36, 36, 3, 2, 36, 16, 36, 36, 22, 36, 16, 36, 36, 10, 8, 3, 36, 22, 9,
  36, 36, 36, 3, 2, 36, 16, 36, 36, 22, 36, 16, 36, 36, 3, 2, 36, 8, 36, 16, 36, 36, 9, 8, 36,
  16, 36, 36, 22, 36, 16, 36, 36, 4, 9, 2, 36, 16, 8, 36, 36, 36, 2, 3, 36, 22, 36, 36, 16, 36,
  22, 36, 36, 10, 9, 2, 36, 16, 8, 36, 36, 36, 2, 3, 36, 22, 36, 36, 16, 36, 22, 36, 36, 2, 3,
  36, 9, 36, 22, 36, 36, 8, 9, 36, 22, 36, 36, 16, 36, 22, 36, 36]
  ]

def d8I8Tree (b : ℕ) : SplitTree 5 :=
  let cs := d8I8Trees.getD b []
  d8DecodeTree 5 cs

private def d8I8BoxPoly (fl : List Bool) : NPoly :=
  d8I8Poly.map fun t =>
    ((List.finRange 5).map fun i =>
      if fl.getD i.val false then d8I8Degrees.getD i.val 0 - t.1.getD i.val 0
      else t.1.getD i.val 0, t.2)

private theorem d8I8BoxPoly_eq (fl : List Bool) :
    d8I8BoxPoly fl = boxPolyF (flagSet (N := 5) fl) d8I8Degrees d8I8Poly := by
  simp only [d8I8BoxPoly, boxPolyF, boxExpF, mem_flagSet]

/-- The constant term on the dimension line at four and unit powers. -/
def d8I8Base (f : AffForm) : ℤ :=
  f.1 + ((List.finRange 5).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

private def d8I8FormOk (f : AffForm) : Bool :=
  let A := d8I8Base f
  let B := f.2.2
  decide (1 ≤ slopeZ d8I8Weight 2 f ∧ -1 ≤ A ∧ |B| ≤ 6 ∧
      (B = 0 → 1 ≤ A) ∧ 0 < 25 * A - 9 * B ∧ 0 < 25 * A - 11 * B)

private def d8I8LeafOk (fl : List Bool) (ps : List (Fin 5 × Fin 5)) (m : List ℕ) : Bool :=
  (leafForms d8I8Degrees fl ps m).all d8I8FormOk

private def d8I8Check (b : ℕ) : Bool :=
  let fl := bitsOf 5 b
  d8CheckLeaves (d8I8LeafOk fl) (d8I8Tree b) (prune ((d8I8BoxPoly fl).map Prod.fst))

private theorem d8I8Checks : (List.range 32).all d8I8Check = true := by
  decide +kernel

theorem d8I8Degree_ok : ∀ t ∈ d8I8Poly, ∀ i : Fin 5,
    t.1.getD i 0 ≤ d8I8Degrees.getD i 0 := by decide +kernel

theorem d8I8BoxCheck (T : Finset (Fin 5)) :
    (⟨d8I8Tree (flagIdx (flagsOf T)), [boxPolyF T d8I8Degrees d8I8Poly]⟩ :
      SDCert 5).check = true ∧
    ∀ ps ∈ (d8I8Tree (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm d8I8Degrees (flagsOf T) ps
        (NPoly.minE ((boxPolyF T d8I8Degrees d8I8Poly).pull ps)) k
      let A := d8I8Base f
      let B := f.2.2
      1 ≤ slopeZ d8I8Weight 2 f ∧ -1 ≤ A ∧ |B| ≤ 6 ∧
        (B = 0 → 1 ≤ A) ∧ 0 < 25 * A - 9 * B ∧ 0 < 25 * A - 11 * B := by
  have hl : (flagsOf T).length = 5 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 32 := by simpa [hl] using flagIdx_lt (flagsOf T)
  have hfl : bitsOf 5 (flagIdx (flagsOf T)) = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp d8I8Checks _ (List.mem_range.mpr hb)
  unfold d8I8Check at h
  rw [hfl] at h
  have hpos : ∀ t ∈ d8I8Poly, t.2 ≠ 0 := by decide +kernel
  have hp : ∀ t ∈ d8I8BoxPoly (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hpos u hu
  have hc : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) →
      d8I8LeafOk (flagsOf T) ps u = d8I8LeafOk (flagsOf T) ps v := by
    intro ps u v he
    unfold d8I8LeafOk leafForms
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [leafForm, he]
  have H := d8_sector_of_checkLeaves hc hp h
  rw [d8I8BoxPoly_eq, flagSet_flagsOf] at H
  refine ⟨H.1, fun ps hps k => ?_⟩
  have hK := H.2 ps hps
  unfold d8I8LeafOk leafForms at hK
  simpa only [d8I8FormOk, decide_eq_true_eq] using
    List.all_eq_true.mp hK _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- The checked sector decomposition of the I8 face. -/
def d8I8Sector : LPSectorData 5 where
  G := d8I8Poly
  D := d8I8Degrees
  tree T := d8I8Tree (flagIdx (flagsOf T))
  deg := d8I8Degree_ok
  check T := (d8I8BoxCheck T).1

end QED.DimReg.ThreeLoop
