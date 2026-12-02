/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8BananaSector
public import QED.DimReg.ThreeLoopVal8D8SectorCheck

/-!
# Sector decomposition for the I₁₅ face

The order `[5, 6, 3, 4]` puts the independent tadpole last.
The checked affine bounds permit a separate shift of that index.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

/-- The active Schwinger parameters of the sunrise with a tadpole. -/
def d8I15Emb : Fin 4 ↪ Fin 9 where
  toFun := ![5, 6, 3, 4]
  inj' := by decide +kernel

/-- Restriction of the Lee–Pomeransky polynomial to the active I₁₅ coordinates. -/
def d8I15Poly : NPoly :=
  [([1,1,0,1],1), ([1,2,0,1],1), ([2,1,0,1],1), ([1,1,0,2],1), ([0,1,1,1],1), ([0,2,1,1],1),
    ([1,0,1,1],1), ([1,1,1,1],2), ([2,0,1,1],1), ([0,1,1,2],1), ([1,0,1,2],1),
    ([0,1,2,1],1), ([1,0,2,1],1)]

/-- The partial degrees on the I₁₅ face. -/
def d8I15Degrees : List ℕ := [2, 2, 2, 2]

/-- A direction of absolute convergence for the shifted contour. -/
def d8I15Weight : Fin 4 → ℕ := ![1, 3, 3, 4]

def d8I15Trees : List (List ℕ) :=
  [
  [1, 2, 16, 6, 16, 16, 2, 16, 6, 16, 16], [6, 16, 16], [2, 16, 16], [1, 16, 16], [1, 16, 16],
  [2, 16, 16], [6, 16, 16], [1, 6, 16, 2, 16, 16, 2, 16, 6, 16, 16], [1, 2, 16, 6, 16, 16, 2,
  16, 6, 16, 16], [3, 6, 16, 16, 6, 16, 16], [2, 7, 16, 16, 7, 16, 16], [1, 3, 16, 7, 16, 16,
  3, 16, 7, 16, 16], [1, 11, 16, 16, 11, 16, 16], [2, 3, 16, 11, 16, 16, 3, 16, 11, 16, 16],
  [6, 7, 16, 11, 16, 16, 7, 16, 11, 16, 16], [1, 6, 3, 16, 7, 16, 11, 16, 16, 2, 3, 16, 7, 16,
  11, 16, 16, 3, 16, 7, 16, 11, 16, 16, 2, 3, 16, 7, 16, 11, 16, 16, 6, 3, 16, 7, 16, 11, 16,
  16, 3, 16, 7, 16, 11, 16, 16]
  ]

def d8I15Tree (b : ℕ) : SplitTree 4 :=
  let cs := d8I15Trees.getD b []
  ((bananaDecode (cs.length + 1) cs).map Prod.fst).getD .leaf

private def d8I15BoxPoly (fl : List Bool) : NPoly :=
  d8I15Poly.map fun t =>
    ((List.finRange 4).map fun i =>
      if fl.getD i.val false then d8I15Degrees.getD i.val 0 - t.1.getD i.val 0
      else t.1.getD i.val 0, t.2)

private theorem d8I15BoxPoly_eq (fl : List Bool) :
    d8I15BoxPoly fl = boxPolyF (flagSet (N := 4) fl) d8I15Degrees d8I15Poly := by
  simp only [d8I15BoxPoly, boxPolyF, boxExpF, mem_flagSet]

/-- The constant term on the dimension line at four and unit powers. -/
def d8I15Base (f : AffForm) : ℤ :=
  f.1 + ((List.finRange 4).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

private def d8I15FormOk (f : AffForm) : Bool :=
  let A := d8I15Base f
  let B := f.2.2
  let C := f.2.1.getD 3 0
  decide (1 ≤ slopeZ d8I15Weight 3 f ∧ -1 ≤ A ∧ |B| ≤ 4 ∧ |C| ≤ 1 ∧
    (B = 0 → 1 ≤ A) ∧ 1 ≤ 8 * A - 5 * B + 4 * C)

private def d8I15LeafOk (fl : List Bool) (ps : List (Fin 4 × Fin 4)) (m : List ℕ) : Bool :=
  (leafForms d8I15Degrees fl ps m).all d8I15FormOk

private def d8I15Check (b : ℕ) : Bool :=
  let fl := bitsOf 4 b
  d8CheckLeaves (d8I15LeafOk fl) (d8I15Tree b) (prune ((d8I15BoxPoly fl).map Prod.fst))

private theorem d8I15Checks : (List.range 16).all d8I15Check = true := by
  decide +kernel

theorem d8I15Degree_ok : ∀ t ∈ d8I15Poly, ∀ i : Fin 4,
    t.1.getD i 0 ≤ d8I15Degrees.getD i 0 := by decide +kernel

theorem d8I15BoxCheck (T : Finset (Fin 4)) :
    (⟨d8I15Tree (flagIdx (flagsOf T)), [boxPolyF T d8I15Degrees d8I15Poly]⟩ :
      SDCert 4).check = true ∧
    ∀ ps ∈ (d8I15Tree (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm d8I15Degrees (flagsOf T) ps
        (NPoly.minE ((boxPolyF T d8I15Degrees d8I15Poly).pull ps)) k
      let A := d8I15Base f
      let B := f.2.2
      let C := f.2.1.getD 3 0
      1 ≤ slopeZ d8I15Weight 3 f ∧ -1 ≤ A ∧ |B| ≤ 4 ∧ |C| ≤ 1 ∧
        (B = 0 → 1 ≤ A) ∧ 1 ≤ 8 * A - 5 * B + 4 * C := by
  have hl : (flagsOf T).length = 4 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 16 := by simpa [hl] using flagIdx_lt (flagsOf T)
  have hfl : bitsOf 4 (flagIdx (flagsOf T)) = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp d8I15Checks _ (List.mem_range.mpr hb)
  unfold d8I15Check at h
  rw [hfl] at h
  have hpos : ∀ t ∈ d8I15Poly, t.2 ≠ 0 := by decide +kernel
  have hp : ∀ t ∈ d8I15BoxPoly (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hpos u hu
  have hc : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) →
      d8I15LeafOk (flagsOf T) ps u = d8I15LeafOk (flagsOf T) ps v := by
    intro ps u v he
    unfold d8I15LeafOk leafForms
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [leafForm, he]
  have H := d8_sector_of_checkLeaves hc hp h
  rw [d8I15BoxPoly_eq, flagSet_flagsOf] at H
  refine ⟨H.1, fun ps hps k => ?_⟩
  have hK := H.2 ps hps
  unfold d8I15LeafOk leafForms at hK
  simpa only [d8I15FormOk, decide_eq_true_eq] using
    List.all_eq_true.mp hK _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- The checked sector decomposition of the I₁₅ face. -/
def d8I15Sector : LPSectorData 4 where
  G := d8I15Poly
  D := d8I15Degrees
  tree T := d8I15Tree (flagIdx (flagsOf T))
  deg := d8I15Degree_ok
  check T := (d8I15BoxCheck T).1

end QED.DimReg.ThreeLoop
