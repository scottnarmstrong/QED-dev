/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8UnitPowers
public import QED.DimReg.ThreeLoopVal8D8SectorDecode

/-!
# Sector decomposition for I₁₇

The parameters are ordered as `D₃, D₆, D₇, D₈`. The trees come from an untrusted
search and are checked by the kernel, as are the bounds on the exponents `A - B ε` of the leaves
in dimension `4 - 2ε` at unit powers.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of I₁₇. -/
def f3cI17Poly : NPoly :=
  [([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]

/-- The partial degrees of the polynomial. -/
def f3cI17Degrees : List ℕ := [2, 1, 1, 1]

/-- The splitting trees in preorder, ordered by the box flag index. -/
def f3cI17Trees : List (List ℕ) := [
  [8, 3, 1, 2, 36, 15, 36, 36, 9, 36, 15, 36, 36, 1, 2, 36, 15, 36, 36, 15, 36, 9, 36, 36, 3, 1,
    2, 36, 15, 36, 36, 9, 36, 15, 36, 36, 15, 2, 1, 36, 36, 36, 9, 1, 36, 36, 36],
  [15, 8, 9, 36, 36, 36, 9, 8, 36, 36, 36],
  [15, 2, 3, 36, 36, 36, 3, 2, 36, 36, 36],
  [15, 36, 36],
  [9, 1, 3, 36, 36, 36, 3, 1, 36, 36, 36],
  [9, 36, 36],
  [3, 36, 36],
  [36],
  [8, 1, 2, 36, 36, 36, 2, 1, 36, 36, 36],
  [8, 36, 36],
  [2, 36, 36],
  [36],
  [1, 36, 36],
  [36],
  [36],
  [8, 15, 3, 36, 3, 36, 36, 2, 36, 2, 36, 36, 9, 3, 36, 3, 36, 36, 1, 36, 1, 36, 36]]

/-- The splitting tree of a box. -/
def f3cI17Tree (b : ℕ) : SplitTree 4 := d8DecodeTree 4 (f3cI17Trees.getD b [])

private def f3cI17BoxPoly (fl : List Bool) : NPoly :=
  f3cI17Poly.map fun t =>
    ((List.finRange 4).map fun i =>
      if fl.getD i.val false then f3cI17Degrees.getD i.val 0 - t.1.getD i.val 0
      else t.1.getD i.val 0, t.2)

private theorem f3cI17BoxPoly_eq (fl : List Bool) :
    f3cI17BoxPoly fl = boxPolyF (flagSet (N := 4) fl) f3cI17Degrees f3cI17Poly := by
  simp only [f3cI17BoxPoly, boxPolyF, boxExpF, mem_flagSet]

/-- The bounds on a leaf exponent `A - B ε`. -/
def f3cI17Bounds (A B : ℤ) : Prop :=
  -2 ≤ A ∧ |B| ≤ 6 ∧ (B = 0 → 1 ≤ A)

instance (A B : ℤ) : Decidable (f3cI17Bounds A B) := by
  unfold f3cI17Bounds
  infer_instance

private def f3cI17LeafOk (fl : List Bool) (ps : List (Fin 4 × Fin 4)) (m : List ℕ) : Bool :=
  (leafForms f3cI17Degrees fl ps m).all fun f => decide (f3cI17Bounds (d8UnitBase (N := 4) f) f.2.2)

private def f3cI17Check (b : ℕ) : Bool :=
  let fl := bitsOf 4 b
  d8CheckLeaves (f3cI17LeafOk fl) (f3cI17Tree b) (prune ((f3cI17BoxPoly fl).map Prod.fst))

private theorem f3cI17Checks : (List.range 16).all f3cI17Check = true := by
  decide +kernel

theorem f3cI17BoxCheck (T : Finset (Fin 4)) :
    (⟨f3cI17Tree (flagIdx (flagsOf T)), [boxPolyF T f3cI17Degrees f3cI17Poly]⟩ :
      SDCert 4).check = true ∧
    ∀ ps ∈ (f3cI17Tree (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm f3cI17Degrees (flagsOf T) ps
        (NPoly.minE ((boxPolyF T f3cI17Degrees f3cI17Poly).pull ps)) k
      f3cI17Bounds (d8UnitBase (N := 4) f) f.2.2 := by
  have hl : (flagsOf T).length = 4 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 16 := by simpa [hl] using flagIdx_lt (flagsOf T)
  have hfl : bitsOf 4 (flagIdx (flagsOf T)) = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp f3cI17Checks _ (List.mem_range.mpr hb)
  unfold f3cI17Check at h
  rw [hfl] at h
  have hpos : ∀ t ∈ f3cI17Poly, t.2 ≠ 0 := by decide +kernel
  have hp : ∀ t ∈ f3cI17BoxPoly (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hpos u hu
  have hc : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) →
      f3cI17LeafOk (flagsOf T) ps u = f3cI17LeafOk (flagsOf T) ps v := by
    intro ps u v he
    unfold f3cI17LeafOk leafForms
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [leafForm, he]
  have H := d8_sector_of_checkLeaves hc hp h
  rw [f3cI17BoxPoly_eq, flagSet_flagsOf] at H
  refine ⟨H.1, fun ps hps k => ?_⟩
  have hK := H.2 ps hps
  unfold f3cI17LeafOk leafForms at hK
  simpa only [decide_eq_true_eq] using
    List.all_eq_true.mp hK _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- The checked sector decomposition. -/
def f3cI17Sector : LPSectorData 4 where
  G := f3cI17Poly
  D := f3cI17Degrees
  tree T := f3cI17Tree (flagIdx (flagsOf T))
  deg := by decide +kernel
  check T := (f3cI17BoxCheck T).1

theorem f3cI17Sector_bounds {T : Finset (Fin 4)} {ps : List (Fin 4 × Fin 4)}
    (hp : ps ∈ (f3cI17Sector.tree T).paths) (k : Fin 4) :
    f3cI17Bounds (d8UnitBase (N := 4) (d8UnitForm f3cI17Sector T ps k))
      (d8UnitForm f3cI17Sector T ps k).2.2 := by
  have H := (f3cI17BoxCheck T).2 ps (by simpa only [f3cI17Sector] using hp) k
  simpa only [d8UnitForm, LPSectorData.leafMin, f3cI17Sector] using H

end QED.ThreeLoopE
