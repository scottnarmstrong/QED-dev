/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8UnitPowers
public import QED.DimReg.ThreeLoopVal8D8SectorDecode

/-!
# Sector decomposition for I₁₀

The parameters are ordered as `D₆, D₂, D₈, D₄, D₇`. The trees come from an untrusted
search and are checked by the kernel, as are the bounds on the exponents `A - B ε` of the leaves
in dimension `4 - 2ε` at unit powers.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of I₁₀. -/
def f3cI10Poly : NPoly :=
  [([0, 1, 0, 1, 1], 1), ([0, 1, 0, 2, 1], 1), ([0, 1, 1, 0, 1], 1), ([0, 1, 1, 1, 0], 1),
    ([0, 1, 1, 2, 0], 1), ([0, 2, 0, 1, 1], 1), ([0, 2, 1, 0, 1], 1), ([0, 2, 1, 1, 0], 1),
    ([1, 0, 0, 1, 1], 1), ([1, 0, 0, 2, 1], 1), ([1, 0, 1, 0, 1], 1), ([1, 0, 1, 1, 0], 1),
    ([1, 0, 1, 2, 0], 1), ([1, 1, 0, 1, 0], 1), ([1, 1, 0, 2, 0], 1), ([1, 1, 1, 0, 0], 1),
    ([1, 1, 1, 1, 0], 2), ([1, 2, 0, 1, 0], 1), ([1, 2, 1, 0, 0], 1)]

/-- The partial degrees of the polynomial. -/
def f3cI10Degrees : List ℕ := [1, 2, 1, 2, 1]

/-- The splitting trees in preorder, ordered by the box flag index. -/
def f3cI10Trees : List (List ℕ) := [
  [15, 1, 4, 16, 36, 22, 36, 36, 3, 2, 36, 16, 10, 36, 36, 8, 36, 36, 10, 22, 36, 16, 36, 36, 9,
    8, 36, 36, 36, 10, 22, 36, 16, 36, 36, 9, 8, 36, 16, 4, 36, 36, 2, 36, 36, 4, 16, 36, 22, 36,
    36, 2, 3, 36, 36, 36, 1, 16, 4, 36, 10, 36, 36, 2, 22, 10, 36, 4, 36, 36, 9, 36, 3, 36, 36, 8,
    9, 22, 36, 36, 10, 36, 36, 36, 10, 22, 36, 16, 36, 36, 8, 9, 36, 3, 22, 36, 36, 4, 36, 36, 4,
    22, 36, 16, 36, 36, 2, 3, 36, 36, 36],
  [15, 10, 22, 36, 16, 36, 36, 9, 8, 36, 36, 36, 10, 22, 36, 16, 36, 36, 8, 9, 36, 36, 36],
  [15, 4, 22, 36, 16, 36, 36, 3, 2, 36, 36, 36, 4, 22, 36, 16, 36, 36, 2, 3, 36, 36, 36],
  [15, 36, 36],
  [22, 4, 10, 1, 36, 36, 36, 1, 36, 10, 36, 36, 3, 9, 1, 36, 36, 36, 1, 36, 9, 36, 36],
  [22, 10, 36, 36, 9, 36, 36],
  [22, 4, 36, 36, 3, 36, 36],
  [36],
  [16, 4, 10, 1, 36, 36, 36, 1, 36, 10, 36, 36, 2, 8, 1, 36, 36, 36, 1, 36, 8, 36, 36],
  [16, 10, 36, 36, 8, 36, 36],
  [9, 4, 16, 36, 36, 2, 36, 36, 4, 16, 36, 36, 2, 36, 36],
  [9, 36, 36],
  [1, 36, 36],
  [36],
  [9, 36, 36],
  [9, 3, 15, 36, 36, 2, 36, 36, 2, 8, 36, 36, 1, 36, 36],
  [15, 1, 36, 36, 1, 36, 36],
  [15, 36, 36],
  [15, 36, 36],
  [15, 4, 10, 36, 10, 36, 36, 1, 1, 36, 36, 36, 4, 10, 36, 10, 36, 36, 1, 1, 36, 36, 36],
  [1, 36, 36],
  [36],
  [36],
  [4, 10, 36, 10, 36, 36, 1, 1, 36, 36, 36],
  [1, 36, 36],
  [36],
  [9, 36, 36],
  [9, 4, 22, 36, 10, 36, 10, 36, 36, 1, 1, 3, 36, 36, 36, 36, 10, 4, 36, 36, 1, 36, 36],
  [1, 16, 22, 36, 22, 36, 36, 15, 15, 36, 36, 36, 16, 22, 36, 22, 36, 36, 15, 15, 36, 36, 36],
  [16, 22, 36, 22, 36, 36, 15, 15, 36, 36, 36],
  [16, 22, 9, 10, 36, 36, 36, 22, 9, 36, 36, 36, 15, 9, 36, 15, 36, 36, 9, 8, 36, 36, 36],
  [9, 4, 22, 16, 2, 15, 36, 36, 3, 36, 36, 36, 10, 15, 36, 36, 15, 15, 10, 36, 22, 36, 36, 10,
    36, 16, 36, 36, 10, 36, 36, 15, 3, 1, 15, 3, 1, 36, 36, 36, 1, 2, 36, 36, 36, 36, 22, 36, 36,
    2, 1, 3, 1, 36, 36, 36, 36, 16, 36, 36, 16, 10, 4, 2, 8, 36, 36, 1, 36, 36, 36, 22, 1, 36, 36,
    1, 1, 22, 36, 10, 36, 36, 4, 36, 22, 36, 36, 22, 36, 36, 8, 2, 10, 4, 36, 36, 1, 36, 36, 36,
    15, 1, 1, 8, 36, 15, 36, 36, 2, 36, 15, 36, 36, 15, 36, 36, 1, 36, 36]]

/-- The splitting tree of a box. -/
def f3cI10Tree (b : ℕ) : SplitTree 5 := d8DecodeTree 5 (f3cI10Trees.getD b [])

private def f3cI10BoxPoly (fl : List Bool) : NPoly :=
  f3cI10Poly.map fun t =>
    ((List.finRange 5).map fun i =>
      if fl.getD i.val false then f3cI10Degrees.getD i.val 0 - t.1.getD i.val 0
      else t.1.getD i.val 0, t.2)

private theorem f3cI10BoxPoly_eq (fl : List Bool) :
    f3cI10BoxPoly fl = boxPolyF (flagSet (N := 5) fl) f3cI10Degrees f3cI10Poly := by
  simp only [f3cI10BoxPoly, boxPolyF, boxExpF, mem_flagSet]

/-- The bounds on a leaf exponent `A - B ε`. -/
def f3cI10Bounds (A B : ℤ) : Prop :=
  -1 ≤ A ∧ |B| ≤ 6 ∧ (B = 0 → 1 ≤ A) ∧
    0 < 25 * A - 9 * B ∧ 0 < 25 * A - 11 * B

instance (A B : ℤ) : Decidable (f3cI10Bounds A B) := by
  unfold f3cI10Bounds
  infer_instance

private def f3cI10LeafOk (fl : List Bool) (ps : List (Fin 5 × Fin 5)) (m : List ℕ) : Bool :=
  (leafForms f3cI10Degrees fl ps m).all fun f => decide (f3cI10Bounds (d8UnitBase (N := 5) f) f.2.2)

private def f3cI10Check (b : ℕ) : Bool :=
  let fl := bitsOf 5 b
  d8CheckLeaves (f3cI10LeafOk fl) (f3cI10Tree b) (prune ((f3cI10BoxPoly fl).map Prod.fst))

private theorem f3cI10Checks : (List.range 32).all f3cI10Check = true := by
  decide +kernel

theorem f3cI10BoxCheck (T : Finset (Fin 5)) :
    (⟨f3cI10Tree (flagIdx (flagsOf T)), [boxPolyF T f3cI10Degrees f3cI10Poly]⟩ :
      SDCert 5).check = true ∧
    ∀ ps ∈ (f3cI10Tree (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm f3cI10Degrees (flagsOf T) ps
        (NPoly.minE ((boxPolyF T f3cI10Degrees f3cI10Poly).pull ps)) k
      f3cI10Bounds (d8UnitBase (N := 5) f) f.2.2 := by
  have hl : (flagsOf T).length = 5 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 32 := by simpa [hl] using flagIdx_lt (flagsOf T)
  have hfl : bitsOf 5 (flagIdx (flagsOf T)) = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp f3cI10Checks _ (List.mem_range.mpr hb)
  unfold f3cI10Check at h
  rw [hfl] at h
  have hpos : ∀ t ∈ f3cI10Poly, t.2 ≠ 0 := by decide +kernel
  have hp : ∀ t ∈ f3cI10BoxPoly (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hpos u hu
  have hc : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) →
      f3cI10LeafOk (flagsOf T) ps u = f3cI10LeafOk (flagsOf T) ps v := by
    intro ps u v he
    unfold f3cI10LeafOk leafForms
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [leafForm, he]
  have H := d8_sector_of_checkLeaves hc hp h
  rw [f3cI10BoxPoly_eq, flagSet_flagsOf] at H
  refine ⟨H.1, fun ps hps k => ?_⟩
  have hK := H.2 ps hps
  unfold f3cI10LeafOk leafForms at hK
  simpa only [decide_eq_true_eq] using
    List.all_eq_true.mp hK _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- The checked sector decomposition. -/
def f3cI10Sector : LPSectorData 5 where
  G := f3cI10Poly
  D := f3cI10Degrees
  tree T := f3cI10Tree (flagIdx (flagsOf T))
  deg := by decide +kernel
  check T := (f3cI10BoxCheck T).1

theorem f3cI10Sector_bounds {T : Finset (Fin 5)} {ps : List (Fin 5 × Fin 5)}
    (hp : ps ∈ (f3cI10Sector.tree T).paths) (k : Fin 5) :
    f3cI10Bounds (d8UnitBase (N := 5) (d8UnitForm f3cI10Sector T ps k))
      (d8UnitForm f3cI10Sector T ps k).2.2 := by
  have H := (f3cI10BoxCheck T).2 ps (by simpa only [f3cI10Sector] using hp) k
  simpa only [d8UnitForm, LPSectorData.leafMin, f3cI10Sector] using H

end QED.ThreeLoopE
