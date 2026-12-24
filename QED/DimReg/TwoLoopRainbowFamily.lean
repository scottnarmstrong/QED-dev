/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineRel
public import QED.DimReg.ThreeLoopFace8MellinLine
import QED.DimReg.ThreeLoopSector7
import Mathlib.Tactic.Linarith

/-!
# The four-line two-loop rainbow family

The weights are ordered as in `QED/TwoLoop/UnitLGraphReduceChengWu.lean`:
outer electron, inner electron, outer photon, inner photon. The quadratic
and cubic parts of the Lee–Pomeransky polynomial are
`U = (Y+B)(A+a)+YB` and
`F = (A+a)Y² + (Y+B)A² + 2AYB + Y²B`.
The direction uses the sum of the exponent vectors of `U+F` and their count.
-/

public section

namespace QED.DimReg.TwoLoopRainbow

open QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.ThreeLoop (bitsOf flagIdx bitsOf_flagIdx flagIdx_lt nzTerms)
open Complex

@[expose] def rainbowPoly : NPoly :=
  [([1, 1, 0, 0], 1), ([1, 0, 0, 1], 1), ([0, 1, 1, 0], 1),
   ([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([1, 2, 0, 0], 1),
   ([0, 2, 1, 0], 1), ([2, 1, 0, 0], 1), ([2, 0, 0, 1], 1),
   ([1, 1, 0, 1], 2), ([0, 2, 0, 1], 1)]

private def rainbowDegrees : List ℕ := [2, 2, 1, 1]

private def rainbowWeight : Fin 4 → ℕ := ![8, 11, 3, 6]

private def rainbowSmallTree : SplitTree 4 :=
  .node 0 2 (.node 1 2 .leaf (.node 2 3 .leaf .leaf))
    (.node 0 1 (.node 0 3 .leaf .leaf) .leaf)

private def rainbowTree : ℕ → SplitTree 4
  | 0 => .node 1 3 rainbowSmallTree rainbowSmallTree
  | 1 => .node 1 3 .leaf .leaf
  | 2 => .node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)
  | 3 => .node 0 1 .leaf .leaf
  | 4 => .node 1 3 .leaf .leaf
  | 5 => .node 1 3 (.node 0 2 .leaf (.node 0 2 .leaf .leaf))
      (.node 0 2 .leaf (.node 0 2 .leaf .leaf))
  | 7 => .node 0 1 (.node 0 2 .leaf (.node 0 2 .leaf (.node 1 2 .leaf .leaf)))
      (.node 0 2 .leaf .leaf)
  | 8 => .node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)
  | 11 => .node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)
  | 13 => .node 0 2 .leaf (.node 0 2 .leaf .leaf)
  | 14 => .node 2 3 (.node 1 3 .leaf (.node 1 3 .leaf .leaf))
      (.node 1 2 .leaf (.node 1 2 .leaf .leaf))
  | 15 => .node 0 1
      (.node 1 3
        (.node 0 2 .leaf (.node 0 2 .leaf (.node 1 2 .leaf (.node 2 3 .leaf .leaf))))
        (.node 1 3
          (.node 0 2 .leaf
            (.node 0 2 .leaf (.node 1 2 .leaf (.node 2 3 (.node 2 3 .leaf .leaf) .leaf))))
          (.node 0 2 .leaf (.node 0 2 .leaf (.node 1 2 .leaf (.node 1 2 .leaf .leaf))))))
      (.node 0 2
        (.node 0 3 .leaf (.node 2 3 .leaf .leaf))
        (.node 0 3 .leaf
          (.node 2 3
            (.node 0 3 .leaf (.node 1 3 .leaf (.node 1 3 .leaf .leaf)))
            (.node 0 2 .leaf (.node 1 2 .leaf (.node 1 2 .leaf .leaf))))))
  | _ => .leaf

private def rainbowBoxPoly (T : Finset (Fin 4)) : NPoly :=
  boxPolyF T rainbowDegrees rainbowPoly

private def rainbowCert (j : ℕ) : SDCert 4 :=
  ⟨rainbowTree j, [rainbowBoxPoly (flagSet (bitsOf 4 j))]⟩

private def rainbowCheck (j : ℕ) : Bool :=
  let boxes := bitsOf 4 j
  let T := flagSet boxes
  (rainbowCert j).check &&
    (rainbowTree j).paths.all fun ps =>
      (List.finRange 4).all fun k => formOk rainbowWeight 11
        (leafForm rainbowDegrees boxes ps ((rainbowBoxPoly T).pull ps).minE k)

private theorem rainbowCheck_all : (List.range 16).all rainbowCheck = true := by
  decide +kernel

private theorem rainbowCheck_box (T : Finset (Fin 4)) :
    (⟨rainbowTree (flagIdx (flagsOf T)), [rainbowBoxPoly T]⟩ : SDCert 4).check = true ∧
      ∀ ps ∈ (rainbowTree (flagIdx (flagsOf T))).paths, ∀ k, formOk rainbowWeight 11
        (leafForm rainbowDegrees (flagsOf T) ps ((rainbowBoxPoly T).pull ps).minE k) = true := by
  let j := flagIdx (flagsOf T)
  have hl : (flagsOf T).length = 4 := by simp [flagsOf]
  have hj : j < 16 := by
    have hh := flagIdx_lt (flagsOf T)
    rwa [hl] at hh
  have hb : bitsOf 4 j = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp rainbowCheck_all j (List.mem_range.mpr hj)
  simpa only [rainbowCheck, rainbowCert, hb, flagSet_flagsOf, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies] using h

private theorem rainbowPoly_deg :
    ∀ t ∈ rainbowPoly, ∀ i : Fin 4, t.1.getD i 0 ≤ rainbowDegrees.getD i 0 := by
  decide +kernel

private def rainbowSector : LPSectorData 4 where
  G := rainbowPoly
  D := rainbowDegrees
  tree T := rainbowTree (flagIdx (flagsOf T))
  deg := rainbowPoly_deg
  check T := (rainbowCheck_box T).1

private def rainbowRaise (i : Fin 4) : ZPoly :=
  nzTerms (ZPoly.mul [(unitExp i, 1)] (ZPoly.diff i (ZPoly.ofN rainbowPoly)))

private theorem rainbowEval_nzTerms (p : ZPoly) (x : Fin 4 → ℝ) :
    (nzTerms p).eval x = p.eval x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases ht : t.2 = 0
    · simp [nzTerms, ht] at ih ⊢
      exact ih
    · simp [nzTerms, ht] at ih ⊢
      exact ih

private theorem rainbowRaise_checked :
    ((List.finRange 4).all fun i => (rainbowRaise i).all fun t =>
      Nat.ble 1 (t.1.getD i 0) && Nat.ble ((List.finRange 4).map fun j => t.1.getD j 0).sum 3) =
        true := by
  decide +kernel

private theorem rainbowRaise_spec (i : Fin 4) : ∀ t ∈ ZPoly.toML (N := 4) (rainbowRaise i),
    1 ≤ t.2 i ∧ ∑ j, t.2 j ≤ 3 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  have h := rainbowRaise_checked
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h i s hs
  exact ⟨h1, by rw [← sum_map_finRange]; exact h2⟩

/-- The certified sector trees of `rainbowFamily`. -/
noncomputable def rainbowTreeFamily : TreeFamily 4 where
  S := rainbowSector
  w := rainbowWeight
  one_le_w := by decide
  h := 11
  one_le_h := by decide
  Lp := 3
  G' b x := ZPoly.eval (ZPoly.diff b (ZPoly.ofN rainbowPoly)) x
  pos _ hx := NPoly.eval_pos_of_mem (by decide : ([1, 1, 0, 0], 1) ∈ rainbowPoly) (by decide) hx
  deriv b x _ := by
    simpa only [rainbowSector, ZPoly.eval_ofN]
      using ZPoly.hasDerivAt_eval_update (ZPoly.ofN rainbowPoly) x b
  R i := ZPoly.toML (rainbowRaise i)
  raise i x := by
    rw [ZPoly.polyEval_toML, rainbowRaise, rainbowEval_nzTerms, ZPoly.eval_mul]
    simp [mono_unitExp]
  raise_spec := rainbowRaise_spec
  line T := (rainbowCheck_box T).2

/-- The continued rainbow family along the direction `((8, 11, 3, 6), 11)`. -/
noncomputable def rainbowFamily : LineFamily 4 := rainbowTreeFamily.toLineFamily

@[no_expose] noncomputable instance : rainbowFamily.Tree := ⟨rainbowTreeFamily, rfl⟩

/-- Positivity of the rainbow Lee–Pomeransky polynomial on the open orthant. -/
theorem rainbowFamily_pos (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) :
    0 < rainbowFamily.S.G.eval x :=
  rainbowFamily.pos x hx

theorem rainbowFamily_poly : rainbowFamily.S.G = rainbowPoly := by
  simp only [rainbowFamily, TreeFamily.toLineFamily, rainbowTreeFamily, rainbowSector]

theorem rainbowFamily_direction :
    rainbowFamily.w = ![8, 11, 3, 6] ∧ rainbowFamily.h = 11 ∧ rainbowFamily.Lp = 3 := by
  simp only [rainbowFamily, TreeFamily.toLineFamily, rainbowTreeFamily, rainbowWeight, and_self]

/-- The distinct affine exponent forms of the rainbow sectors. -/
@[expose] def rainbowLeafForms : List AffForm :=
  [(0, [-1, -1, -2, -2], 4), (0, [-1, -1, -1, -2], 4), (0, [-1, -1, -1, -1], 3),
   (0, [-1, -1, -1, 0], 3), (0, [-1, -1, 0, -2], 4), (0, [-1, -1, 0, -1], 3),
   (0, [-1, -1, 0, 0], 3), (0, [-1, 0, -2, 0], 2), (0, [-1, 0, -1, 0], 2),
   (0, [-1, 0, 0, 0], 2), (0, [0, -1, -2, -2], 4), (0, [0, -1, -1, -1], 3),
   (0, [0, -1, 0, 0], 2), (0, [0, 0, -1, -1], 2), (0, [0, 0, -1, 0], 1),
   (0, [0, 0, 0, -1], 1), (0, [0, 0, 0, 1], 0), (0, [0, 0, 1, 0], 0),
   (0, [0, 1, 0, 0], 0), (0, [0, 1, 0, 1], -1), (0, [1, 0, 0, 0], 0),
   (0, [1, 0, 1, 0], 0), (0, [1, 0, 1, 1], -1), (0, [1, 1, 0, 0], 0),
   (0, [1, 1, 1, 0], -1), (0, [1, 1, 1, 1], -2)]

private def rainbowLeafCheck (j : ℕ) : Bool :=
  let boxes := bitsOf 4 j
  let T := flagSet boxes
  (rainbowTree j).paths.all fun ps =>
    (List.finRange 4).all fun k =>
      rainbowLeafForms.contains
        (leafForm rainbowDegrees boxes ps ((rainbowBoxPoly T).pull ps).minE k)

private theorem rainbowLeafCheck_all : (List.range 16).all rainbowLeafCheck = true := by
  decide +kernel

private theorem rainbowFamily_leaf_mem {T : Finset (Fin 4)} {ps : List (Fin 4 × Fin 4)}
    (hps : ps ∈ (rainbowFamily.S.tree T).paths) (k : Fin 4) :
    leafForm rainbowFamily.S.D (flagsOf T) ps (rainbowFamily.S.leafMin T ps) k ∈
      rainbowLeafForms := by
  let j := flagIdx (flagsOf T)
  have hl : (flagsOf T).length = 4 := by simp [flagsOf]
  have hj : j < 16 := by
    have hh := flagIdx_lt (flagsOf T)
    rwa [hl] at hh
  have hb : bitsOf 4 j = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := List.all_eq_true.mp rainbowLeafCheck_all j (List.mem_range.mpr hj)
  simp only [rainbowLeafCheck, hb, flagSet_flagsOf, List.all_eq_true, List.mem_finRange,
    true_implies, List.contains_iff_mem] at h
  exact h ps hps k

/-- A scalar label has nonnegative base leaf exponents at shifted dimension ten. -/
@[expose] def rainbowLabelOK (n : Fin 4 → ℤ) : Bool :=
  rainbowLeafForms.all fun f =>
    decide (0 ≤ f.1 + ((List.finRange 4).map fun i : Fin 4 => f.2.1.getD i 0 * n i).sum +
      5 * f.2.2)

/-- A label accepted at ten converges on the common line to the right of
`2 |d.re - 4|`, with the base dimension shifted by six. -/
theorem rainbowFamily_shifted_leaf_pos {n : Fin 4 → ℤ} (hn : rainbowLabelOK n = true)
    {d l : ℂ} (hl : 2 * |d.re - 4| < l.re) {T : Finset (Fin 4)}
    {ps : List (Fin 4 × Fin 4)} (hp : ps ∈ (rainbowFamily.S.tree T).paths) (k : Fin 4) :
    0 < (rainbowFamily.S.leafS T ps (lineNu rainbowFamily.w n)
      (lineD rainbowFamily.h (d + 6)) l k).re := by
  let f := leafForm rainbowFamily.S.D (flagsOf T) ps (rainbowFamily.S.leafMin T ps) k
  have hf : f ∈ rainbowLeafForms := rainbowFamily_leaf_mem hp k
  have hb := List.all_eq_true.mp hn f hf
  simp only [decide_eq_true_eq, sum_map_finRange] at hb
  have hb' : (0 : ℝ) ≤ (f.1 : ℝ) + ∑ i : Fin 4, (f.2.1.getD i 0 : ℝ) * n i +
      5 * (f.2.2 : ℝ) := by exact_mod_cast hb
  have hc : ∀ g ∈ rainbowLeafForms, -4 ≤ g.2.2 ∧ g.2.2 ≤ 4 := by decide +kernel
  have hc' : |(f.2.2 : ℝ)| ≤ 4 := abs_le.mpr
    ⟨by exact_mod_cast (hc f hf).1, by exact_mod_cast (hc f hf).2⟩
  have hs : (1 : ℝ) ≤ slopeZ rainbowFamily.w rainbowFamily.h f := by
    exact_mod_cast rainbowFamily.slope_ge hp k
  have hl0 : 0 ≤ l.re := le_of_lt (lt_of_le_of_lt (by positivity) hl)
  have hsl := mul_le_mul_of_nonneg_right hs hl0
  have hadd := mul_le_mul_of_nonneg_right hc' (abs_nonneg (d.re - 4))
  have herror := neg_abs_le ((f.2.2 : ℝ) * (d.re - 4))
  rw [abs_mul] at herror
  rw [rainbowFamily.leafS_eq, re_eval_line]
  change 0 < baseRe f n (d + 6) + (slopeZ rainbowFamily.w rainbowFamily.h f : ℝ) * l.re
  unfold baseRe
  simp only [add_re, re_ofNat]
  linarith only [hb', hsl, hadd, herror, hl]

end QED.DimReg.TwoLoopRainbow
