/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.SectorBank
public import QED.FourLoop.GroupV.SetThree.Path.Common

/-!
# The connection between the landed and common factors
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.GroupV.Path.FastB

namespace SectorBank

open QED.FourLoop.GroupV.Path.FormC

/-- The global bank indices for the landed factor slots. -/
def landedChart (i : Nat) : Nat :=
  [0, 227, 226, 243, 74, 21, 76, 61, 43, 44, 62, 49, 50, 51, 36, 28, 37, 29, 30, 31, 20, 35, 27,
    34, 26, 25, 24, 48, 47, 60, 42, 41, 40, 72, 55, 80, 244, 5, 11, 15, 117, 4, 8, 10, 12, 13,
    14, 16, 18, 7, 2, 229, 109, 233, 231, 237, 114, 135, 105, 125, 136, 236, 110, 1] |>.getD i 225

/-- These two factor records give the same polynomial. -/
private theorem slot1 : (SectorBank.bank.f (landedChart 1)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 1).pol := by
  change
    (ShortPoly.c 24 0 0 (ShortPoly.c 17 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 17
      0 1 (ShortPoly.c 24 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot2 : (SectorBank.bank.f (landedChart 2)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 2).pol := by
  change
    (ShortPoly.c 9 0 0 (ShortPoly.c 5 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 5 0 1
      (ShortPoly.c 9 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot3 : (SectorBank.bank.f (landedChart 3)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 3).pol := by
  change
    (ShortPoly.c 40 0 0 (ShortPoly.c 31 0 1 (ShortPoly.c 6 0 2 ShortPoly.z))).pol -
      ShortPoly.z.pol = (ShortPoly.c 6 0 2 (ShortPoly.c 31 0 1 (ShortPoly.c 40 0 0
      ShortPoly.z))).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot4 : (SectorBank.bank.f (landedChart 4)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 4).pol := by
  change
    (ShortPoly.c 8 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 8 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot5 : (SectorBank.bank.f (landedChart 5)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 5).pol := by
  change
    (ShortPoly.c 5 0 0 (ShortPoly.c 1 2 0 ShortPoly.z)).pol - (ShortPoly.c 2 1 0 ShortPoly.z).pol
      = (ShortPoly.c 1 2 0 (ShortPoly.c 5 0 0 ShortPoly.z)).pol - (ShortPoly.c 2 1 0
      ShortPoly.z).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot6 : (SectorBank.bank.f (landedChart 6)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 6).pol := by
  change
    (ShortPoly.c 8 0 0 (ShortPoly.c 5 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 5 0 1
      (ShortPoly.c 8 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot7 : (SectorBank.bank.f (landedChart 7)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 7).pol := by
  change
    (ShortPoly.c 6 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 6 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot8 : (SectorBank.bank.f (landedChart 8)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 8).pol := by
  change
    (ShortPoly.c 3 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 3 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot9 : (SectorBank.bank.f (landedChart 9)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 9).pol := by
  change
    (ShortPoly.c 3 0 0 (ShortPoly.c 2 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 2 0 1
      (ShortPoly.c 3 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot10 : (SectorBank.bank.f (landedChart 10)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 10).pol := by
  change
    (ShortPoly.c 6 0 0 (ShortPoly.c 5 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 5 0 1
      (ShortPoly.c 6 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot11 : (SectorBank.bank.f (landedChart 11)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 11).pol := by
  change
    (ShortPoly.c 4 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 4 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot12 : (SectorBank.bank.f (landedChart 12)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 12).pol := by
  change
    (ShortPoly.c 4 0 0 (ShortPoly.c 3 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 3 0 1
      (ShortPoly.c 4 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot13 : (SectorBank.bank.f (landedChart 13)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 13).pol := by
  change
    (ShortPoly.c 4 0 0 (ShortPoly.c 5 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 5 0 1
      (ShortPoly.c 4 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot14 : (SectorBank.bank.f (landedChart 14)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 14).pol := by
  change
    (ShortPoly.c 2 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 2 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot15 : (SectorBank.bank.f (landedChart 15)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 15).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 0 1
      (ShortPoly.c 1 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot16 : (SectorBank.bank.f (landedChart 16)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 16).pol := by
  change
    (ShortPoly.c 2 0 0 (ShortPoly.c 3 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 3 0 1
      (ShortPoly.c 2 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot17 : (SectorBank.bank.f (landedChart 17)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 17).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 2 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 2 0 1
      (ShortPoly.c 1 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot18 : (SectorBank.bank.f (landedChart 18)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 18).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 3 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 3 0 1
      (ShortPoly.c 1 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot19 : (SectorBank.bank.f (landedChart 19)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 19).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 4 0 1 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 4 0 1
      (ShortPoly.c 1 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot36 : (SectorBank.bank.f (landedChart 36)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 36).pol := by
  change
    (ShortPoly.c 3 0 0 (ShortPoly.c 14 1 0 (ShortPoly.c 16 2 0 (ShortPoly.c 3 3 0
      ShortPoly.z)))).pol - ShortPoly.z.pol = (ShortPoly.c 3 3 0 (ShortPoly.c 16 2 0 (ShortPoly.c
      14 1 0 (ShortPoly.c 3 0 0 ShortPoly.z)))).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot37 : (SectorBank.bank.f (landedChart 37)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 37).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 1 1 0 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 1 0
      (ShortPoly.c 1 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot38 : (SectorBank.bank.f (landedChart 38)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 38).pol := by
  change
    (ShortPoly.c 3 0 0 (ShortPoly.c 1 1 0 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 1 0
      (ShortPoly.c 3 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot39 : (SectorBank.bank.f (landedChart 39)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 39).pol := by
  change
    (ShortPoly.c 7 0 0 (ShortPoly.c 1 1 0 ShortPoly.z)).pol - ShortPoly.z.pol = (ShortPoly.c 1 1 0
      (ShortPoly.c 7 0 0 ShortPoly.z)).pol - ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot40 : (SectorBank.bank.f (landedChart 40)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 40).pol := by
  change
    (ShortPoly.c 4 0 0 (ShortPoly.c 4 2 0 (ShortPoly.c 5 0 1 (ShortPoly.c 5 2 1
      ShortPoly.z)))).pol - (ShortPoly.c 16 1 0 (ShortPoly.c 14 1 1 ShortPoly.z)).pol =
      (ShortPoly.c 5 2 1 (ShortPoly.c 5 0 1 (ShortPoly.c 4 2 0 (ShortPoly.c 4 0 0
      ShortPoly.z)))).pol - (ShortPoly.c 14 1 1 (ShortPoly.c 16 1 0 ShortPoly.z)).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot51 : (SectorBank.bank.f (landedChart 51)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 51).pol := by
  change
    (ShortPoly.c 4 1 0 (ShortPoly.c 1 1 1 ShortPoly.z)).pol - (ShortPoly.c 36 0 0 (ShortPoly.c 33
      0 1 ShortPoly.z)).pol = (ShortPoly.c 1 1 1 (ShortPoly.c 4 1 0 ShortPoly.z)).pol -
      (ShortPoly.c 33 0 1 (ShortPoly.c 36 0 0 ShortPoly.z)).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot52 : (SectorBank.bank.f (landedChart 52)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 52).pol := by
  change
    (ShortPoly.c 1 0 1 (ShortPoly.c 1 2 1 ShortPoly.z)).pol - (ShortPoly.c 4 1 0 (ShortPoly.c 6 1
      1 ShortPoly.z)).pol = (ShortPoly.c 1 2 1 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - (ShortPoly.c
      6 1 1 (ShortPoly.c 4 1 0 ShortPoly.z)).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot53 : (SectorBank.bank.f (landedChart 53)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 53).pol := by
  change
    (ShortPoly.c 2 0 0 (ShortPoly.c 3 0 1 (ShortPoly.c 1 1 1 ShortPoly.z))).pol - ShortPoly.z.pol
      = (ShortPoly.c 1 1 1 (ShortPoly.c 3 0 1 (ShortPoly.c 2 0 0 ShortPoly.z))).pol -
      ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot54 : (SectorBank.bank.f (landedChart 54)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 54).pol := by
  change
    (ShortPoly.c 2 2 0 (ShortPoly.c 39 0 1 (ShortPoly.c 34 1 1 (ShortPoly.c 3 2 1 (ShortPoly.c 3 0
      2 (ShortPoly.c 3 2 3 ShortPoly.z)))))).pol - (ShortPoly.c 6 0 0 (ShortPoly.c 12 1 0
      (ShortPoly.c 3 1 2 (ShortPoly.c 8 2 2 (ShortPoly.c 3 1 3 ShortPoly.z))))).pol = (ShortPoly.c
      3 2 3 (ShortPoly.c 3 0 2 (ShortPoly.c 3 2 1 (ShortPoly.c 34 1 1 (ShortPoly.c 39 0 1
      (ShortPoly.c 2 2 0 ShortPoly.z)))))).pol - (ShortPoly.c 3 1 3 (ShortPoly.c 8 2 2
      (ShortPoly.c 3 1 2 (ShortPoly.c 12 1 0 (ShortPoly.c 6 0 0 ShortPoly.z))))).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot55 : (SectorBank.bank.f (landedChart 55)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 55).pol := by
  change
    (ShortPoly.c 1 1 1 ShortPoly.z).pol - (ShortPoly.c 1 0 0 (ShortPoly.c 1 1 0 (ShortPoly.c 2 0 1
      ShortPoly.z))).pol = (ShortPoly.c 1 1 1 ShortPoly.z).pol - (ShortPoly.c 2 0 1 (ShortPoly.c 1
      1 0 (ShortPoly.c 1 0 0 ShortPoly.z))).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot56 : (SectorBank.bank.f (landedChart 56)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 56).pol := by
  change
    (ShortPoly.c 6 0 0 (ShortPoly.c 2 1 0 (ShortPoly.c 3 0 1 (ShortPoly.c 3 2 1
      ShortPoly.z)))).pol - (ShortPoly.c 6 1 1 ShortPoly.z).pol = (ShortPoly.c 3 2 1 (ShortPoly.c
      3 0 1 (ShortPoly.c 2 1 0 (ShortPoly.c 6 0 0 ShortPoly.z)))).pol - (ShortPoly.c 6 1 1
      ShortPoly.z).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot57 : (SectorBank.bank.f (landedChart 57)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 57).pol := by
  change
    (ShortPoly.c 10 1 0 (ShortPoly.c 14 2 0 (ShortPoly.c 2 4 0 (ShortPoly.c 1 0 1 (ShortPoly.c 36
      1 1 (ShortPoly.c 38 2 1 (ShortPoly.c 4 3 1 (ShortPoly.c 1 4 1 (ShortPoly.c 24 1 2
      (ShortPoly.c 48 2 2 (ShortPoly.c 24 3 2 ShortPoly.z))))))))))).pol - (ShortPoly.c 10 3 0
      ShortPoly.z).pol = (ShortPoly.c 24 3 2 (ShortPoly.c 48 2 2 (ShortPoly.c 24 1 2 (ShortPoly.c
      1 4 1 (ShortPoly.c 4 3 1 (ShortPoly.c 38 2 1 (ShortPoly.c 36 1 1 (ShortPoly.c 1 0 1
      (ShortPoly.c 2 4 0 (ShortPoly.c 14 2 0 (ShortPoly.c 10 1 0 ShortPoly.z))))))))))).pol -
      (ShortPoly.c 10 3 0 ShortPoly.z).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot58 : (SectorBank.bank.f (landedChart 58)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 58).pol := by
  change
    (ShortPoly.c 8 1 0 (ShortPoly.c 3 0 1 (ShortPoly.c 9 1 1 ShortPoly.z))).pol - ShortPoly.z.pol
      = (ShortPoly.c 9 1 1 (ShortPoly.c 3 0 1 (ShortPoly.c 8 1 0 ShortPoly.z))).pol -
      ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot59 : (SectorBank.bank.f (landedChart 59)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 59).pol := by
  change
    (ShortPoly.c 7 1 0 (ShortPoly.c 24 1 1 (ShortPoly.c 21 1 2 ShortPoly.z))).pol - (ShortPoly.c 5
      0 0 (ShortPoly.c 16 0 1 (ShortPoly.c 15 0 2 ShortPoly.z))).pol = (ShortPoly.c 21 1 2
      (ShortPoly.c 24 1 1 (ShortPoly.c 7 1 0 ShortPoly.z))).pol - (ShortPoly.c 15 0 2 (ShortPoly.c
      16 0 1 (ShortPoly.c 5 0 0 ShortPoly.z))).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot60 : (SectorBank.bank.f (landedChart 60)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 60).pol := by
  change
    (ShortPoly.c 6 0 0 (ShortPoly.c 6 4 0 (ShortPoly.c 21 0 1 (ShortPoly.c 16 1 1 (ShortPoly.c 16
      3 1 (ShortPoly.c 21 4 1 (ShortPoly.c 15 0 2 (ShortPoly.c 28 1 2 (ShortPoly.c 28 3 2
      (ShortPoly.c 15 4 2 ShortPoly.z)))))))))).pol - (ShortPoly.c 12 2 0 (ShortPoly.c 10 2 1
      (ShortPoly.c 22 2 2 ShortPoly.z))).pol = (ShortPoly.c 15 4 2 (ShortPoly.c 28 3 2
      (ShortPoly.c 28 1 2 (ShortPoly.c 15 0 2 (ShortPoly.c 21 4 1 (ShortPoly.c 16 3 1 (ShortPoly.c
      16 1 1 (ShortPoly.c 21 0 1 (ShortPoly.c 6 4 0 (ShortPoly.c 6 0 0 ShortPoly.z)))))))))).pol -
      (ShortPoly.c 22 2 2 (ShortPoly.c 10 2 1 (ShortPoly.c 12 2 0 ShortPoly.z))).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot61 : (SectorBank.bank.f (landedChart 61)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 61).pol := by
  change
    (ShortPoly.c 4 0 0 (ShortPoly.c 2 1 2 ShortPoly.z)).pol - (ShortPoly.c 4 1 0 (ShortPoly.c 1 1
      1 (ShortPoly.c 1 2 1 (ShortPoly.c 2 0 2 ShortPoly.z)))).pol = (ShortPoly.c 2 1 2
      (ShortPoly.c 4 0 0 ShortPoly.z)).pol - (ShortPoly.c 2 0 2 (ShortPoly.c 1 2 1 (ShortPoly.c 1
      1 1 (ShortPoly.c 4 1 0 ShortPoly.z)))).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot62 : (SectorBank.bank.f (landedChart 62)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 62).pol := by
  change
    (ShortPoly.c 1 0 1 (ShortPoly.c 1 2 1 ShortPoly.z)).pol - (ShortPoly.c 8 1 0 (ShortPoly.c 10 1
      1 ShortPoly.z)).pol = (ShortPoly.c 1 2 1 (ShortPoly.c 1 0 1 ShortPoly.z)).pol - (ShortPoly.c
      10 1 1 (ShortPoly.c 8 1 0 ShortPoly.z)).pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- These two factor records give the same polynomial. -/
private theorem slot63 : (SectorBank.bank.f (landedChart 63)).pol =
    (QED.FourLoop.GroupV.SetThree.Path.Common.factors 63).pol := by
  change
    (ShortPoly.c 1 0 0 (ShortPoly.c 6 1 0 (ShortPoly.c 1 2 0 ShortPoly.z))).pol - ShortPoly.z.pol
      = (ShortPoly.c 1 2 0 (ShortPoly.c 6 1 0 (ShortPoly.c 1 0 0 ShortPoly.z))).pol -
      ShortPoly.z.pol
  simp only [ShortPoly.pol]
  ac_rfl

/-- Reading a landed factor through the chart gives its polynomial. -/
theorem landedChart_ok :
    Chart SectorBank.bank QED.FourLoop.GroupV.SetThree.Path.Common.factors landedChart := by
  unfold Chart
  refine chartStep (p := fun i => _) ?_ slot63
  refine chartStep (p := fun i => _) ?_ slot62
  refine chartStep (p := fun i => _) ?_ slot61
  refine chartStep (p := fun i => _) ?_ slot60
  refine chartStep (p := fun i => _) ?_ slot59
  refine chartStep (p := fun i => _) ?_ slot58
  refine chartStep (p := fun i => _) ?_ slot57
  refine chartStep (p := fun i => _) ?_ slot56
  refine chartStep (p := fun i => _) ?_ slot55
  refine chartStep (p := fun i => _) ?_ slot54
  refine chartStep (p := fun i => _) ?_ slot53
  refine chartStep (p := fun i => _) ?_ slot52
  refine chartStep (p := fun i => _) ?_ slot51
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ slot40
  refine chartStep (p := fun i => _) ?_ slot39
  refine chartStep (p := fun i => _) ?_ slot38
  refine chartStep (p := fun i => _) ?_ slot37
  refine chartStep (p := fun i => _) ?_ slot36
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ (by rfl)
  refine chartStep (p := fun i => _) ?_ slot19
  refine chartStep (p := fun i => _) ?_ slot18
  refine chartStep (p := fun i => _) ?_ slot17
  refine chartStep (p := fun i => _) ?_ slot16
  refine chartStep (p := fun i => _) ?_ slot15
  refine chartStep (p := fun i => _) ?_ slot14
  refine chartStep (p := fun i => _) ?_ slot13
  refine chartStep (p := fun i => _) ?_ slot12
  refine chartStep (p := fun i => _) ?_ slot11
  refine chartStep (p := fun i => _) ?_ slot10
  refine chartStep (p := fun i => _) ?_ slot9
  refine chartStep (p := fun i => _) ?_ slot8
  refine chartStep (p := fun i => _) ?_ slot7
  refine chartStep (p := fun i => _) ?_ slot6
  refine chartStep (p := fun i => _) ?_ slot5
  refine chartStep (p := fun i => _) ?_ slot4
  refine chartStep (p := fun i => _) ?_ slot3
  refine chartStep (p := fun i => _) ?_ slot2
  refine chartStep (p := fun i => _) ?_ slot1
  refine chartStep (p := fun i => _) ?_ (by rfl)
  exact chartZero _

end SectorBank

end
