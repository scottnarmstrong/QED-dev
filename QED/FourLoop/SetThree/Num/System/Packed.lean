/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.SystemRows
public import QED.FourLoop.SetThree.Num.System.Data

/-!
# The closed system of group III: the packed matrices

The numerators of the matrices `C`, `D` and `B` as packed numbers, for the check `systemN`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The packed numerators of `C`. -/
def cNat : List (List ℕ) :=
  [cNat0, cNat1, cNat2, cNat3, cNat4, cNat5, cNat6, cNat7, cNat8, cNat9, cNat10, cNat11, cNat12,
  cNat13, cNat14, cNat15, cNat16, cNat17, cNat18, cNat19, cNat20, cNat21, cNat22, cNat23, cNat24,
  cNat25, cNat26, cNat27, cNat28, cNat29, cNat30, cNat31, cNat32, cNat33, cNat34, cNat35, cNat36,
  cNat37, cNat38, cNat39, cNat40, cNat41, cNat42, cNat43, cNat44, cNat45, cNat46, cNat47, cNat48,
  cNat49]

/-- The packed matrix `D`. -/
def dNat : List (List PEnt) :=
  [dNat0, dNat1, dNat2, dNat3, dNat4, dNat5, dNat6, dNat7, dNat8, dNat9, dNat10, dNat11, dNat12,
  dNat13, dNat14, dNat15, dNat16, dNat17, dNat18, dNat19, dNat20, dNat21, dNat22, dNat23, dNat24,
  dNat25, dNat26, dNat27, dNat28, dNat29, dNat30, dNat31, dNat32, dNat33, dNat34, dNat35, dNat36,
  dNat37, dNat38, dNat39, dNat40, dNat41, dNat42, dNat43, dNat44, dNat45, dNat46, dNat47, dNat48,
  dNat49, dNat50, dNat51, dNat52, dNat53, dNat54, dNat55, dNat56, dNat57, dNat58, dNat59, dNat60,
  dNat61, dNat62, dNat63, dNat64, dNat65, dNat66, dNat67, dNat68, dNat69, dNat70, dNat71, dNat72,
  dNat73, dNat74, dNat75, dNat76, dNat77, dNat78, dNat79, dNat80, dNat81, dNat82, dNat83, dNat84,
  dNat85, dNat86, dNat87, dNat88, dNat89, dNat90]

/-- The packed numerators of `B`. -/
def bNat : List (List ℕ) :=
  [bNat0, bNat1, bNat2, bNat3, bNat4, bNat5, bNat6, bNat7, bNat8, bNat9, bNat10, bNat11, bNat12,
  bNat13, bNat14, bNat15, bNat16, bNat17, bNat18, bNat19, bNat20, bNat21, bNat22, bNat23, bNat24,
  bNat25, bNat26, bNat27, bNat28, bNat29, bNat30, bNat31, bNat32, bNat33, bNat34, bNat35, bNat36,
  bNat37, bNat38, bNat39, bNat40, bNat41, bNat42, bNat43, bNat44, bNat45, bNat46, bNat47, bNat48,
  bNat49]

theorem u_eq : data.toSys.U = cNat.map (List.map polyOfNat) := rfl

theorem dm_eq : data.toSys.dm = dNat.map (List.map PEnt.ent) := rfl

theorem bm_eq : data.toSys.bm = bNat.map (List.map polyOfNat) := rfl

theorem orders_le : ∀ i ∈ data.orders 2, i ≤ 3 := by decide +kernel

end QED.FourLoop.SetThree.Num.System

end
