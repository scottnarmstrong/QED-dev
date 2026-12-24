/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
public import QED.ThreeLoopE.SetECertF3b
public import QED.ThreeLoopE.SetEF3bJet9

/-!
# The value function of `f3b` and its reduction

`f3bVal` is the value of the integrals of `f3b` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3bSplit9.jet` in the Minkowski sign.

* `f3bVal_eq_zero`: the scaleless sectors of `f3b`, at every label.
* `f3bVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3b` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3b`.** -/
@[expose] noncomputable def f3bVal : (Fin f3b.nProp → ℤ) → ℂ → ℂ := f3bSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3b.nLoop, ∀ j < f3b.nMom,
    jetIbpRow f3b 4 (f3bU9 ++ f3bΦ9) i j = true := fun i hi j hj =>
  match i, j, hi, hj with
  | 0, 0, _, _ => ibp00
  | 0, 1, _, _ => ibp01
  | 0, 2, _, _ => ibp02
  | 0, 3, _, _ => ibp03
  | 1, 0, _, _ => ibp10
  | 1, 1, _, _ => ibp11
  | 1, 2, _, _ => ibp12
  | 1, 3, _, _ => ibp13
  | 2, 0, _, _ => ibp20
  | 2, 1, _, _ => ibp21
  | 2, 2, _, _ => ibp22
  | 2, 3, _, _ => ibp23
  | _ + 3, _, h, _ => absurd h (by change ¬ _ < 3; omega)
  | _, _ + 4, _, h => absurd h (by change ¬ _ < 4; omega)

private theorem zero_ok : jetZeroOk f3b 4 f3bSplit9.jet.g f3bFacetG = true := by
  change jetZeroOk f3b 4 f3bSplit9.g f3bFacetG = true
  decide +kernel

private theorem off0 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB0 = true := by
  decide +kernel

private theorem off1 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB1 = true := by
  decide +kernel

private theorem off2 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB2 = true := by
  decide +kernel

private theorem off3 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB3 = true := by
  decide +kernel

private theorem off4 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB4 = true := by
  decide +kernel

private theorem off5 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB5 = true := by
  decide +kernel

private theorem off6 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB6 = true := by
  decide +kernel

private theorem off7 : seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bB7 = true := by
  decide +kernel

private theorem seeds_off :
    (seedList f3bBlocks).all (fun s => offOk 9 f3bCtx.B f3bCtx.o [7, 8] s.2.2) = true := by
  change seedsOff 9 f3bCtx.B f3bCtx.o [7, 8] f3bBlocks = true
  simp only [f3bBlocks, rApp_eq, seedsOff_append, Bool.and_self,
    off0, off1, off2, off3, off4, off5, off6, off7]

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3bSplit9.g → (b : ℕ) ∈ [7, 8] := by
  decide +kernel

private theorem sym0 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3bU9 ++ f3bΦ9) f3bFacetG
    [-1, 0, 1, 1, 1, 0, 1, 0, 0] [0, 0, 1, 1, 1, 0, 1, 0, -1] 0 8 1 [0, 1, 2, 4, 6, 5, 3]
    [(7, [0, 0, -1, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 1]), (10, [0, 0, 0, 0, 1, 0, 0]),
     (12, [0, 0, 0, 1, 0, 0, 0]), (26, [0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym1 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3bU9 ++ f3bΦ9) f3bFacetG
    [0, 0, 0, 1, 1, 0, 1, 0, 0] [0, 0, 0, 1, 0, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 5, 4, 6]
    [(4, [0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym2 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3bU9 ++ f3bΦ9) f3bFacetG
    [0, 0, 0, 1, 1, 0, 1, 0, 0] [0, 0, 0, 0, 1, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 5, 3, 4, 6]
    [(0, [0, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0])] =
      true := by
  decide +kernel

private theorem sym3 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3bU9 ++ f3bΦ9) f3bFacetG
    [1, 1, 0, 0, 1, 0, 1, 0, 0] [0, 1, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [2, 0, 1, 3, 6, 5, 4]
    [(13, [0, -2, -1, 0, -1, 0, -1]), (14, [0, 1, 1, 0, 0, 0, 1]), (18, [0, 0, 0, 0, 1, 0, 0]),
     (32, [0, 0, -1, 0, 0, 0, 0]), (39, [0, 1, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym4 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3bU9 ++ f3bΦ9) f3bFacetG
    [1, 1, 0, 0, 1, 0, 1, 0, 0] [0, 1, 1, 1, 0, 0, 1, 0, 0] 0 0 0 [2, 0, 1, 6, 3, 5, 4]
    [(20, [0, -2, -1, -1, 0, 0, -1]), (21, [0, 1, 1, 0, 0, 0, 1]), (29, [0, 0, 0, 1, 0, 0, 0]),
     (35, [0, 0, -1, 0, 0, 0, 0]), (41, [0, 1, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3b` vanish. -/
theorem f3bVal_eq_zero {n : Fin f3b.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3b.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3bVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3b) f3bSplit9.jet rfl (G := f3bFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetries** of the certificate of `f3b`. -/
theorem f3bVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3bSyms, f3b.SymHoldsAt f3bVal d e.1 e.2.1 := by
  refine f3bSplit9.jet.certVal_symHoldsAt (F := f3b) (T := [
    ([-1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, -1]),
    ([0, 0, 0, 1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0, 1, 0, 0])]) (by decide +kernel) ?_
  have hg : (List.ofFn fun i => (f3bSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6] := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨f3bSplit9.jet.certVal_eq_of_check rfl rfl hg sym0 hd,
    f3bSplit9.jet.certVal_eq_of_check rfl rfl hg sym1 hd,
    f3bSplit9.jet.certVal_eq_of_check rfl rfl hg sym2 hd,
    f3bSplit9.jet.certVal_eq_of_check rfl rfl hg sym3 hd,
    f3bSplit9.jet.certVal_eq_of_check rfl rfl hg sym4 hd⟩

/-- **The reduction of `f3b` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3bVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3bDen ≠ 0) :
    (f3bTarget.map fun t => Poly.eval d t.2 * f3bVal (toVec f3b.nProp t.1) d).sum =
      (f3bMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3bDen * f3bVal (toVec f3b.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3b) f3bSplit9.jet (P := f3bU9 ++ f3bΦ9)
    (jetIbpOk_of_rows ibp) rfl rfl (G := f3bFacetG) rfl (fun _ _ => rfl) zero_ok off_cases
    (C := f3bCtx) (p := 8) f3bZS_eq f3bBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 8) (den := f3bDen) (T := f3bTarget) (Ms := f3bMs)
    (tl := f3bTargetL) (ml := f3bMsL) (zs := f3bZS) (Yb := f3bYb) f3bMT_ok f3bFac_ok
    f3bBlocks_ok f3bClaim_range f3bTargetL_lt f3bMsL_lt f3bBound f3b_parts f3bVal d hI hz hq]
  exact masters_of_comb f3b f3bVal d f3bDen f3bMs f3bMasters f3bSyms f3bMs_comb
    (f3bVal_symHoldsAt hd)

end QED.ThreeLoopE
