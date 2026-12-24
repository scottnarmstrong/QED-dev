/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
public import QED.ThreeLoopE.SetECertF3i
public import QED.ThreeLoopE.SetEF3iJet9

/-!
# The value function of `f3i` and its reduction

`f3iVal` is the value of the integrals of `f3i` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3iSplit9.jet` in the Minkowski sign.

* `f3iVal_eq_zero`: the scaleless sectors of `f3i`, at every label.
* `f3iVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3i` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3i`.** -/
@[expose] noncomputable def f3iVal : (Fin f3i.nProp → ℤ) → ℂ → ℂ := f3iSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3i.nLoop, ∀ j < f3i.nMom,
    jetIbpRow f3i 4 (f3iU9 ++ f3iΦ9) i j = true := fun i hi j hj =>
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

private theorem zero_ok : jetZeroOk f3i 4 f3iSplit9.jet.g f3iFacetG = true := by
  change jetZeroOk f3i 4 f3iSplit9.g f3iFacetG = true
  decide +kernel

private theorem off0 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB0 = true := by
  decide +kernel

private theorem off1 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB1 = true := by
  decide +kernel

private theorem off2 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB2 = true := by
  decide +kernel

private theorem off3 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB3 = true := by
  decide +kernel

private theorem off4 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB4 = true := by
  decide +kernel

private theorem off5 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB5 = true := by
  decide +kernel

private theorem off6 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB6 = true := by
  decide +kernel

private theorem off7 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB7 = true := by
  decide +kernel

private theorem off8 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB8 = true := by
  decide +kernel

private theorem off9 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB9 = true := by
  decide +kernel

private theorem off10 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB10 = true := by
  decide +kernel

private theorem off11 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB11 = true := by
  decide +kernel

private theorem off12 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB12 = true := by
  decide +kernel

private theorem off13 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB13 = true := by
  decide +kernel

private theorem off14 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB14 = true := by
  decide +kernel

private theorem off15 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB15 = true := by
  decide +kernel

private theorem off16 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB16 = true := by
  decide +kernel

private theorem off17 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB17 = true := by
  decide +kernel

private theorem off18 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB18 = true := by
  decide +kernel

private theorem off19 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB19 = true := by
  decide +kernel

private theorem off20 : seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iB20 = true := by
  decide +kernel

private theorem seeds_off :
    (seedList f3iBlocks).all (fun s => offOk 9 f3iCtx.B f3iCtx.o [7, 8] s.2.2) = true := by
  change seedsOff 9 f3iCtx.B f3iCtx.o [7, 8] f3iBlocks = true
  simp only [f3iBlocks, rApp_eq, seedsOff_append, Bool.and_self,
    off0, off1, off2, off3, off4, off5, off6, off7, off8, off9, off10, off11, off12, off13, off14,
    off15, off16, off17, off18, off19, off20]

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3iSplit9.g → (b : ℕ) ∈ [7, 8] := by
  decide +kernel

private theorem sym0 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 5]
    [(7, [0, 0, 0, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 1]), (12, [0, 0, 0, 0, 1, 0, 0]),
     (15, [0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym1 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 0, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 6, 4, 5]
    [(4, [0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (14, [0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym2 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 0, 1, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 6, 3, 4, 5]
    [(0, [0, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0])] =
      true := by
  decide +kernel

private theorem sym3 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [0, 1, 1, 1, 0, 1, 0, 0, 0] [0, 1, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 4, 3, 6, 5]
    [(20, [0, -1, 0, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 1]), (23, [0, 0, 0, 0, 1, 0, 0]),
     (33, [0, 0, -1, 0, 0, 0, 0]), (55, [0, 1, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym4 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [1, 1, 0, 0, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 5]
    [(33, [-2, -1, 0, 0, -1, 0, -1]), (34, [0, 0, 0, 0, 0, 0, 1]), (38, [1, 1, 0, 0, 1, 0, 0]),
     (66, [0, -1, 0, 0, 0, 0, 0]), (78, [1, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym5 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [1, 0, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [0, 2, 1, 3, 5, 6, 4]
    [(20, [-2, 0, -1, 0, -1, 0, -1]), (21, [1, 0, 1, 0, 0, 0, 1]), (23, [0, 0, 0, 0, 1, 0, 0]),
     (66, [0, 0, -1, 0, 0, 0, 0]), (75, [1, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym6 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3iU9 ++ f3iΦ9) f3iFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [1, 0, 1, 0, 0, 1, 1, 0, 0] 0 0 0 [0, 2, 1, 3, 6, 5, 4]
    [(17, [-2, 0, -1, 0, 0, -1, -1]), (18, [1, 0, 1, 0, 0, 0, 1]), (19, [0, 0, 0, 0, 0, 1, 0]),
     (63, [0, 0, -1, 0, 0, 0, 0]), (73, [1, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3i` vanish. -/
theorem f3iVal_eq_zero {n : Fin f3i.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3i.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3iVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3i) f3iSplit9.jet rfl (G := f3iFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetries** of the certificate of `f3i`. -/
theorem f3iVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3iSyms, f3i.SymHoldsAt f3iVal d e.1 e.2.1 := by
  refine f3iSplit9.jet.certVal_symHoldsAt (F := f3i) (T := [
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0]),
    ([0, 1, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 1, 1, 0, 0])]) (by decide +kernel) ?_
  have hg : (List.ofFn fun i => (f3iSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6] := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym0 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym1 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym2 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym3 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym4 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym5 hd,
    f3iSplit9.jet.certVal_eq_of_check rfl rfl hg sym6 hd⟩

/-- **The reduction of `f3i` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3iVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3iDen ≠ 0) :
    (f3iTarget.map fun t => Poly.eval d t.2 * f3iVal (toVec f3i.nProp t.1) d).sum =
      (f3iMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3iDen * f3iVal (toVec f3i.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3i) f3iSplit9.jet (P := f3iU9 ++ f3iΦ9)
    (jetIbpOk_of_rows ibp) rfl rfl (G := f3iFacetG) rfl (fun _ _ => rfl) zero_ok off_cases
    (C := f3iCtx) (p := 16) f3iZS_eq f3iBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 16) (den := f3iDen) (T := f3iTarget) (Ms := f3iMs)
    (tl := f3iTargetL) (ml := f3iMsL) (zs := f3iZS) (Yb := f3iYb) f3iMT_ok f3iFac_ok
    f3iBlocks_ok f3iClaim_range f3iTargetL_lt f3iMsL_lt f3iBound f3i_parts f3iVal d hI hz hq]
  exact masters_of_comb f3i f3iVal d f3iDen f3iMs f3iMasters f3iSyms f3iMs_comb
    (f3iVal_symHoldsAt hd)

end QED.ThreeLoopE
