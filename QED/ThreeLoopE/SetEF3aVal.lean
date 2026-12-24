/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetNumRel
public import QED.ThreeLoopE.SetECertF3a
public import QED.ThreeLoopE.SetEF3aJet9

/-!
# The value function of `f3a` and its reduction

`f3aVal` is the value of the integrals of `f3a` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3aSplit9.jet` in the Minkowski sign.

* `f3aVal_eq_zero`: the scaleless sectors of `f3a`, at every label.
* `f3aVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3a` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3a`.** -/
@[expose] noncomputable def f3aVal : (Fin f3a.nProp → ℤ) → ℂ → ℂ := f3aSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3a.nLoop, ∀ j < f3a.nMom,
    jetIbpRow f3a 4 (f3aU9 ++ f3aΦ9) i j = true := fun i hi j hj =>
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

private theorem zero_ok : jetZeroOk f3a 4 f3aSplit9.jet.g f3aFacetG = true := by
  change jetZeroOk f3a 4 f3aSplit9.g f3aFacetG = true
  decide +kernel

private theorem off0 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB0 = true := by
  decide +kernel

private theorem off1 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB1 = true := by
  decide +kernel

private theorem off2 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB2 = true := by
  decide +kernel

private theorem off3 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB3 = true := by
  decide +kernel

private theorem off4 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB4 = true := by
  decide +kernel

private theorem off5 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB5 = true := by
  decide +kernel

private theorem off6 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB6 = true := by
  decide +kernel

private theorem off7 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB7 = true := by
  decide +kernel

private theorem off8 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB8 = true := by
  decide +kernel

private theorem off9 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB9 = true := by
  decide +kernel

private theorem off10 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB10 = true := by
  decide +kernel

private theorem off11 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB11 = true := by
  decide +kernel

private theorem off12 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB12 = true := by
  decide +kernel

private theorem off13 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB13 = true := by
  decide +kernel

private theorem off14 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB14 = true := by
  decide +kernel

private theorem off15 : seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aB15 = true := by
  decide +kernel

private theorem seeds_off :
    (seedList f3aBlocks).all (fun s => offOk 9 f3aCtx.B f3aCtx.o [8] s.2.2) = true := by
  change seedsOff 9 f3aCtx.B f3aCtx.o [8] f3aBlocks = true
  simp only [f3aBlocks, rApp_eq, seedsOff_append, Bool.and_self,
    off0, off1, off2, off3, off4, off5, off6, off7, off8, off9, off10, off11, off12, off13, off14,
    off15]

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3aSplit9.g → (b : ℕ) ∈ [8] := by
  decide +kernel

private theorem sym0 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 0, 1, 1, 1, 1, 0] [0, 0, 0, 1, 1, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 5, 6, 7, 3, 4]
    [(3, [0, 0, 0, -1, -1, -1, 0, -1]), (4, [0, 0, 0, 0, 0, 0, 0, 1]),
     (8, [0, 0, 0, 0, 0, 1, 0, 0]), (11, [0, 0, 0, 0, 1, 0, 0, 0]),
     (28, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym1 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 0, 0, 1, 1, 0] [0, 0, 0, 1, 0, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 5, 7]
    [(16, [0, 0, 0, -1, 0, -1, 0, -1]), (17, [0, 0, 0, 0, 0, 0, 0, 1]),
     (21, [0, 0, 0, 0, 0, 1, 0, 0]), (33, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym2 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 0, 0, 1, 1, 0] [0, 0, 0, 1, 0, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 7, 5]
    [(18, [0, 0, 0, -1, 0, -1, -1, 0]), (20, [0, 0, 0, 0, 0, 0, 1, 0]),
     (22, [0, 0, 0, 0, 0, 1, 0, 0]), (34, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym3 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 0, 0, 1, 1, 0] [0, 0, 0, 1, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 6, 4, 7, 5]
    [(25, [0, 0, 0, -1, -1, 0, -1, 0]), (27, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (36, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym4 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 0, 0, 1, 1, 0] [0, 0, 0, 0, 1, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 4, 3, 6, 7, 5]
    [(5, [0, 0, 0, 0, -1, -1, -1, 0]), (7, [0, 0, 0, 0, 0, 0, 1, 0]),
     (9, [0, 0, 0, 0, 0, 1, 0, 0]), (12, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym5 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 0, 0, 1, 0] [0, 0, 0, 1, 0, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 3, 5, 4, 6, 7]
    [(16, [0, 0, 0, -1, 0, -1, 0, -1]), (17, [0, 0, 0, 0, 0, 0, 0, 1]),
     (21, [0, 0, 0, 0, 0, 1, 0, 0]), (33, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym6 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 0, 0, 1, 0] [0, 0, 0, 0, 1, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 5, 3, 4, 6, 7]
    [(3, [0, 0, 0, 0, -1, -1, 0, -1]), (4, [0, 0, 0, 0, 0, 0, 0, 1]),
     (8, [0, 0, 0, 0, 0, 1, 0, 0]), (11, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym7 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 0, 0, 1, 0] [0, 0, 0, 0, 1, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 5, 3, 4, 7, 6]
    [(5, [0, 0, 0, 0, -1, -1, -1, 0]), (7, [0, 0, 0, 0, 0, 0, 1, 0]),
     (9, [0, 0, 0, 0, 0, 1, 0, 0]), (12, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym8 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 0, 0, 1, 0] [0, 0, 0, 0, 1, 0, 1, 1, 0] 0 0 0 [0, 1, 2, 5, 3, 6, 4, 7]
    [(0, [0, 0, 0, 0, -1, 0, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym9 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 1, 0, 1, 0] [0, 0, 0, 1, 0, 1, 1, 1, 0] 0 0 0 [0, 1, 2, 7, 6, 3, 4, 5]
    [(13, [0, 0, 0, -1, 0, -1, -1, -1]), (14, [0, 0, 0, 0, 0, 0, 0, 1]),
     (15, [0, 0, 0, 0, 0, 0, 1, 0]), (19, [0, 0, 0, 0, 0, 1, 0, 0]),
     (32, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym10 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 0, 1, 1, 1, 1, 0, 0] [0, 0, 0, 1, 0, 1, 1, 1, 0] 0 0 0 [0, 1, 2, 6, 7, 3, 4, 5]
    [(13, [0, 0, 0, -1, 0, -1, -1, -1]), (14, [0, 0, 0, 0, 0, 0, 0, 1]),
     (15, [0, 0, 0, 0, 0, 0, 1, 0]), (19, [0, 0, 0, 0, 0, 1, 0, 0]),
     (32, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym11 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 1, 1, 1, 0, 1, 0, 0] [1, 0, 0, 0, 1, 0, 1, 1, 0] 0 0 0 [2, 0, 1, 5, 3, 7, 4, 6]
    [(0, [-1, 0, 0, 0, -1, 0, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0]),
     (90, [1, 0, 0, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym12 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [1, 1, 0, 0, 1, 0, 0, 1, 0] [0, 1, 1, 1, 0, 0, 1, 0, 0] 0 0 0 [2, 0, 1, 7, 3, 5, 4, 6]
    [(44, [0, -2, -1, -1, 0, 0, -1, 0]), (45, [0, 1, 1, 0, 0, 0, 1, 0]),
     (53, [0, 0, 0, 1, 0, 0, 0, 0]), (65, [0, 0, -1, 0, 0, 0, 0, 0]),
     (74, [0, 1, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym13 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [1, 1, 1, 1, 1, 0, 1, 0, 0] [1, 1, 1, 0, 1, 0, 1, 1, 0] 0 0 0 [2, 1, 0, 5, 6, 7, 4, 3]
    [(0, [-1, -1, -2, 0, -1, 0, -1, -1]), (1, [0, 0, 1, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0]), (37, [0, 0, 1, 0, 0, 0, 0, 0]),
     (59, [0, 1, 0, 0, 0, 0, 0, 0]), (90, [1, 0, 0, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3a` vanish. -/
theorem f3aVal_eq_zero {n : Fin f3a.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3a.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3aVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3a) f3aSplit9.jet rfl (G := f3aFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetries** of the certificate of `f3a`. -/
theorem f3aVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3aSyms, f3a.SymHoldsAt f3aVal d e.1 e.2.1 := by
  refine f3aSplit9.jet.certVal_symHoldsAt (F := f3a) (T := [
    ([0, 0, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 0, 1, 0, 0]),
    ([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 1, 1, 0]),
    ([0, 0, 1, 1, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0, 1, 1, 0]),
    ([1, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 1, 1, 0, 0, 1, 0, 0]),
    ([1, 1, 1, 1, 1, 0, 1, 0, 0], [1, 1, 1, 0, 1, 0, 1, 1, 0])]) (by decide +kernel) ?_
  have hg : (List.ofFn fun i => (f3aSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym0 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym1 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym2 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym3 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym4 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym5 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym6 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym7 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym8 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym9 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym10 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym11 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym12 hd,
    f3aSplit9.jet.certVal_eq_of_check rfl rfl hg sym13 hd⟩

/-- The numerator relations of the certificate of `f3a`, without the labels that have a positive
power off the lines of `f3a`: these drop out of the sum of the relations (`f3aMs_comb'`). -/
noncomputable def f3aNumRels : List (LinComb × Poly) := [
  ([([-1, 0, 1, 1, 1, 0, 1, 0, 0], [2]), ([0, -1, 1, 1, 1, 0, 1, 0, 0], [1]),
    ([0, 0, 1, 1, 1, -1, 1, 0, 0], [-1]), ([0, 0, 1, 1, 1, 0, 1, 0, 0], [-4])],
    (f3aRels.getD 0 ([], [])).2),
  ([([1, -1, 0, 0, 1, 0, 1, 1, 0], [1]), ([1, 0, -1, 0, 1, 0, 1, 1, 0], [2]),
    ([1, 0, 0, 0, 1, -1, 1, 1, 0], [-1]), ([1, 0, 0, 0, 1, 0, 1, 1, 0], [-4])],
    (f3aRels.getD 1 ([], [])).2),
  ([([-1, 0, 1, 1, 1, 0, 1, 0, 0], [1]), ([0, -1, 1, 1, 1, 0, 1, 0, 0], [-1]),
    ([0, 0, 0, 1, 1, 0, 1, 0, 0], [-1]), ([0, 0, 1, 1, 1, -1, 1, 0, 0], [1]),
    ([0, 0, 1, 1, 1, 0, 1, -1, 0], [1])],
    (f3aRels.getD 4 ([], [])).2),
  ([([0, 0, 0, 0, 1, 0, 1, 1, 0], [-1]), ([1, -1, 0, 0, 1, 0, 1, 1, 0], [-1]),
    ([1, 0, -1, 0, 1, 0, 1, 1, 0], [1]), ([1, 0, 0, -1, 1, 0, 1, 1, 0], [1]),
    ([1, 0, 0, 0, 1, -1, 1, 1, 0], [1])],
    (f3aRels.getD 5 ([], [])).2)]

private theorem num0 : numRelOk 8 9 4 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 1, 1, 1, 0, 1, 0, 0]
    [([0, 0, 1, 1, 2, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 1, 1, 2, 0, 3, 0], [0, 1, 2, 6, 4, 5, 3, 7]),
     ([0, 0, 1, 1, 3, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 1, 2, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([0, 0, 1, 2, 1, 0, 3, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 1, 3, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([0, 0, 2, 1, 1, 0, 2, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 2, 1, 1, 0, 3, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 2, 1, 2, 0, 1, 0], [0, 1, 2, 4, 3, 5, 6, 7]),
     ([0, 0, 2, 1, 2, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 2, 1, 3, 0, 1, 0], [0, 1, 2, 4, 3, 5, 6, 7]),
     ([0, 0, 2, 2, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7])]
    [(25, [0, 0, -1, -1, -1, 0, -1, 0]), (27, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (36, [0, 0, 0, 1, 0, 0, 0, 0]),
     (50, [0, 0, 1, 0, 0, 0, 0, 0])]
    [(2, some 0), (1, some 1), (-1, some 5), (-4, none), (-2, some 3)] = true := by
  decide +kernel

private theorem zer0 : ∀ t ∈ ([([0, 0, 1, 0, 1, 0, 1, 0, 0], [-2])] : LinComb),
    f3a.zeroPred t.1 = true := by
  decide +kernel

private theorem num1 : numRelOk 8 9 4 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [1, 0, 0, 0, 1, 0, 1, 1, 0]
    [([1, 0, 0, 0, 1, 0, 2, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([1, 0, 0, 0, 1, 0, 2, 3], [0, 1, 2, 3, 7, 5, 6, 4]),
     ([1, 0, 0, 0, 1, 0, 3, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([1, 0, 0, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
     ([1, 0, 0, 0, 2, 0, 1, 3], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([1, 0, 0, 0, 2, 0, 3, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([1, 0, 0, 0, 3, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
     ([2, 0, 0, 0, 1, 0, 1, 2], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([2, 0, 0, 0, 1, 0, 1, 3], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([2, 0, 0, 0, 1, 0, 2, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([2, 0, 0, 0, 1, 0, 2, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([2, 0, 0, 0, 1, 0, 3, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([2, 0, 0, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6])]
    [(0, [-1, 0, 0, 0, -1, 0, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0]), (90, [1, 0, 0, 0, 0, 0, 0, 0])]
    [(1, some 1), (2, some 2), (-1, some 5), (-4, none), (-2, some 4)] = true := by
  decide +kernel

private theorem zer1 : ∀ t ∈ ([([1, 0, 0, 0, 0, 0, 1, 1, 0], [-2])] : LinComb),
    f3a.zeroPred t.1 = true := by
  decide +kernel

private theorem num2 : numRelOk 8 9 4 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [0, 0, 1, 1, 1, 0, 1, 0, 0]
    [([0, 0, 1, 1, 2, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 1, 1, 2, 0, 3, 0], [0, 1, 2, 6, 4, 5, 3, 7]),
     ([0, 0, 1, 1, 3, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 1, 2, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([0, 0, 1, 2, 1, 0, 3, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 1, 2, 3, 0, 1, 0], [0, 1, 2, 4, 3, 5, 6, 7]),
     ([0, 0, 1, 3, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([0, 0, 2, 1, 1, 0, 2, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 2, 1, 1, 0, 3, 0], [0, 1, 2, 6, 3, 5, 4, 7]),
     ([0, 0, 2, 1, 2, 0, 1, 0], [0, 1, 2, 4, 3, 5, 6, 7]),
     ([0, 0, 2, 1, 2, 0, 2, 0], [0, 1, 2, 4, 6, 5, 3, 7]),
     ([0, 0, 2, 1, 3, 0, 1, 0], [0, 1, 2, 4, 3, 5, 6, 7]),
     ([0, 0, 2, 2, 1, 0, 2, 0], [0, 1, 2, 3, 6, 5, 4, 7])]
    [(25, [0, 0, -1, -1, -1, 0, -1, 0]), (27, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (36, [0, 0, 0, 1, 0, 0, 0, 0]),
     (50, [0, 0, 1, 0, 0, 0, 0, 0])]
    [(1, some 0), (-1, some 1), (-1, some 2), (1, some 5), (1, some 7), (-1, some 3)] = true := by
  decide +kernel

private theorem zer2 : ∀ t ∈ ([([0, 0, 1, 0, 1, 0, 1, 0, 0], [-1])] : LinComb),
    f3a.zeroPred t.1 = true := by
  decide +kernel

private theorem num3 : numRelOk 8 9 4 [0, 1, 2, 3, 4, 5, 6, 7] (f3aU9 ++ f3aΦ9) f3aFacetG
    [1, 0, 0, 0, 1, 0, 1, 1, 0]
    [([1, 0, 0, 0, 1, 0, 2, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([1, 0, 0, 0, 1, 0, 2, 3], [0, 1, 2, 3, 7, 5, 6, 4]),
     ([1, 0, 0, 0, 1, 0, 3, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([1, 0, 0, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
     ([1, 0, 0, 0, 2, 0, 1, 3], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([1, 0, 0, 0, 2, 0, 3, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([1, 0, 0, 0, 3, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
     ([2, 0, 0, 0, 1, 0, 1, 2], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([2, 0, 0, 0, 1, 0, 1, 3], [0, 1, 2, 3, 7, 5, 4, 6]),
     ([2, 0, 0, 0, 1, 0, 2, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([2, 0, 0, 0, 1, 0, 2, 2], [0, 1, 2, 3, 6, 5, 7, 4]),
     ([2, 0, 0, 0, 1, 0, 3, 1], [0, 1, 2, 3, 6, 5, 4, 7]),
     ([2, 0, 0, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6])]
    [(0, [-1, 0, 0, 0, -1, 0, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0]), (90, [1, 0, 0, 0, 0, 0, 0, 0])]
    [(-1, some 0), (-1, some 1), (1, some 2), (1, some 3), (1, some 5), (-1, some 4)] = true := by
  decide +kernel

private theorem zer3 : ∀ t ∈ ([([1, 0, 0, 0, 0, 0, 1, 1, 0], [-1])] : LinComb),
    f3a.zeroPred t.1 = true := by
  decide +kernel

/-- **The numerator relations** hold for the values, at every irrational `d`. -/
theorem f3aVal_numRels {d : ℂ} (hd : Irr d) : ∀ e ∈ f3aNumRels,
    LinComb.eval (fun l => f3aVal (toVec f3a.nProp l) d) d e.1 = 0 := by
  have hz : f3a.ZeroSectors f3aVal d := fun _ hS _ hν => f3aVal_eq_zero hS hν hd
  have hg : (List.ofFn fun i => (f3aSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  simp only [f3aNumRels, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨f3aSplit9.jet.certVal_numRel rfl rfl rfl hg num0 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3a f3aVal d hz t.1 (zer0 t ht),
    f3aSplit9.jet.certVal_numRel rfl rfl rfl hg num1 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3a f3aVal d hz t.1 (zer1 t ht),
    f3aSplit9.jet.certVal_numRel rfl rfl rfl hg num2 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3a f3aVal d hz t.1 (zer2 t ht),
    f3aSplit9.jet.certVal_numRel rfl rfl rfl hg num3 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3a f3aVal d hz t.1 (zer3 t ht)⟩

private theorem f3aMs_comb' : LinComb.ofTerms (f3aMs ++ LinComb.smul [-1] (f3aMasters ++
    symTerms f3aSyms ++ relTerms f3aNumRels)) = [] := by
  decide +kernel

/-- **The reduction of `f3a` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3aVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3aDen ≠ 0) :
    (f3aTarget.map fun t => Poly.eval d t.2 * f3aVal (toVec f3a.nProp t.1) d).sum =
      (f3aMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3aDen * f3aVal (toVec f3a.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3a) f3aSplit9.jet (P := f3aU9 ++ f3aΦ9)
    (jetIbpOk_of_rows ibp) rfl rfl (G := f3aFacetG) rfl (fun _ _ => rfl) zero_ok off_cases
    (C := f3aCtx) (p := 32) f3aZS_eq f3aBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 32) (den := f3aDen) (T := f3aTarget) (Ms := f3aMs)
    (tl := f3aTargetL) (ml := f3aMsL) (zs := f3aZS) (Yb := f3aYb) f3aMT_ok f3aFac_ok
    f3aBlocks_ok f3aClaim_range f3aTargetL_lt f3aMsL_lt f3aBound f3a_parts f3aVal d hI hz hq]
  exact masters_of_comb_rel f3a f3aVal d f3aDen f3aMs f3aMasters f3aSyms f3aNumRels f3aMs_comb'
    (f3aVal_symHoldsAt hd) (f3aVal_numRels hd)

end QED.ThreeLoopE
