/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
public import QED.ThreeLoopE.SetECertF3d
public import QED.ThreeLoopE.SetEF3dJet9

/-!
# The value function of `f3d` and its reduction

`f3dVal` is the value of the integrals of `f3d` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3dSplit9.jet` in the Minkowski sign.

* `f3dVal_eq_zero`: the scaleless sectors of `f3d`, at every label.
* `f3dVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3d` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3d`.** -/
@[expose] noncomputable def f3dVal : (Fin f3d.nProp → ℤ) → ℂ → ℂ := f3dSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3d.nLoop, ∀ j < f3d.nMom,
    jetIbpRow f3d 4 (f3dU9 ++ f3dΦ9) i j = true := fun i hi j hj =>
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

private theorem zero_ok : jetZeroOk f3d 4 f3dSplit9.jet.g f3dFacetG = true := by
  change jetZeroOk f3d 4 f3dSplit9.g f3dFacetG = true
  decide +kernel

private theorem off0 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB0 = true := by
  decide +kernel

private theorem off1 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB1 = true := by
  decide +kernel

private theorem off2 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB2 = true := by
  decide +kernel

private theorem off3 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB3 = true := by
  decide +kernel

private theorem off4 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB4 = true := by
  decide +kernel

private theorem off5 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB5 = true := by
  decide +kernel

private theorem off6 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB6 = true := by
  decide +kernel

private theorem off7 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB7 = true := by
  decide +kernel

private theorem off8 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB8 = true := by
  decide +kernel

private theorem off9 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB9 = true := by
  decide +kernel

private theorem off10 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB10 = true := by
  decide +kernel

private theorem off11 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB11 = true := by
  decide +kernel

private theorem off12 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB12 = true := by
  decide +kernel

private theorem off13 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB13 = true := by
  decide +kernel

private theorem off14 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB14 = true := by
  decide +kernel

private theorem off15 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB15 = true := by
  decide +kernel

private theorem off16 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB16 = true := by
  decide +kernel

private theorem off17 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB17 = true := by
  decide +kernel

private theorem off18 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB18 = true := by
  decide +kernel

private theorem off19 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB19 = true := by
  decide +kernel

private theorem off20 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB20 = true := by
  decide +kernel

private theorem off21 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB21 = true := by
  decide +kernel

private theorem off22 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB22 = true := by
  decide +kernel

private theorem off23 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB23 = true := by
  decide +kernel

private theorem off24 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB24 = true := by
  decide +kernel

private theorem off25 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB25 = true := by
  decide +kernel

private theorem off26 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB26 = true := by
  decide +kernel

private theorem off27 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB27 = true := by
  decide +kernel

private theorem off28 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB28 = true := by
  decide +kernel

private theorem off29 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB29 = true := by
  decide +kernel

private theorem off30 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB30 = true := by
  decide +kernel

private theorem off31 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB31 = true := by
  decide +kernel

private theorem off32 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB32 = true := by
  decide +kernel

private theorem off33 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB33 = true := by
  decide +kernel

private theorem off34 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB34 = true := by
  decide +kernel

private theorem off35 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB35 = true := by
  decide +kernel

private theorem off36 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB36 = true := by
  decide +kernel

private theorem off37 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB37 = true := by
  decide +kernel

private theorem off38 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB38 = true := by
  decide +kernel

private theorem off39 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB39 = true := by
  decide +kernel

private theorem off40 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB40 = true := by
  decide +kernel

private theorem off41 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB41 = true := by
  decide +kernel

private theorem off42 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB42 = true := by
  decide +kernel

private theorem off43 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB43 = true := by
  decide +kernel

private theorem off44 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB44 = true := by
  decide +kernel

private theorem off45 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB45 = true := by
  decide +kernel

private theorem off46 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB46 = true := by
  decide +kernel

private theorem off47 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB47 = true := by
  decide +kernel

private theorem off48 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB48 = true := by
  decide +kernel

private theorem off49 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB49 = true := by
  decide +kernel

private theorem off50 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB50 = true := by
  decide +kernel

private theorem off51 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB51 = true := by
  decide +kernel

private theorem off52 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB52 = true := by
  decide +kernel

private theorem off53 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB53 = true := by
  decide +kernel

private theorem off54 : seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dB54 = true := by
  decide +kernel

private theorem seeds_off :
    (seedList f3dBlocks).all (fun s => offOk 9 f3dCtx.B f3dCtx.o [8] s.2.2) = true := by
  change seedsOff 9 f3dCtx.B f3dCtx.o [8] f3dBlocks = true
  simp only [f3dBlocks, rApp_eq, seedsOff_append, Bool.and_self,
    off0, off1, off2, off3, off4, off5, off6, off7, off8, off9, off10, off11, off12, off13, off14,
    off15, off16, off17, off18, off19, off20, off21, off22, off23, off24, off25, off26, off27,
    off28, off29, off30, off31, off32, off33, off34, off35, off36, off37, off38, off39, off40,
    off41, off42, off43, off44, off45, off46, off47, off48, off49, off50, off51, off52, off53,
    off54]

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3dSplit9.g → (b : ℕ) ∈ [8] := by
  decide +kernel

private theorem sym0 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 0, 1, 1, 1, 0, 1, 0, 0] [-1, 0, 1, 1, 0, 1, 0, 1, 0] 0 0 1 [0, 1, 2, 3, 5, 4, 7, 6]
    [(20, [0, 0, -1, -1, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 0, 1]),
     (23, [0, 0, 0, 0, 0, 1, 0, 0]), (34, [0, 0, 0, 1, 0, 0, 0, 0]),
     (59, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym1 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 0, 1, 1, 1, 0, 1, 0, 0] [0, -1, 1, 1, 0, 1, 0, 1, 0] 0 1 1 [0, 1, 2, 4, 5, 6, 7, 3]
    [(20, [0, 0, -1, -1, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 0, 1]),
     (23, [0, 0, 0, 0, 0, 1, 0, 0]), (34, [0, 0, 0, 1, 0, 0, 0, 0]),
     (59, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym2 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 0, 1, 1, 1, 0, 1, 0, 0] [0, 1, 0, 0, 1, 1, 1, 0, -1] 0 8 1 [0, 2, 1, 5, 4, 6, 3, 7]
    [(9, [0, -1, 0, 0, -1, -1, -1, 0]), (11, [0, 0, 0, 0, 0, 0, 1, 0]),
     (13, [0, 0, 0, 0, 0, 1, 0, 0]), (16, [0, 0, 0, 0, 1, 0, 0, 0]),
     (77, [0, 1, 0, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym3 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 0, 1, 1, 1, 0, 1, 0, 0] [0, 0, 1, 1, 1, 0, 1, 0, -1] 0 8 1 [0, 1, 2, 4, 6, 5, 3, 7]
    [(24, [0, 0, -1, -1, -1, 0, -1, 0]), (26, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (35, [0, 0, 0, 1, 0, 0, 0, 0]),
     (64, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym4 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 1, 0, 0, 1, 1, 1, 0, 0] [0, -1, 1, 1, 1, 0, 1, 0, 0] 0 1 1 [0, 2, 1, 5, 6, 3, 4, 7]
    [(24, [0, 0, -1, -1, -1, 0, -1, 0]), (26, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (35, [0, 0, 0, 1, 0, 0, 0, 0]),
     (64, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym5 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 1, 0, 0, 1, 1, 1, 0, 0] [0, 1, -1, 0, 1, 1, 1, 0, 0] 0 2 1 [0, 1, 2, 3, 5, 6, 4, 7]
    [(9, [0, -1, 0, 0, -1, -1, -1, 0]), (11, [0, 0, 0, 0, 0, 0, 1, 0]),
     (13, [0, 0, 0, 0, 0, 1, 0, 0]), (16, [0, 0, 0, 0, 1, 0, 0, 0]),
     (77, [0, 1, 0, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym6 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [-1, 1, 0, 0, 1, 1, 1, 0, 0] [0, 0, 1, 1, 0, 1, 0, 1, -1] 0 8 1 [0, 2, 1, 5, 3, 6, 7, 4]
    [(20, [0, 0, -1, -1, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 0, 1]),
     (23, [0, 0, 0, 0, 0, 1, 0, 0]), (34, [0, 0, 0, 1, 0, 0, 0, 0]),
     (59, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym7 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 5, 7]
    [(24, [0, 0, 0, -1, -1, 0, -1, 0]), (26, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (35, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym8 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 0, 0, 1, 1, 0] 0 0 0 [0, 1, 2, 3, 6, 7, 4, 5]
    [(17, [0, 0, 0, -1, 0, 0, -1, -1]), (18, [0, 0, 0, 0, 0, 0, 0, 1]),
     (19, [0, 0, 0, 0, 0, 0, 1, 0]), (33, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym9 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 0, 1, 0, 1, 1, 0] 0 0 0 [0, 1, 2, 6, 3, 7, 4, 5]
    [(4, [0, 0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 0, 1]),
     (6, [0, 0, 0, 0, 0, 0, 1, 0]), (14, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym10 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 0, 0, 1, 1, 1, 0] 0 0 0 [0, 1, 2, 6, 7, 3, 4, 5]
    [(0, [0, 0, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0])] =
      true := by
  decide +kernel

private theorem sym11 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 0, 1, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 6, 3, 4, 7, 5]
    [(7, [0, 0, 0, 0, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 0, 1]),
     (12, [0, 0, 0, 0, 0, 1, 0, 0]), (15, [0, 0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym12 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 1, 0, 0] [0, 0, 0, 1, 1, 1, 0, 1, 0] 0 0 0 [0, 1, 2, 3, 5, 4, 7, 6]
    [(7, [0, 0, 0, -1, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 0, 1]),
     (12, [0, 0, 0, 0, 0, 1, 0, 0]), (15, [0, 0, 0, 0, 1, 0, 0, 0]),
     (28, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym13 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 1, 0, 0] [0, 0, 0, 1, 1, 0, 1, 1, 0] 0 0 0 [0, 1, 2, 3, 5, 7, 4, 6]
    [(4, [0, 0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 0, 1]),
     (6, [0, 0, 0, 0, 0, 0, 1, 0]), (14, [0, 0, 0, 0, 1, 0, 0, 0]),
     (25, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym14 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 0, 0, 1, 1, 1, 1, 0, 0] [0, 0, 0, 1, 0, 1, 1, 1, 0] 0 0 0 [0, 1, 2, 3, 7, 5, 6, 4]
    [(0, [0, 0, 0, -1, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]),
     (22, [0, 0, 0, 1, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym15 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 1, 0, 0, 1, 1, 1, 0, 0] [0, 0, 1, 1, 0, 1, 0, 1, 0] 0 0 0 [0, 2, 1, 4, 3, 5, 7, 6]
    [(20, [0, 0, -1, -1, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 0, 1]),
     (23, [0, 0, 0, 0, 0, 1, 0, 0]), (34, [0, 0, 0, 1, 0, 0, 0, 0]),
     (59, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym16 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [0, 1, 0, 0, 1, 1, 1, 0, 0] [0, 0, 1, 1, 1, 0, 1, 0, 0] 0 0 0 [0, 2, 1, 4, 5, 3, 6, 7]
    [(24, [0, 0, -1, -1, -1, 0, -1, 0]), (26, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (35, [0, 0, 0, 1, 0, 0, 0, 0]),
     (64, [0, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym17 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [1, 0, 1, 0, 0, 1, 0, 1, 0] [1, 0, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 5, 4, 7, 6]
    [(46, [-1, 0, 0, 0, -1, 0, -1, 0]), (48, [0, 0, 0, 0, 0, 0, 1, 0]),
     (52, [0, 0, 0, 0, 1, 0, 0, 0]), (106, [0, 0, -1, 0, 0, 0, 0, 0]),
     (126, [1, 0, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym18 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [1, 1, 0, 0, 1, 0, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 4, 6, 5, 7]
    [(74, [-2, -1, 0, 0, -1, 0, -1, 0]), (75, [0, 0, 0, 0, 0, 0, 1, 0]),
     (79, [1, 1, 0, 0, 1, 0, 0, 0]), (106, [0, -1, 0, 0, 0, 0, 0, 0]),
     (129, [1, 1, 0, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym19 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [0, 1, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [2, 0, 1, 3, 5, 6, 4, 7]
    [(46, [0, -2, -1, 0, -1, 0, -1, 0]), (48, [0, 1, 1, 0, 0, 0, 1, 0]),
     (52, [0, 0, 0, 0, 1, 0, 0, 0]), (74, [0, 0, -1, 0, 0, 0, 0, 0]),
     (92, [0, 1, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym20 : JetFamily.symOk 8 9 [0, 1, 2, 3, 4, 5, 6, 7] (f3dU9 ++ f3dΦ9) f3dFacetG
    [1, 1, 0, 0, 1, 1, 0, 0, 0] [0, 1, 1, 1, 0, 0, 1, 0, 0] 0 0 0 [2, 0, 1, 5, 3, 6, 4, 7]
    [(55, [0, -2, -1, -1, 0, 0, -1, 0]), (57, [0, 1, 1, 0, 0, 0, 1, 0]),
     (68, [0, 0, 0, 1, 0, 0, 0, 0]), (81, [0, 0, -1, 0, 0, 0, 0, 0]),
     (95, [0, 1, 1, 0, 0, 0, 0, 0])] =
      true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3d` vanish. -/
theorem f3dVal_eq_zero {n : Fin f3d.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3d.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3dVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3d) f3dSplit9.jet rfl (G := f3dFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetries** of the certificate of `f3d`. -/
theorem f3dVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3dSyms, f3d.SymHoldsAt f3dVal d e.1 e.2.1 := by
  refine f3dSplit9.jet.certVal_symHoldsAt (F := f3d) (T := [
    ([-1, 0, 1, 1, 1, 0, 1, 0, 0], [-1, 0, 1, 1, 0, 1, 0, 1, 0]),
    ([-1, 0, 1, 1, 1, 0, 1, 0, 0], [0, -1, 1, 1, 0, 1, 0, 1, 0]),
    ([-1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 1, 0, 0, 1, 1, 1, 0, -1]),
    ([-1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, -1]),
    ([-1, 1, 0, 0, 1, 1, 1, 0, 0], [0, -1, 1, 1, 1, 0, 1, 0, 0]),
    ([-1, 1, 0, 0, 1, 1, 1, 0, 0], [0, 1, -1, 0, 1, 1, 1, 0, 0]),
    ([-1, 1, 0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, -1]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 1, 1, 0]),
    ([0, 0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 1, 1, 0]),
    ([0, 1, 0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0]),
    ([0, 1, 0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, 0]),
    ([1, 0, 1, 0, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0]),
    ([1, 1, 0, 0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 1, 0, 0])]) (by decide +kernel) ?_
  have hg : (List.ofFn fun i => (f3dSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym0 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym1 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym2 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym3 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym4 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym5 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym6 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym7 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym8 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym9 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym10 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym11 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym12 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym13 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym14 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym15 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym16 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym17 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym18 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym19 hd,
    f3dSplit9.jet.certVal_eq_of_check rfl rfl hg sym20 hd⟩

/-- **The reduction of `f3d` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3dVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3dDen ≠ 0) :
    (f3dTarget.map fun t => Poly.eval d t.2 * f3dVal (toVec f3d.nProp t.1) d).sum =
      (f3dMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3dDen * f3dVal (toVec f3d.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3d) f3dSplit9.jet (P := f3dU9 ++ f3dΦ9)
    (jetIbpOk_of_rows ibp) rfl rfl (G := f3dFacetG) rfl (fun _ _ => rfl) zero_ok off_cases
    (C := f3dCtx) (p := 32) f3dZS_eq f3dBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 32) (den := f3dDen) (T := f3dTarget) (Ms := f3dMs)
    (tl := f3dTargetL) (ml := f3dMsL) (zs := f3dZS) (Yb := f3dYb) f3dMT_ok f3dFac_ok
    f3dBlocks_ok f3dClaim_range f3dTargetL_lt f3dMsL_lt f3dBound f3d_parts f3dVal d hI hz hq]
  exact masters_of_comb f3d f3dVal d f3dDen f3dMs f3dMasters f3dSyms f3dMs_comb
    (f3dVal_symHoldsAt hd)

end QED.ThreeLoopE
