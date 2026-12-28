/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Functions
public import QED.FourLoop.LoopD.NumD.Target.Terms0
public import QED.FourLoop.LoopD.NumD.Target.Terms1

/-!
# The short tests of the certificate of the target

The end of the table of terms, the templates, the blocks of the combinations and the cuts.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem terms_ok : termsOk one.T one.nT = true :=
  TermsPart.termsOk (.nd (j' := nat_lit 524288)
    (.nd (j' := nat_lit 262144)
    (.nd (j' := nat_lit 131072)
    (.nd (j' := nat_lit 65536)
    (.nd (j' := nat_lit 32768)
    (.nd (j' := nat_lit 16384)
    (.nd (j' := nat_lit 8192)
    terms0
    terms1 (by decide +kernel))
    (.nd (j' := nat_lit 24576)
    terms2
    terms3 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 49152)
    (.nd (j' := nat_lit 40960)
    terms4
    terms5 (by decide +kernel))
    (.nd (j' := nat_lit 57344)
    terms6
    terms7 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 98304)
    (.nd (j' := nat_lit 81920)
    (.nd (j' := nat_lit 73728)
    terms8
    terms9 (by decide +kernel))
    (.nd (j' := nat_lit 90112)
    terms10
    terms11 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 114688)
    (.nd (j' := nat_lit 106496)
    terms12
    terms13 (by decide +kernel))
    (.nd (j' := nat_lit 122880)
    terms14
    terms15 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 196608)
    (.nd (j' := nat_lit 163840)
    (.nd (j' := nat_lit 147456)
    (.nd (j' := nat_lit 139264)
    terms16
    terms17 (by decide +kernel))
    (.nd (j' := nat_lit 155648)
    terms18
    terms19 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 180224)
    (.nd (j' := nat_lit 172032)
    terms20
    terms21 (by decide +kernel))
    (.nd (j' := nat_lit 188416)
    terms22
    terms23 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 229376)
    (.nd (j' := nat_lit 212992)
    (.nd (j' := nat_lit 204800)
    terms24
    terms25 (by decide +kernel))
    (.nd (j' := nat_lit 221184)
    terms26
    terms27 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 245760)
    (.nd (j' := nat_lit 237568)
    terms28
    terms29 (by decide +kernel))
    (.nd (j' := nat_lit 253952)
    terms30
    terms31 (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 393216)
    (.nd (j' := nat_lit 327680)
    (.nd (j' := nat_lit 294912)
    (.nd (j' := nat_lit 278528)
    (.nd (j' := nat_lit 270336)
    terms32
    terms33 (by decide +kernel))
    (.nd (j' := nat_lit 286720)
    terms34
    terms35 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 311296)
    (.nd (j' := nat_lit 303104)
    terms36
    terms37 (by decide +kernel))
    (.nd (j' := nat_lit 319488)
    terms38
    terms39 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 360448)
    (.nd (j' := nat_lit 344064)
    (.nd (j' := nat_lit 335872)
    terms40
    terms41 (by decide +kernel))
    (.nd (j' := nat_lit 352256)
    terms42
    terms43 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 376832)
    (.nd (j' := nat_lit 368640)
    terms44
    terms45 (by decide +kernel))
    (.nd (j' := nat_lit 385024)
    terms46
    terms47 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 458752)
    (.nd (j' := nat_lit 425984)
    (.nd (j' := nat_lit 409600)
    (.nd (j' := nat_lit 401408)
    terms48
    terms49 (by decide +kernel))
    (.nd (j' := nat_lit 417792)
    terms50
    terms51 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 442368)
    (.nd (j' := nat_lit 434176)
    terms52
    terms53 (by decide +kernel))
    (.nd (j' := nat_lit 450560)
    terms54
    terms55 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 491520)
    (.nd (j' := nat_lit 475136)
    (.nd (j' := nat_lit 466944)
    terms56
    terms57 (by decide +kernel))
    (.nd (j' := nat_lit 483328)
    terms58
    terms59 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 507904)
    (.nd (j' := nat_lit 499712)
    terms60
    terms61 (by decide +kernel))
    (.nd (j' := nat_lit 516096)
    terms62
    terms63 (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 786432)
    (.nd (j' := nat_lit 655360)
    (.nd (j' := nat_lit 589824)
    (.nd (j' := nat_lit 557056)
    (.nd (j' := nat_lit 540672)
    (.nd (j' := nat_lit 532480)
    terms64
    terms65 (by decide +kernel))
    (.nd (j' := nat_lit 548864)
    terms66
    terms67 (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 573440)
    (.nd (j' := nat_lit 565248)
    terms68
    terms69 (by decide +kernel))
    (.nd (j' := nat_lit 581632)
    terms70
    terms71 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nd (j' := nat_lit 622592)
    (.nd (j' := nat_lit 606208)
    (.nd (j' := nat_lit 598016)
    terms72
    terms73 (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)

theorem noTerm : ∀ i, blockAt i one.T.d = .none :=
  blockAt_constBlock (α := ByLabel.Term) .none

theorem size_ok :
    Nat.ble one.rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) one.d)) = true := by
  decide +kernel

theorem count_ok :
    Nat.beq one.rows (Nat.add one.n (Nat.mul pieces.m (Nat.succ pieces.l))) = true := by
  decide +kernel

theorem blocks_ok : ByLabel.blocksOk pieces.P.cfg
    (fun j => one.R.at one.R.d (2 ^ one.d / 2) j)
    ((List.range pieces.m).flatMap (pieces.cert S).blocks) one.n one.nR = true := by
  decide +kernel

theorem srcs_ok : srcsOk false partsOneBox mvOne term one.nT one.nR
    (Nat.mul pieces.m (Nat.succ pieces.l)) one.L one.dS one.nO = true := by
  decide +kernel

/-- The cuts of the labels. -/
noncomputable def cuts : List (ℕ × ℕ) := [
  (one.B1, one.W1), (one.B2, one.W2), (one.B3, one.W3), (one.B4, one.W4), (one.B5, one.W5),
  (one.B6, one.W6), (one.B7, one.W7), (one.B8, one.W8), (one.B9, one.W9), (one.B10, one.W10),
  (one.B11, one.W11), (one.B12, one.W12), (one.B13, one.W13), (one.B14, one.W14),
  (one.B15, one.W15), (one.B16, one.W16), (one.B17, one.W17), (one.B18, one.W18),
  (one.B19, one.W19), (one.B20, one.W20), (one.B21, one.W21), (one.B22, one.W22),
  (one.B23, one.W23), (one.B24, one.W24), (one.B25, one.W25), (one.B26, one.W26),
  (one.B27, one.W27), (one.B28, one.W28), (one.B29, one.W29), (one.B30, one.W30),
  (one.B31, one.W31), (one.B32, one.W32), (one.B33, one.W33), (one.B34, one.W34),
  (one.B35, one.W35), (one.B36, one.W36), (one.B37, one.W37), (one.B38, one.W38),
  (one.B39, one.W39), (one.B40, one.W40), (one.B41, one.W41), (one.B42, one.W42),
  (one.B43, one.W43), (one.B44, one.W44), (one.B45, one.W45), (one.B46, one.W46),
  (one.B47, one.W47), (one.B48, one.W48), (one.B49, one.W49), (one.B50, one.W50),
  (one.B51, one.W51), (one.B52, one.W52), (one.B53, one.W53), (one.B54, one.W54),
  (one.B55, one.W55), (one.B56, one.W56), (one.B57, one.W57), (one.B58, one.W58),
  (one.B59, one.W59), (one.B60, one.W60), (one.B61, one.W61), (one.B62, one.W62),
  (one.B63, one.W63), (one.B64, one.W64), (one.B65, one.W65), (one.B66, one.W66),
  (one.B67, one.W67), (one.B68, one.W68), (one.B69, one.W69), (one.B70, one.W70),
  (one.B71, one.W71), (one.B72, one.W72), (one.B73, one.W73), (one.B74, one.W74),
  (one.B75, one.W75), (one.B76, one.W76), (one.B77, one.W77)]

theorem cuts_ok : cutsOk pieces.P one.B0 cuts one.Wt = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Target

end
