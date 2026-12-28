/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Functions

/-!
# The short tests of the certificate of the target

The end of the table of terms, the templates, the blocks of the combinations and the cuts.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem terms0 : TermsPart one.nT one.T.p0 (nat_lit 5) (nat_lit 0) :=
  .of_run (by decide +kernel)

theorem terms1 : TermsPart one.nT one.T.p1 (nat_lit 5) (nat_lit 8192) :=
  .of_run (by decide +kernel)

theorem terms2 : TermsPart one.nT one.T.p2 (nat_lit 5) (nat_lit 16384) :=
  .of_run (by decide +kernel)

theorem terms3 : TermsPart one.nT one.T.p3 (nat_lit 5) (nat_lit 24576) :=
  .of_run (by decide +kernel)

theorem terms4 : TermsPart one.nT one.T.p4 (nat_lit 5) (nat_lit 32768) :=
  .of_run (by decide +kernel)

theorem terms5 : TermsPart one.nT one.T.p5 (nat_lit 5) (nat_lit 40960) :=
  .of_run (by decide +kernel)

theorem terms6 : TermsPart one.nT one.T.p6 (nat_lit 5) (nat_lit 49152) :=
  .of_run (by decide +kernel)

theorem terms7 : TermsPart one.nT one.T.p7 (nat_lit 5) (nat_lit 57344) :=
  .of_run (by decide +kernel)

theorem terms8 : TermsPart one.nT one.T.p8 (nat_lit 5) (nat_lit 65536) :=
  .of_run (by decide +kernel)

theorem terms9 : TermsPart one.nT one.T.p9 (nat_lit 5) (nat_lit 73728) :=
  .of_run (by decide +kernel)

theorem terms10 : TermsPart one.nT one.T.p10 (nat_lit 5) (nat_lit 81920) :=
  .of_run (by decide +kernel)

theorem terms11 : TermsPart one.nT one.T.p11 (nat_lit 5) (nat_lit 90112) :=
  .of_run (by decide +kernel)

theorem terms12 : TermsPart one.nT one.T.p12 (nat_lit 5) (nat_lit 98304) :=
  .of_run (by decide +kernel)

theorem terms13 : TermsPart one.nT one.T.p13 (nat_lit 5) (nat_lit 106496) :=
  .of_run (by decide +kernel)

theorem terms14 : TermsPart one.nT one.T.p14 (nat_lit 5) (nat_lit 114688) :=
  .of_run (by decide +kernel)

theorem terms15 : TermsPart one.nT one.T.p15 (nat_lit 5) (nat_lit 122880) :=
  .of_run (by decide +kernel)

theorem terms16 : TermsPart one.nT one.T.p16 (nat_lit 5) (nat_lit 131072) :=
  .of_run (by decide +kernel)

theorem terms17 : TermsPart one.nT one.T.p17 (nat_lit 5) (nat_lit 139264) :=
  .of_run (by decide +kernel)

theorem terms18 : TermsPart one.nT one.T.p18 (nat_lit 5) (nat_lit 147456) :=
  .of_run (by decide +kernel)

theorem terms19 : TermsPart one.nT one.T.p19 (nat_lit 5) (nat_lit 155648) :=
  .of_run (by decide +kernel)

theorem terms20 : TermsPart one.nT one.T.p20 (nat_lit 5) (nat_lit 163840) :=
  .of_run (by decide +kernel)

theorem terms21 : TermsPart one.nT one.T.p21 (nat_lit 5) (nat_lit 172032) :=
  .of_run (by decide +kernel)

theorem terms22 : TermsPart one.nT one.T.p22 (nat_lit 5) (nat_lit 180224) :=
  .of_run (by decide +kernel)

theorem terms23 : TermsPart one.nT one.T.p23 (nat_lit 5) (nat_lit 188416) :=
  .of_run (by decide +kernel)

theorem terms24 : TermsPart one.nT one.T.p24 (nat_lit 5) (nat_lit 196608) :=
  .of_run (by decide +kernel)

theorem terms25 : TermsPart one.nT one.T.p25 (nat_lit 5) (nat_lit 204800) :=
  .of_run (by decide +kernel)

theorem terms26 : TermsPart one.nT one.T.p26 (nat_lit 5) (nat_lit 212992) :=
  .of_run (by decide +kernel)

theorem terms27 : TermsPart one.nT one.T.p27 (nat_lit 5) (nat_lit 221184) :=
  .of_run (by decide +kernel)

theorem terms28 : TermsPart one.nT one.T.p28 (nat_lit 5) (nat_lit 229376) :=
  .of_run (by decide +kernel)

theorem terms29 : TermsPart one.nT one.T.p29 (nat_lit 5) (nat_lit 237568) :=
  .of_run (by decide +kernel)

theorem terms30 : TermsPart one.nT one.T.p30 (nat_lit 5) (nat_lit 245760) :=
  .of_run (by decide +kernel)

theorem terms31 : TermsPart one.nT one.T.p31 (nat_lit 5) (nat_lit 253952) :=
  .of_run (by decide +kernel)

theorem terms32 : TermsPart one.nT one.T.p32 (nat_lit 5) (nat_lit 262144) :=
  .of_run (by decide +kernel)

theorem terms33 : TermsPart one.nT one.T.p33 (nat_lit 5) (nat_lit 270336) :=
  .of_run (by decide +kernel)

theorem terms34 : TermsPart one.nT one.T.p34 (nat_lit 5) (nat_lit 278528) :=
  .of_run (by decide +kernel)

theorem terms35 : TermsPart one.nT one.T.p35 (nat_lit 5) (nat_lit 286720) :=
  .of_run (by decide +kernel)

theorem terms36 : TermsPart one.nT one.T.p36 (nat_lit 5) (nat_lit 294912) :=
  .of_run (by decide +kernel)

theorem terms37 : TermsPart one.nT one.T.p37 (nat_lit 5) (nat_lit 303104) :=
  .of_run (by decide +kernel)

theorem terms38 : TermsPart one.nT one.T.p38 (nat_lit 5) (nat_lit 311296) :=
  .of_run (by decide +kernel)

theorem terms39 : TermsPart one.nT one.T.p39 (nat_lit 5) (nat_lit 319488) :=
  .of_run (by decide +kernel)

theorem terms40 : TermsPart one.nT one.T.p40 (nat_lit 5) (nat_lit 327680) :=
  .of_run (by decide +kernel)

theorem terms41 : TermsPart one.nT one.T.p41 (nat_lit 5) (nat_lit 335872) :=
  .of_run (by decide +kernel)

theorem terms42 : TermsPart one.nT one.T.p42 (nat_lit 5) (nat_lit 344064) :=
  .of_run (by decide +kernel)

theorem terms43 : TermsPart one.nT one.T.p43 (nat_lit 5) (nat_lit 352256) :=
  .of_run (by decide +kernel)

theorem terms44 : TermsPart one.nT one.T.p44 (nat_lit 5) (nat_lit 360448) :=
  .of_run (by decide +kernel)

theorem terms45 : TermsPart one.nT one.T.p45 (nat_lit 5) (nat_lit 368640) :=
  .of_run (by decide +kernel)

theorem terms46 : TermsPart one.nT one.T.p46 (nat_lit 5) (nat_lit 376832) :=
  .of_run (by decide +kernel)

theorem terms47 : TermsPart one.nT one.T.p47 (nat_lit 5) (nat_lit 385024) :=
  .of_run (by decide +kernel)

theorem terms48 : TermsPart one.nT one.T.p48 (nat_lit 5) (nat_lit 393216) :=
  .of_run (by decide +kernel)

theorem terms49 : TermsPart one.nT one.T.p49 (nat_lit 5) (nat_lit 401408) :=
  .of_run (by decide +kernel)

theorem terms50 : TermsPart one.nT one.T.p50 (nat_lit 5) (nat_lit 409600) :=
  .of_run (by decide +kernel)

theorem terms51 : TermsPart one.nT one.T.p51 (nat_lit 5) (nat_lit 417792) :=
  .of_run (by decide +kernel)

theorem terms52 : TermsPart one.nT one.T.p52 (nat_lit 5) (nat_lit 425984) :=
  .of_run (by decide +kernel)

theorem terms53 : TermsPart one.nT one.T.p53 (nat_lit 5) (nat_lit 434176) :=
  .of_run (by decide +kernel)

theorem terms54 : TermsPart one.nT one.T.p54 (nat_lit 5) (nat_lit 442368) :=
  .of_run (by decide +kernel)

theorem terms55 : TermsPart one.nT one.T.p55 (nat_lit 5) (nat_lit 450560) :=
  .of_run (by decide +kernel)

theorem terms56 : TermsPart one.nT one.T.p56 (nat_lit 5) (nat_lit 458752) :=
  .of_run (by decide +kernel)

theorem terms57 : TermsPart one.nT one.T.p57 (nat_lit 5) (nat_lit 466944) :=
  .of_run (by decide +kernel)

theorem terms58 : TermsPart one.nT one.T.p58 (nat_lit 5) (nat_lit 475136) :=
  .of_run (by decide +kernel)

theorem terms59 : TermsPart one.nT one.T.p59 (nat_lit 5) (nat_lit 483328) :=
  .of_run (by decide +kernel)

theorem terms60 : TermsPart one.nT one.T.p60 (nat_lit 5) (nat_lit 491520) :=
  .of_run (by decide +kernel)

theorem terms61 : TermsPart one.nT one.T.p61 (nat_lit 5) (nat_lit 499712) :=
  .of_run (by decide +kernel)

theorem terms62 : TermsPart one.nT one.T.p62 (nat_lit 5) (nat_lit 507904) :=
  .of_run (by decide +kernel)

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
    (.nil (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel))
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

theorem srcs_ok : srcsOk false partsOneThree mvOne term one.nT one.nR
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
  (one.B75, one.W75), (one.B76, one.W76), (one.B77, one.W77), (one.B78, one.W78),
  (one.B79, one.W79), (one.B80, one.W80), (one.B81, one.W81)]

theorem cuts_ok : cutsOk pieces.P one.B0 cuts one.Wt = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
