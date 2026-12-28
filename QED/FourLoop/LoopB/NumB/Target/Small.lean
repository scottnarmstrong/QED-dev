/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Names

/-!
# The short tests of the certificate of the target

The end of the table of terms, the templates, the blocks of the combinations and the cuts.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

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
    (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (.nil (by decide +kernel)) (by decide +kernel))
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

theorem srcs_ok : srcsOk false partsOneTwo targetFinalMoves term one.nT one.nR
    (Nat.mul pieces.m (Nat.succ pieces.l)) one.L one.dS one.nO = true := by
  decide +kernel

/-- The cuts of the labels. -/
noncomputable def cuts : List (ℕ × ℕ) := [
  (one.B1, one.W1), (one.B2, one.W2), (one.B3, one.W3), (one.B4, one.W4), (one.B5, one.W5),
  (one.B6, one.W6), (one.B7, one.W7), (one.B8, one.W8), (one.B9, one.W9), (one.B10, one.W10),
  (one.B11, one.W11), (one.B12, one.W12), (one.B13, one.W13), (one.B14, one.W14),
  (one.B15, one.W15), (one.B16, one.W16), (one.B17, one.W17), (one.B18, one.W18),
  (one.B19, one.W19), (one.B20, one.W20), (one.B21, one.W21), (one.B22, one.W22),
  (one.B23, one.W23), (one.B24, one.W24), (one.B25, one.W25), (one.B26, one.W26)]

theorem cuts_ok : cutsOk pieces.P one.B0 cuts one.Wt = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Target

end
