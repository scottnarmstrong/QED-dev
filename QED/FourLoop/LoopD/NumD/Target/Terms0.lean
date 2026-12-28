/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The terms of the certificate of the target, parts 0 to 36
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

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

end QED.FourLoop.LoopD.NumD.Target

end
