/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Small
public import QED.FourLoop.LoopC.NumC.Target.Blocks
public import QED.FourLoop.LoopC.NumC.Target.Lead
public import QED.FourLoop.LoopC.NumC.Target.Groups0
public import QED.FourLoop.LoopC.NumC.Target.Groups1
public import QED.FourLoop.LoopC.NumC.Target.Order0
public import QED.FourLoop.LoopC.NumC.Target.Order1
public import QED.FourLoop.LoopC.NumC.Target.Rows0
public import QED.FourLoop.LoopC.NumC.Target.Rows1
public import QED.FourLoop.LoopC.NumC.Target.Rows2
public import QED.FourLoop.LoopC.NumC.Target.Rows3
public import QED.FourLoop.LoopC.NumC.Target.Rows4
public import QED.FourLoop.LoopC.NumC.Target.Rows5
public import QED.FourLoop.LoopC.NumC.Target.Rows6
public import QED.FourLoop.LoopC.NumC.Target.Rows7
public import QED.FourLoop.LoopC.NumC.Target.Rows8
public import QED.FourLoop.LoopC.NumC.Target.Rows9
public import QED.FourLoop.LoopC.NumC.Target.Rows10
public import QED.FourLoop.LoopC.NumC.Target.Rows11
public import QED.FourLoop.LoopC.NumC.Target.Piece0
public import QED.FourLoop.LoopC.NumC.Target.Piece1
public import QED.FourLoop.LoopC.NumC.Target.Piece2
public import QED.FourLoop.LoopC.NumC.Target.Piece3
public import QED.FourLoop.LoopC.NumC.Target.Piece4
public import QED.FourLoop.LoopC.NumC.Target.Piece5
public import QED.FourLoop.LoopC.NumC.Target.Piece6
public import QED.FourLoop.LoopC.NumC.Target.Piece7
public import QED.FourLoop.LoopC.NumC.Target.Piece8
public import QED.FourLoop.LoopC.NumC.Target.Piece9
public import QED.FourLoop.LoopC.NumC.Target.Piece10
public import QED.FourLoop.LoopC.NumC.Target.Piece11
public import QED.FourLoop.LoopC.NumC.Target.Piece12
public import QED.FourLoop.LoopC.NumC.Target.Piece13
public import QED.FourLoop.LoopC.NumC.Target.Piece14
public import QED.FourLoop.LoopC.NumC.Target.Piece15
public import QED.FourLoop.LoopC.NumC.Target.Piece16
public import QED.FourLoop.LoopC.NumC.Target.Piece17
public import QED.FourLoop.LoopC.NumC.Target.Piece18
public import QED.FourLoop.LoopC.NumC.Target.Piece19
public import QED.FourLoop.LoopC.NumC.Target.Piece20

/-!
# The certificate of the target is accepted

* `tests`: all tests of the tables;
* `good`: **the certificate proves the reduction of the target**.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem groups_ok : ∀ i < pieces.m, PartG i := fun i hi => by
  by_cases h0 : i < 6
  · exact groups0 i h0 i.zero_le
  · exact groups1 i hi (by omega)

theorem digits_ok : ∀ i < pieces.m, labsOk [(0, pieces.bp i)] = true := fun i hi => by
  by_cases h0 : i < 6
  · exact digits0 i h0 i.zero_le
  · exact digits1 i hi (by omega)

/-- The multiplier of a combination does not matter for the test of its digits. -/
theorem labsOk_mul {s : Side} (h : labsOk [(0, s)] = true) (g : ℕ) : labsOk [(g, s)] = true := h

/-- The digits of all labels are in the range of the bounds. -/
theorem labs_ok : ∀ i < pieces.m, labsOk ((pieces.cert S).blocks i) = true := fun i hi => by
  refine List.all_eq_true.2 fun b hb => ?_
  rcases List.mem_cons.1 hb with rfl | hb
  · exact List.all_eq_true.1 (labsOk_mul (digits_ok i hi) _) _ List.mem_cons_self
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    by_cases h : i = pieces.home j
    · have e : (pieces.cert S).Sp i j = S (pieces.σ j) := ite_eq_left h
      rw [e]
      exact List.all_eq_true.1 (labsOk_mul (digitsS (pieces.σ j)) _) _ List.mem_cons_self
    · have e : (pieces.cert S).Sp i j = [] := ite_eq_right h
      rw [e]
      rfl

theorem tests : LabelTests pieces S partsOneThree mvOne false one.R one.R.d
    one.T one.T.d one.L one.L.d one.d one.dS one.n one.rows one.nT one.nR one.nO one.Wt
    one.B0 cuts where
  noTerm := noTerm
  rowPart := (.nd (j' := 2097152)
      (.nd (j' := 1048576)
      (.nd (j' := 524288)
      (.nd (j' := 262144)
      (.nd (j' := 131072)
      (.nd (j' := 65536)
      (.nd (j' := 32768)
      rows0
      rows1 (by decide +kernel))
      (.nd (j' := 98304)
      rows2
      rows3 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 196608)
      (.nd (j' := 163840)
      rows4
      rows5 (by decide +kernel))
      (.nd (j' := 229376)
      rows6
      rows7 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 393216)
      (.nd (j' := 327680)
      (.nd (j' := 294912)
      rows8
      rows9 (by decide +kernel))
      (.nd (j' := 360448)
      rows10
      rows11 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 458752)
      (.nd (j' := 425984)
      rows12
      rows13 (by decide +kernel))
      (.nd (j' := 491520)
      rows14
      rows15 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 786432)
      (.nd (j' := 655360)
      (.nd (j' := 589824)
      (.nd (j' := 557056)
      rows16
      rows17 (by decide +kernel))
      (.nd (j' := 622592)
      rows18
      rows19 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 720896)
      (.nd (j' := 688128)
      rows20
      rows21 (by decide +kernel))
      (.nd (j' := 753664)
      rows22
      rows23 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 917504)
      (.nd (j' := 851968)
      (.nd (j' := 819200)
      rows24
      rows25 (by decide +kernel))
      (.nd (j' := 884736)
      rows26
      rows27 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 983040)
      (.nd (j' := 950272)
      rows28
      rows29 (by decide +kernel))
      (.nd (j' := 1015808)
      rows30
      rows31 (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1572864)
      (.nd (j' := 1310720)
      (.nd (j' := 1179648)
      (.nd (j' := 1114112)
      (.nd (j' := 1081344)
      rows32
      rows33 (by decide +kernel))
      (.nd (j' := 1146880)
      rows34
      rows35 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1245184)
      (.nd (j' := 1212416)
      rows36
      rows37 (by decide +kernel))
      (.nd (j' := 1277952)
      rows38
      rows39 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1441792)
      (.nd (j' := 1376256)
      (.nd (j' := 1343488)
      rows40
      rows41 (by decide +kernel))
      (.nd (j' := 1409024)
      rows42
      rows43 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1507328)
      (.nd (j' := 1474560)
      rows44
      rows45 (by decide +kernel))
      (.nd (j' := 1540096)
      rows46
      rows47 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1835008)
      (.nd (j' := 1703936)
      (.nd (j' := 1638400)
      (.nd (j' := 1605632)
      rows48
      rows49 (by decide +kernel))
      (.nd (j' := 1671168)
      rows50
      rows51 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1769472)
      (.nd (j' := 1736704)
      rows52
      rows53 (by decide +kernel))
      (.nd (j' := 1802240)
      rows54
      rows55 (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 1966080)
      (.nd (j' := 1900544)
      (.nd (j' := 1867776)
      rows56
      rows57 (by decide +kernel))
      (.nd (j' := 1933312)
      rows58
      rows59 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 2031616)
      (.nd (j' := 1998848)
      rows60
      rows61 (by decide +kernel))
      (.nd (j' := 2064384)
      rows62
      rows63 (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 3145728)
      (.nd (j' := 2621440)
      (.nd (j' := 2359296)
      (.nd (j' := 2228224)
      (.nd (j' := 2162688)
      (.nd (j' := 2129920)
      rows64
      rows65 (by decide +kernel))
      (.nd (j' := 2195456)
      rows66
      rows67 (by decide +kernel)) (by decide +kernel))
      (.nd (j' := 2293760)
      (.nd (j' := 2260992)
      rows68
      (.nil (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  rowSize := size_ok
  count := count_ok
  blocks := blocks_ok
  terms := terms_ok
  srcs := srcs_ok
  first := groups_ok
  funs := funs_ok
  labels := ⟨
    piece0, piece1, piece2, piece3, piece4, piece5, piece6, piece7, piece8, piece9, piece10,
    piece11, piece12, piece13, piece14, piece15, piece16, piece17, piece18, piece19, piece20,
    piece21, piece22, piece23, piece24, piece25, piece26, piece27, piece28, piece29, piece30,
    piece31, piece32, piece33, piece34, piece35, piece36, piece37, piece38, piece39, piece40,
    piece41, piece42, piece43, piece44, piece45, piece46, piece47, piece48, piece49, piece50,
    piece51, piece52, piece53, piece54, piece55, piece56, piece57, piece58, piece59, piece60,
    piece61, piece62, piece63, piece64, piece65, piece66, piece67, piece68, piece69, piece70,
    piece71, piece72, piece73, piece74, piece75, piece76, piece77, piece78, piece79, piece80,
    trivial⟩
  cut := cuts_ok

/-- **The certificate of the target.** -/
theorem good : pieces.Good S where
  reduces := tests.reduces_oneThree rfl chOne_ok mvOne_ok
  home := home_lt
  labs := labs_ok
  low := low_ok
  order := by decide +kernel

end QED.FourLoop.LoopC.NumC.Target

end
