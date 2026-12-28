/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Small
public import QED.FourLoop.LoopB.NumB.Target.Functions
public import QED.FourLoop.LoopB.NumB.Target.Lead
public import QED.FourLoop.LoopB.NumB.Target.Groups0
public import QED.FourLoop.LoopB.NumB.Target.Groups1
public import QED.FourLoop.LoopB.NumB.Target.Groups2
public import QED.FourLoop.LoopB.NumB.Target.Order0
public import QED.FourLoop.LoopB.NumB.Target.Order1
public import QED.FourLoop.LoopB.NumB.Target.Order2
public import QED.FourLoop.LoopB.NumB.Target.Rows0
public import QED.FourLoop.LoopB.NumB.Target.Rows1
public import QED.FourLoop.LoopB.NumB.Target.Rows2
public import QED.FourLoop.LoopB.NumB.Target.Rows3
public import QED.FourLoop.LoopB.NumB.Target.Rows4
public import QED.FourLoop.LoopB.NumB.Target.Rows5
public import QED.FourLoop.LoopB.NumB.Target.Rows6
public import QED.FourLoop.LoopB.NumB.Target.Rows7
public import QED.FourLoop.LoopB.NumB.Target.Rows8
public import QED.FourLoop.LoopB.NumB.Target.Rows9
public import QED.FourLoop.LoopB.NumB.Target.Rows10
public import QED.FourLoop.LoopB.NumB.Target.Rows11
public import QED.FourLoop.LoopB.NumB.Target.Rows12
public import QED.FourLoop.LoopB.NumB.Target.Rows13
public import QED.FourLoop.LoopB.NumB.Target.Rows14
public import QED.FourLoop.LoopB.NumB.Target.Rows15
public import QED.FourLoop.LoopB.NumB.Target.Rows16
public import QED.FourLoop.LoopB.NumB.Target.Rows17
public import QED.FourLoop.LoopB.NumB.Target.Rows18
public import QED.FourLoop.LoopB.NumB.Target.Rows19
public import QED.FourLoop.LoopB.NumB.Target.Rows20
public import QED.FourLoop.LoopB.NumB.Target.Piece0
public import QED.FourLoop.LoopB.NumB.Target.Piece1
public import QED.FourLoop.LoopB.NumB.Target.Piece2
public import QED.FourLoop.LoopB.NumB.Target.Piece3
public import QED.FourLoop.LoopB.NumB.Target.Piece4
public import QED.FourLoop.LoopB.NumB.Target.Piece5
public import QED.FourLoop.LoopB.NumB.Target.Piece6
public import QED.FourLoop.LoopB.NumB.Target.Piece7
public import QED.FourLoop.LoopB.NumB.Target.Piece8
public import QED.FourLoop.LoopB.NumB.Target.Piece9
public import QED.FourLoop.LoopB.NumB.Target.Piece10
public import QED.FourLoop.LoopB.NumB.Target.Piece11
public import QED.FourLoop.LoopB.NumB.Target.Piece12
public import QED.FourLoop.LoopB.NumB.Target.Piece13
public import QED.FourLoop.LoopB.NumB.Target.Piece14
public import QED.FourLoop.LoopB.NumB.Target.Piece15
public import QED.FourLoop.LoopB.NumB.Target.Piece16
public import QED.FourLoop.LoopB.NumB.Target.Piece17
public import QED.FourLoop.LoopB.NumB.Target.Piece18
public import QED.FourLoop.LoopB.NumB.Target.Piece19
public import QED.FourLoop.LoopB.NumB.Target.Piece20
public import QED.FourLoop.LoopB.NumB.Target.Piece21
public import QED.FourLoop.LoopB.NumB.Target.Piece22
public import QED.FourLoop.LoopB.NumB.Target.Piece23
public import QED.FourLoop.LoopB.NumB.Target.Piece24
public import QED.FourLoop.LoopB.NumB.Target.Piece25

/-!
# The certificate of the target is accepted

* `tests`: all tests of the tables;
* `good`: **the certificate proves the reduction of the target**.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

theorem groups_ok : ∀ i < pieces.m, PartG i := fun i hi => by
  by_cases h0 : i < 9
  · exact groups0 i h0 i.zero_le
  by_cases h1 : i < 18
  · exact groups1 i h1 (by omega)
  · exact groups2 i hi (by omega)

theorem digits_ok : ∀ i < pieces.m, labsOk [(0, pieces.bp i)] = true := fun i hi => by
  by_cases h0 : i < 9
  · exact digits0 i h0 i.zero_le
  by_cases h1 : i < 18
  · exact digits1 i h1 (by omega)
  · exact digits2 i hi (by omega)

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

theorem tests : LabelTests pieces S partsOneTwo targetFinalMoves false one.R one.R.d
    one.T one.T.d one.L one.L.d one.d one.dS one.n one.rows one.nT one.nR one.nO one.Wt
    one.B0 cuts where
  noTerm := noTerm
  rowPart := (.nd (j' := 524288)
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
      (.nil (by decide +kernel)) (by decide +kernel))
      (.nil (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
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
    piece21, piece22, piece23, piece24, piece25, trivial⟩
  cut := cuts_ok

/-- **The certificate of the target.** -/
theorem good : pieces.Good S where
  reduces := tests.reduces_one rfl targetFinal_good targetFinalMoves_ok
  home := home_lt
  labs := labs_ok
  low := low_ok
  order := by decide +kernel

end QED.FourLoop.LoopB.NumB.Target

end
