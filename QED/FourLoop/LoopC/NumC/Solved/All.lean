/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.System
public import QED.FourLoop.LoopC.NumC.Solved.Limits0
public import QED.FourLoop.LoopC.NumC.Solved.Limits1
public import QED.FourLoop.LoopC.NumC.Solved.LimitsC
public import QED.FourLoop.LoopC.NumC.Solved.SolveD
public import QED.FourLoop.LoopC.NumC.Long.Names
public import QED.FourLoop.LoopB.LabelStored
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The equations of all functions
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

/-- **All relations tend to zero.** -/
theorem relations_vanish
    (hh8 : headsBad System8.heads ⊆ bad) :
    ∀ i < S.m, ((F.rel i).form (F.sel i)).Vanishes bad
      fun d x c => Solution.value d x (T.back c) := by
  refine Range.all ?_
  refine Range.append (b := 1863) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel0 ?_) ?_
  · refine Range.append (b := 400)
      (F.limits0) ?_
    refine Range.append (b := 800)
      (F.limits1) ?_
    refine Range.append (b := 1200)
      (F.limits2) ?_
    refine Range.append (b := 1600)
      (F.limits3) ?_
    refine Range.append (b := 1863)
      (F.limits4) ?_
    exact GroupData.range_nil 1863
  refine Range.append (b := 1864) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel1 ?_) ?_
  · refine Range.append (b := 1864)
      (F.limits5) ?_
    exact GroupData.range_nil 1864
  refine Range.append (b := 1865) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel2 ?_) ?_
  · refine Range.append (b := 1865)
      (F.limits6) ?_
    exact GroupData.range_nil 1865
  refine Range.append (b := 2237) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel3 ?_) ?_
  · refine Range.append (b := 2237)
      (F.limits7) ?_
    exact GroupData.range_nil 2237
  refine Range.append (b := 2245) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel4 ?_) ?_
  · refine Range.append (b := 2245)
      (F.limits8) ?_
    exact GroupData.range_nil 2245
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel5 ?_) ?_
  · refine Range.append (b := 2645)
      (F.limits9) ?_
    refine Range.append (b := 3045)
      (F.limits10) ?_
    refine Range.append (b := 3091)
      (F.limits11) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3130) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel6 ?_) ?_
  · refine Range.append (b := 3130)
      (F.limits12) ?_
    exact GroupData.range_nil 3130
  refine Range.append (b := 3148) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel7 ?_) ?_
  · refine Range.append (b := 3148)
      (F.limits13) ?_
    exact GroupData.range_nil 3148
  refine Range.append (b := 3151) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel8 ?_) ?_
  · refine Range.append (b := 3151)
      (F.limits14) ?_
    exact GroupData.range_nil 3151
  refine Range.append (b := 3224) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel9 ?_) ?_
  · refine Range.append (b := 3224)
      (F.limits15) ?_
    exact GroupData.range_nil 3224
  refine Range.append (b := 3232) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel10 ?_) ?_
  · refine Range.append (b := 3232)
      (F.limits16) ?_
    exact GroupData.range_nil 3232
  refine Range.append (b := 3236) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel11 ?_) ?_
  · refine Range.append (b := 3236)
      (F.limits17) ?_
    exact GroupData.range_nil 3236
  refine Range.append (b := 3238) (GroupData.range_sel (δ := A4.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel12 ?_) ?_
  · refine Range.append (b := 3238)
      (F.limits18) ?_
    exact GroupData.range_nil 3238
  refine Range.append (b := 3243) (GroupData.range_sel (δ := A5.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel13 ?_) ?_
  · refine Range.append (b := 3243)
      (F.limits19) ?_
    exact GroupData.range_nil 3243
  refine Range.append (b := 3377) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel14 ?_) ?_
  · refine Range.append (b := 3377)
      (F.limits20) ?_
    exact GroupData.range_nil 3377
  refine Range.append (b := 3388) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel15 ?_) ?_
  · refine Range.append (b := 3388)
      (F.limits21) ?_
    exact GroupData.range_nil 3388
  refine Range.append (b := 3389) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel16 ?_) ?_
  · refine Range.append (b := 3389)
      (F.limits22) ?_
    exact GroupData.range_nil 3389
  refine Range.append (b := 3390) (GroupData.range_sel (δ := A6.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel17 ?_) ?_
  · refine Range.append (b := 3390)
      (F.limits23) ?_
    exact GroupData.range_nil 3390
  refine Range.append (b := 3391) (GroupData.range_sel (δ := A7.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel18 ?_) ?_
  · refine Range.append (b := 3391)
      (F.limits24) ?_
    exact GroupData.range_nil 3391
  refine Range.append (b := 3448) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel19 ?_) ?_
  · refine Range.append (b := 3448)
      (F.limits25) ?_
    exact GroupData.range_nil 3448
  refine Range.append (b := 3451) (GroupData.range_sel (δ := A8.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel20 ?_) ?_
  · refine Range.append (b := 3451)
      (F.limits26) ?_
    exact GroupData.range_nil 3451
  refine Range.append (b := 3502) (GroupData.range_sel (δ := C.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel21 ?_) ?_
  · refine Range.append (b := 3502)
      (F.limitsC) ?_
    exact GroupData.range_nil 3502
  refine Range.append (b := 3503) (GroupData.range_sel (δ := CB.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    F.sel22 ?_) ?_
  · refine Range.append (b := 3503)
      (F.limitsCB hh8) ?_
    exact GroupData.range_nil 3503
  exact GroupData.range_nil 3503

/-- **The relations of the derivatives tend to zero.** -/
theorem derivatives_vanish
    (hh3 : headsBad System3.heads ⊆ bad)
    (hh8 : headsBad System8.heads ⊆ bad) :
    ∀ i < 223, ((D.rel i).form (D.sel i)).Vanishes bad
      fun d x c => Solution.value d x (T.back c) := by
  refine Range.all ?_
  refine Range.append (b := 189) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel0 ?_) ?_
  · refine Range.append (b := 189)
      (D.limits0) ?_
    exact GroupData.range_nil 189
  refine Range.append (b := 191) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel1 ?_) ?_
  · refine Range.append (b := 191)
      (D.limits1) ?_
    exact GroupData.range_nil 191
  refine Range.append (b := 193) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel2 ?_) ?_
  · refine Range.append (b := 193)
      (D.limits2 hh3) ?_
    exact GroupData.range_nil 193
  refine Range.append (b := 194) (GroupData.range_sel (δ := A9.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel3 ?_) ?_
  · refine Range.append (b := 194)
      (D.limits3) ?_
    exact GroupData.range_nil 194
  refine Range.append (b := 195) (GroupData.range_sel (δ := A10.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel4 ?_) ?_
  · refine Range.append (b := 195)
      (D.limits4) ?_
    exact GroupData.range_nil 195
  refine Range.append (b := 221) (GroupData.range_sel (δ := CD.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel5 ?_) ?_
  · refine Range.append (b := 221)
      (D.limitsCD) ?_
    exact GroupData.range_nil 221
  refine Range.append (b := 223) (GroupData.range_sel (δ := CE.col)
    (p := fun δ i => ((D.rel i).form δ).Vanishes bad
      fun d x c => Solution.value d x (T.back c))
    D.sel6 ?_) ?_
  · refine Range.append (b := 223)
      (D.limitsCE hh8) ?_
    exact GroupData.range_nil 223
  exact GroupData.range_nil 223

/-- **The equations pass their test.** -/
theorem equations_ok : ∀ i < 223, ∃ G c, S.lamOk G = true ∧
    S.derOkK G (D.sel i) c i (D.rel i) (E.eq i) = true := by
  refine Range.all ?_
  refine Range.append (b := 189) (GroupData.range_sel (δ := A1.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel0 ?_) ?_
  · refine Range.append (b := 189)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders0 i h1 h2⟩) ?_
    exact GroupData.range_nil 189
  refine Range.append (b := 191) (GroupData.range_sel (δ := A2.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel1 ?_) ?_
  · refine Range.append (b := 191)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders1 i h1 h2⟩) ?_
    exact GroupData.range_nil 191
  refine Range.append (b := 193) (GroupData.range_sel (δ := A3.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel2 ?_) ?_
  · refine Range.append (b := 193)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders2 i h1 h2⟩) ?_
    exact GroupData.range_nil 193
  refine Range.append (b := 194) (GroupData.range_sel (δ := A9.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel3 ?_) ?_
  · refine Range.append (b := 194)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders3 i h1 h2⟩) ?_
    exact GroupData.range_nil 194
  refine Range.append (b := 195) (GroupData.range_sel (δ := A10.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel4 ?_) ?_
  · refine Range.append (b := 195)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders4 i h1 h2⟩) ?_
    exact GroupData.range_nil 195
  refine Range.append (b := 221) (GroupData.range_sel (δ := CD.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel5 ?_) ?_
  · refine Range.append (b := 221)
      (fun i h1 h2 => ⟨GD0, _, GD0.lam_ok, GroupData.rangeAll_spec GD0.ders5 i h1 h2⟩) ?_
    exact GroupData.range_nil 221
  refine Range.append (b := 223) (GroupData.range_sel (δ := CE.col)
    (p := fun δ i => ∃ G c, S.lamOk G = true ∧
      S.derOkK G δ c i (D.rel i) (E.eq i) = true)
    D.sel6 ?_) ?_
  · refine Range.append (b := 222)
      (fun i h1 h2 => ⟨GD1, _, GD1.lam_ok, GroupData.rangeAll_spec GD1.ders0 i h1 h2⟩) ?_
    refine Range.append (b := 223)
      (fun i h1 h2 => ⟨GD2, _, GD2.lam_ok, GroupData.rangeAll_spec GD2.ders0 i h1 h2⟩) ?_
    exact GroupData.range_nil 223
  exact GroupData.range_nil 223

-- the functions of the equations
number_text fnMap "
5d007c00de00dd00dc00da00d900d800d700d600d500d400d300960091008c008a0088008700740072006e0068006600
480047003c003500db00d200ca007a00d100d000cf00ce00cd00cc00cb00c900c800c700c600c500c400c300c200c100
c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900
a800a700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098009700950094009300920090008f00
8e008d008b00890086008500840083008200810080007f007e007d007b00790078007700760075007300710070006f00
6d006c006b006a00690067006500640063006200610060005f005e005c005b005a005900580057005600550054005300
5200510050004f004e004d004c004b004a00490046004500440043004200410040003f003e003d003b003a0039003800
37003600340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f00
1e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a00090008000700
06000500040003000200010000"

end QED.FourLoop.LoopC.NumC.Solved

namespace QED.FourLoop.LoopC.NumC.Solution

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

/-- The points `x` that are left out: the zeros of the denominators, of the determinant and of the
factors of the equations, and those of the leading polynomials of the certificates. -/
noncomputable def badPts : Finset ℝ := by
  classical
  exact Solved.S.tablesBad Solved.F.sel Solved.F.rel Solved.E.eq 223 ∪
    (headsBad System3.heads ∪ headsBad System8.heads)

/-- The equations, with the numbers of their functions. -/
noncomputable def rows : List (ℕ × Form) :=
  GroupData.equations Solved.E.eq (digit16 Solved.fnMap) Solved.T.back 223

theorem rows_vanish (hb : badPts ⊆ bad) : RowsVanish bad value rows := by
  classical
  have h1 := Finset.union_subset_iff.1 hb
  have h2 := Finset.union_subset_iff.1 h1.2
  exact GroupData.equations_vanish Solved.solution_ok Solved.fits Solved.entries
    (Solved.relations_vanish h2.2) _ Solved.equations_ok
    (Solved.derivatives_vanish h2.1 h2.2) h1.1

theorem rows_stored : withCols 1 Long.cs (storedOk K Long.N rows) = true := by
  decide +kernel

/-- **The stored equation holds at `d = 4`** for the functions of the list. -/
theorem rows_ok (hb : badPts ⊆ bad) (i : Fin Long.N)
    (h : (rows.any fun q => Nat.beq q.1 i) = true) :
    (rowForm (K + i) (Long.eqLead i) (Long.eqCoef i)).Vanishes bad value :=
  stored_vanishes rows_stored (rows_vanish hb) h

end QED.FourLoop.LoopC.NumC.Solution
