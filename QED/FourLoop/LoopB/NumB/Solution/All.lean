/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Solution.Entries0
public import QED.FourLoop.LoopB.NumB.Solution.Entries1
public import QED.FourLoop.LoopB.NumB.Solution.Entries2
public import QED.FourLoop.LoopB.NumB.Solution.Entries3
public import QED.FourLoop.LoopB.NumB.Solution.Solve0
public import QED.FourLoop.LoopB.NumB.Solution.Solve1
public import QED.FourLoop.LoopB.NumB.Solution.Solve2
public import QED.FourLoop.LoopB.NumB.Solution.Solve3
public import QED.FourLoop.LoopB.NumB.Solution.Solve4
public import QED.FourLoop.LoopB.NumB.Solution.Solve5
public import QED.FourLoop.LoopB.NumB.Solution.Solve6
public import QED.FourLoop.LoopB.NumB.Solution.Limits0
public import QED.FourLoop.LoopB.NumB.Solution.Limits1
public import QED.FourLoop.LoopB.NumB.Solution.Limits2
public import QED.FourLoop.LoopB.NumB.Solution.MatrixOk
public import QED.FourLoop.LoopB.NumB.Solution.Unit
public import QED.FourLoop.LoopB.NumB.Solution.EquationsOk
public import QED.FourLoop.LoopB.NumB.Row.Names
public import QED.FourLoop.LoopB.LabelStored

/-!
# The equations of the system

* `Solution.solution_ok`: **the expressions solve all relations, and the matrix is invertible**;
* `System.rows`: the equations, with the numbers of their functions;
* `System.rows_stored`: they are rows of the stored system;
* `System.rows_ok`: **the stored equations of all functions hold at `d = 4`**, outside a finite set
  of values of `x`: the zeros of the denominators, of the determinant and of the factors of the
  equations.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

/-- The digits of all numbers fit. -/
theorem fits : sumFits S.B S.h S.k = true := by decide +kernel

/-- **All expressions pass their test.** -/
theorem entries : ∀ j < S.m, S.entryOk j = true := by
  refine Range.all ?_
  refine Range.append (b := 100) (GroupData.rangeAll_spec S.entries_ok0) ?_
  refine Range.append (b := 200) (GroupData.rangeAll_spec S.entries_ok1) ?_
  refine Range.append (b := 300) (GroupData.rangeAll_spec S.entries_ok2) ?_
  refine Range.append (b := 400) (GroupData.rangeAll_spec S.entries_ok3) ?_
  refine Range.append (b := 500) (GroupData.rangeAll_spec S.entries_ok4) ?_
  refine Range.append (b := 600) (GroupData.rangeAll_spec S.entries_ok5) ?_
  refine Range.append (b := 700) (GroupData.rangeAll_spec S.entries_ok6) ?_
  refine Range.append (b := 800) (GroupData.rangeAll_spec S.entries_ok7) ?_
  refine Range.append (b := 900) (GroupData.rangeAll_spec S.entries_ok8) ?_
  refine Range.append (b := 1000) (GroupData.rangeAll_spec S.entries_ok9) ?_
  refine Range.append (b := 1100) (GroupData.rangeAll_spec S.entries_ok10) ?_
  refine Range.append (b := 1200) (GroupData.rangeAll_spec S.entries_ok11) ?_
  refine Range.append (b := 1300) (GroupData.rangeAll_spec S.entries_ok12) ?_
  refine Range.append (b := 1400) (GroupData.rangeAll_spec S.entries_ok13) ?_
  refine Range.append (b := 1500) (GroupData.rangeAll_spec S.entries_ok14) ?_
  refine Range.append (b := 1600) (GroupData.rangeAll_spec S.entries_ok15) ?_
  refine Range.append (b := 1700) (GroupData.rangeAll_spec S.entries_ok16) ?_
  refine Range.append (b := 1800) (GroupData.rangeAll_spec S.entries_ok17) ?_
  refine Range.append (b := 1900) (GroupData.rangeAll_spec S.entries_ok18) ?_
  refine Range.append (b := 2000) (GroupData.rangeAll_spec S.entries_ok19) ?_
  refine Range.append (b := 2100) (GroupData.rangeAll_spec S.entries_ok20) ?_
  refine Range.append (b := 2200) (GroupData.rangeAll_spec S.entries_ok21) ?_
  refine Range.append (b := 2300) (GroupData.rangeAll_spec S.entries_ok22) ?_
  refine Range.append (b := 2400) (GroupData.rangeAll_spec S.entries_ok23) ?_
  refine Range.append (b := 2500) (GroupData.rangeAll_spec S.entries_ok24) ?_
  refine Range.append (b := 2600) (GroupData.rangeAll_spec S.entries_ok25) ?_
  refine Range.append (b := 2700) (GroupData.rangeAll_spec S.entries_ok26) ?_
  refine Range.append (b := 2800) (GroupData.rangeAll_spec S.entries_ok27) ?_
  refine Range.append (b := 2900) (GroupData.rangeAll_spec S.entries_ok28) ?_
  refine Range.append (b := 3000) (GroupData.rangeAll_spec S.entries_ok29) ?_
  refine Range.append (b := 3100) (GroupData.rangeAll_spec S.entries_ok30) ?_
  refine Range.append (b := 3101) (GroupData.rangeAll_spec S.entries_ok31) ?_
  exact GroupData.range_nil 3101

/-- **The expressions solve all relations.** -/
theorem relations_solved : ∀ i < S.m, (S.sysOf F.sel F.rel).Solves ((F.rel i).form (F.sel i)) := by
  refine Range.all ?_
  refine Range.append (b := 3067) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel0 ?_) ?_
  · refine Range.append (b := 161)
      (GroupData.range_solvesK fits entries G0.lam_ok G0.sums0) ?_
    refine Range.append (b := 322)
      (GroupData.range_solvesK fits entries G1.lam_ok G1.sums0) ?_
    refine Range.append (b := 484)
      (GroupData.range_solvesK fits entries G2.lam_ok G2.sums0) ?_
    refine Range.append (b := 645)
      (GroupData.range_solvesK fits entries G3.lam_ok G3.sums0) ?_
    refine Range.append (b := 807)
      (GroupData.range_solvesK fits entries G4.lam_ok G4.sums0) ?_
    refine Range.append (b := 968)
      (GroupData.range_solvesK fits entries G5.lam_ok G5.sums0) ?_
    refine Range.append (b := 1129)
      (GroupData.range_solvesK fits entries G6.lam_ok G6.sums0) ?_
    refine Range.append (b := 1291)
      (GroupData.range_solvesK fits entries G7.lam_ok G7.sums0) ?_
    refine Range.append (b := 1452)
      (GroupData.range_solvesK fits entries G8.lam_ok G8.sums0) ?_
    refine Range.append (b := 1614)
      (GroupData.range_solvesK fits entries G9.lam_ok G9.sums0) ?_
    refine Range.append (b := 1775)
      (GroupData.range_solvesK fits entries G10.lam_ok G10.sums0) ?_
    refine Range.append (b := 1937)
      (GroupData.range_solvesK fits entries G11.lam_ok G11.sums0) ?_
    refine Range.append (b := 2098)
      (GroupData.range_solvesK fits entries G12.lam_ok G12.sums0) ?_
    refine Range.append (b := 2259)
      (GroupData.range_solvesK fits entries G13.lam_ok G13.sums0) ?_
    refine Range.append (b := 2421)
      (GroupData.range_solvesK fits entries G14.lam_ok G14.sums0) ?_
    refine Range.append (b := 2582)
      (GroupData.range_solvesK fits entries G15.lam_ok G15.sums0) ?_
    refine Range.append (b := 2744)
      (GroupData.range_solvesK fits entries G16.lam_ok G16.sums0) ?_
    refine Range.append (b := 2905)
      (GroupData.range_solvesK fits entries G17.lam_ok G17.sums0) ?_
    refine Range.append (b := 3067)
      (GroupData.range_solvesK fits entries G18.lam_ok G18.sums0) ?_
    exact GroupData.range_nil 3067
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel1 ?_) ?_
  · refine Range.append (b := 3073)
      (GroupData.range_solvesK fits entries G19.lam_ok G19.sums0) ?_
    refine Range.append (b := 3076)
      (GroupData.range_solvesK fits entries G20.lam_ok G20.sums0) ?_
    refine Range.append (b := 3077)
      (GroupData.range_solvesK fits entries G21.lam_ok G21.sums0) ?_
    refine Range.append (b := 3079)
      (GroupData.range_solvesK fits entries G22.lam_ok G22.sums0) ?_
    refine Range.append (b := 3081)
      (GroupData.range_solvesK fits entries G23.lam_ok G23.sums0) ?_
    refine Range.append (b := 3083)
      (GroupData.range_solvesK fits entries G24.lam_ok G24.sums0) ?_
    refine Range.append (b := 3084)
      (GroupData.range_solvesK fits entries G25.lam_ok G25.sums0) ?_
    refine Range.append (b := 3087)
      (GroupData.range_solvesK fits entries G26.lam_ok G26.sums0) ?_
    refine Range.append (b := 3088)
      (GroupData.range_solvesK fits entries G27.lam_ok G27.sums0) ?_
    refine Range.append (b := 3089)
      (GroupData.range_solvesK fits entries G28.lam_ok G28.sums0) ?_
    refine Range.append (b := 3091)
      (GroupData.range_solvesK fits entries G29.lam_ok G29.sums0) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3099) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel2 ?_) ?_
  · refine Range.append (b := 3096)
      (GroupData.range_solvesK fits entries G30.lam_ok G30.sums0) ?_
    refine Range.append (b := 3099)
      (GroupData.range_solvesK fits entries G31.lam_ok G31.sums0) ?_
    exact GroupData.range_nil 3099
  refine Range.append (b := 3101) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => (S.sysOf F.sel F.rel).Solves ((F.rel i).form δ))
    F.sel3 ?_) ?_
  · refine Range.append (b := 3101)
      (GroupData.range_solvesK fits entries G32.lam_ok G32.sums0) ?_
    exact GroupData.range_nil 3101
  exact GroupData.range_nil 3101

/-- The rows of the matrix are those of the relations. -/
theorem matrix_rows : ∀ i < S.m, ∃ c n,
    S.rowOkK 9 31 c n (F.sel i) i (F.rel i) (F.r i) = true := by
  refine Range.all ?_
  refine Range.append (b := 3067) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ∃ c n, S.rowOkK 9 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel0 ?_) ?_
  · refine Range.append (b := 200)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok0 i h1 h2⟩) ?_
    refine Range.append (b := 400)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok1 i h1 h2⟩) ?_
    refine Range.append (b := 600)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok2 i h1 h2⟩) ?_
    refine Range.append (b := 800)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok3 i h1 h2⟩) ?_
    refine Range.append (b := 1000)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok4 i h1 h2⟩) ?_
    refine Range.append (b := 1200)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok5 i h1 h2⟩) ?_
    refine Range.append (b := 1400)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok6 i h1 h2⟩) ?_
    refine Range.append (b := 1600)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok7 i h1 h2⟩) ?_
    refine Range.append (b := 1800)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok8 i h1 h2⟩) ?_
    refine Range.append (b := 2000)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok9 i h1 h2⟩) ?_
    refine Range.append (b := 2200)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok10 i h1 h2⟩) ?_
    refine Range.append (b := 2400)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok11 i h1 h2⟩) ?_
    refine Range.append (b := 2600)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok12 i h1 h2⟩) ?_
    refine Range.append (b := 2800)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok13 i h1 h2⟩) ?_
    refine Range.append (b := 3000)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok14 i h1 h2⟩) ?_
    refine Range.append (b := 3067)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok15 i h1 h2⟩) ?_
    exact GroupData.range_nil 3067
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ∃ c n, S.rowOkK 9 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel1 ?_) ?_
  · refine Range.append (b := 3091)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok16 i h1 h2⟩) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3099) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ∃ c n, S.rowOkK 9 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel2 ?_) ?_
  · refine Range.append (b := 3099)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok17 i h1 h2⟩) ?_
    exact GroupData.range_nil 3099
  refine Range.append (b := 3101) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ∃ c n, S.rowOkK 9 31 c n δ i (F.rel i) (F.r i) = true)
    F.sel3 ?_) ?_
  · refine Range.append (b := 3101)
      (fun i h1 h2 => ⟨_, _, GroupData.rangeAll_spec F.rows_ok18 i h1 h2⟩) ?_
    exact GroupData.range_nil 3101
  exact GroupData.range_nil 3101

/-- **All conditions of the solution are true.** -/
theorem solution_ok : (S.sysOf F.sel F.rel).Ok :=
  GroupData.sysOf_ok fits entries relations_solved matrix_rows F.unit

variable {bad : Finset ℝ}

/-- **All relations tend to zero.** -/
theorem relations_vanish : ∀ i < S.m, ((F.rel i).form (F.sel i)).Vanishes bad
    fun d x c => System.value d x (T.back c) := by
  refine Range.all ?_
  refine Range.append (b := 3067) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad fun d x c =>
      System.value d x (T.back c))
    F.sel0 ?_) ?_
  · refine Range.append (b := 400)
      (F.limits0) ?_
    refine Range.append (b := 800)
      (F.limits1) ?_
    refine Range.append (b := 1200)
      (F.limits2) ?_
    refine Range.append (b := 1600)
      (F.limits3) ?_
    refine Range.append (b := 2000)
      (F.limits4) ?_
    refine Range.append (b := 2400)
      (F.limits5) ?_
    refine Range.append (b := 2800)
      (F.limits6) ?_
    refine Range.append (b := 3067)
      (F.limits7) ?_
    exact GroupData.range_nil 3067
  refine Range.append (b := 3091) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad fun d x c =>
      System.value d x (T.back c))
    F.sel1 ?_) ?_
  · refine Range.append (b := 3091)
      (F.limits8) ?_
    exact GroupData.range_nil 3091
  refine Range.append (b := 3099) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad fun d x c =>
      System.value d x (T.back c))
    F.sel2 ?_) ?_
  · refine Range.append (b := 3099)
      (F.limits9) ?_
    exact GroupData.range_nil 3099
  refine Range.append (b := 3101) (GroupData.range_sel (δ := A.col)
    (p := fun δ i => ((F.rel i).form δ).Vanishes bad fun d x c =>
      System.value d x (T.back c))
    F.sel3 ?_) ?_
  · refine Range.append (b := 3101)
      (F.limits10) ?_
    exact GroupData.range_nil 3101
  exact GroupData.range_nil 3101

/-- The columns of an equation. -/
theorem D.sel_eq (i : ℕ) (h : i < 155) : D.sel i = A.col := D.sel0 i (Nat.zero_le i) h

/-- **The equations pass their test.** -/
theorem equations_ok : ∀ i < 155, ∃ G c, S.lamOk G = true ∧
    S.derOkK G (D.sel i) c i (D.rel i) (E.eq i) = true := by
  intro i hi
  rw [D.sel_eq i hi]
  rcases Nat.lt_or_ge i 78 with h | h
  · exact ⟨H0, _, H0.lam_ok, GroupData.rangeAll_spec H0.ders0 i (Nat.zero_le i) h⟩
  · exact ⟨H1, _, H1.lam_ok, GroupData.rangeAll_spec H1.ders0 i h hi⟩

/-- **The points that are left out**: the zeros of the denominators, of the determinant, and of the
factors of the equations. -/
noncomputable def points : Finset ℝ := S.tablesBad F.sel F.rel E.eq 155

end QED.FourLoop.LoopB.NumB.Solution

namespace QED.FourLoop.LoopB.NumB.System

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.Passage

variable {bad : Finset ℝ}

/-- The equations, with the numbers of their functions. -/
noncomputable def rows : List (ℕ × Form) :=
  GroupData.equations Solution.E.eq (fun i => i) Solution.T.back 155

theorem rows_vanish (hb : Solution.points ⊆ bad) : RowsVanish bad value rows :=
  GroupData.equations_vanish Solution.solution_ok Solution.fits Solution.entries
    Solution.relations_vanish (fun i => i) Solution.equations_ok
    (fun i hi => by
      rw [Solution.D.sel_eq i hi]
      exact Solution.D.limits i (Nat.zero_le i) hi) hb

theorem rows_stored : withCols 1 Row.cs (storedOk K Row.N rows) = true := by
  decide +kernel

/-- **The stored equation holds at `d = 4`** for the functions of the list. -/
theorem rows_ok (hb : Solution.points ⊆ bad) (i : Fin Row.N)
    (h : (rows.any fun q => Nat.beq q.1 i) = true) :
    (rowForm (K + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad value :=
  stored_vanishes rows_stored (rows_vanish hb) h

end QED.FourLoop.LoopB.NumB.System
