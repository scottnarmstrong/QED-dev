/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineSum
public import QED.FourLoop.LoopD.Traces.Groups0
public import QED.FourLoop.LoopD.Traces.Groups1
public import QED.FourLoop.LoopD.Traces.Groups2

/-!
# The value of the group IV(d)

`bareAt_re_target`: the eighteen diagrams are the value of the target list.

This file was written by a program.
-/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table
open QED.FourLoop.LoopD.Traces.Groups

namespace QED.FourLoop.LoopD.Traces.Value

/-- The groups with their lists. -/
def pieces : List Piece := [
  piece0, piece1, piece2, piece3, piece4, piece5,
  piece6, piece7, piece8, piece9, piece10, piece11,
  piece12, piece13, piece14, piece15, piece16, piece17]

theorem pieces_ok : ∀ g ∈ pieces, g.Ok 8 :=
  List.forall_mem_cons.2 ⟨ok0,
    List.forall_mem_cons.2 ⟨ok1,
    List.forall_mem_cons.2 ⟨ok2,
    List.forall_mem_cons.2 ⟨ok3,
    List.forall_mem_cons.2 ⟨ok4,
    List.forall_mem_cons.2 ⟨ok5,
    List.forall_mem_cons.2 ⟨ok6,
    List.forall_mem_cons.2 ⟨ok7,
    List.forall_mem_cons.2 ⟨ok8,
    List.forall_mem_cons.2 ⟨ok9,
    List.forall_mem_cons.2 ⟨ok10,
    List.forall_mem_cons.2 ⟨ok11,
    List.forall_mem_cons.2 ⟨ok12,
    List.forall_mem_cons.2 ⟨ok13,
    List.forall_mem_cons.2 ⟨ok14,
    List.forall_mem_cons.2 ⟨ok15,
    List.forall_mem_cons.2 ⟨ok16,
    List.forall_mem_cons.2 ⟨ok17,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The groups contain the target. -/
theorem pairs_pieces : pieces.map Piece.pair = Target.target := rfl

/-- The lists of the runs. -/
def runs : Fin 3 → ℕ → Tabs
  | 0, 0 => Run0_0.lists
  | 0, 1 => Run0_1.lists
  | 0, 2 => Run0_2.lists
  | 0, 3 => Run0_3.lists
  | 0, 4 => Run0_4.lists
  | 0, 5 => Run0_5.lists
  | 1, 0 => Run1_0.lists
  | 1, 1 => Run1_1.lists
  | 1, 2 => Run1_2.lists
  | 1, 3 => Run1_3.lists
  | 1, 4 => Run1_4.lists
  | 1, 5 => Run1_5.lists
  | 1, 6 => Run1_6.lists
  | 2, 0 => Run2_0.lists
  | 2, 1 => Run2_1.lists
  | 2, 2 => Run2_2.lists
  | 2, 3 => Run2_3.lists
  | 2, 4 => Run2_4.lists
  | 2, 5 => Run2_5.lists
  | 2, 6 => Run2_6.lists
  | 2, 7 => Run2_7.lists
  | 2, 8 => Run2_8.lists
  | 2, 9 => Run2_9.lists
  | _, _ => .nil

theorem runs_ok : ∀ F, ∀ i < numD F, PartPass F (partWords F i) (TraceModel.tabs (runs F i))
  | 0, 0, _ => Run0_0.pass
  | 0, 1, _ => Run0_1.pass
  | 0, 2, _ => Run0_2.pass
  | 0, 3, _ => Run0_3.pass
  | 0, 4, _ => Run0_4.pass
  | 0, 5, _ => Run0_5.pass
  | 1, 0, _ => Run1_0.pass
  | 1, 1, _ => Run1_1.pass
  | 1, 2, _ => Run1_2.pass
  | 1, 3, _ => Run1_3.pass
  | 1, 4, _ => Run1_4.pass
  | 1, 5, _ => Run1_5.pass
  | 1, 6, _ => Run1_6.pass
  | 2, 0, _ => Run2_0.pass
  | 2, 1, _ => Run2_1.pass
  | 2, 2, _ => Run2_2.pass
  | 2, 3, _ => Run2_3.pass
  | 2, 4, _ => Run2_4.pass
  | 2, 5, _ => Run2_5.pass
  | 2, 6, _ => Run2_6.pass
  | 2, 7, _ => Run2_7.pass
  | 2, 8, _ => Run2_8.pass
  | 2, 9, _ => Run2_9.pass
  | 0, n + 6, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 6 n))
  | 1, n + 7, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 7 n))
  | 2, n + 10, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 10 n))

/-- The lists of the runs are the lists of the groups in another order. -/
theorem runs_pieces (F : Fin 3) :
    ((pieces.filter fun g => g.fam.val == F.val).flatMap fun g => TraceModel.tabs g.lists).Perm
      ((List.range (numD F)).flatMap fun i => TraceModel.tabs (runs F i)) := by
  fin_cases F
  · exact perm_transpose 5 [TraceModel.tabs Run0_0.lists, TraceModel.tabs Run0_1.lists, TraceModel.tabs Run0_2.lists, TraceModel.tabs Run0_3.lists, TraceModel.tabs Run0_4.lists, TraceModel.tabs Run0_5.lists] (by decide +kernel)
  · exact perm_transpose 6 [TraceModel.tabs Run1_0.lists, TraceModel.tabs Run1_1.lists, TraceModel.tabs Run1_2.lists, TraceModel.tabs Run1_3.lists, TraceModel.tabs Run1_4.lists, TraceModel.tabs Run1_5.lists, TraceModel.tabs Run1_6.lists] (by decide +kernel)
  · exact perm_transpose 7 [TraceModel.tabs Run2_0.lists, TraceModel.tabs Run2_1.lists, TraceModel.tabs Run2_2.lists, TraceModel.tabs Run2_3.lists, TraceModel.tabs Run2_4.lists, TraceModel.tabs Run2_5.lists, TraceModel.tabs Run2_6.lists, TraceModel.tabs Run2_7.lists, TraceModel.tabs Run2_8.lists, TraceModel.tabs Run2_9.lists] (by decide +kernel)

/-- **The value of the group IV(d)** is the value of the target, for every real `d` in the allowed
set, if the statement about the table of the open line holds. -/
theorem bareAt_re_target_of {d : ℝ} (hd : d ∈ QED.FourLoop.SetThree.Num.Dims) (hs : ∀ F, LineSum d F) :
    (bareAt d).re = factorD d *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget Target.target)).re := by
  rw [← pairs_pieces]
  exact bareAt_re_pieces pieces_ok runs_ok runs_pieces hd hs

/-- The products of the traces are the sum over the table of the open line. -/
theorem lineSum (d : ℝ) (F : Fin 3) : LineSum d F :=
  sum_line (MvPolynomial.C d) (dot_comm F) (dot_ext F) F

/-- **The value of the group IV(d)** is the value of the target, for every real `d` in the allowed
set. -/
theorem bareAt_re_target {d : ℝ} (hd : d ∈ QED.FourLoop.SetThree.Num.Dims) :
    (bareAt d).re = factorD d *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget Target.target)).re :=
  bareAt_re_target_of hd (lineSum d)

/-- The part `i` of the target. -/
def targetOf (i : ℕ) : List (ℕ × Tab) := (Target.target[i]?).toList

theorem target_split : (List.range 18).flatMap targetOf = Target.target := rfl

end QED.FourLoop.LoopD.Traces.Value

end

end
