/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.TableGroups
public import QED.FourLoop.LoopC.Traces.Place0
public import QED.FourLoop.LoopC.Traces.Place1
public import QED.FourLoop.LoopC.Traces.Place2
public import QED.FourLoop.LoopC.Traces.Place3
public import QED.FourLoop.LoopC.Traces.Place4
public import QED.FourLoop.LoopC.Traces.Place5
public import QED.FourLoop.LoopC.Traces.Place6
public import QED.FourLoop.LoopC.Traces.Place7
public import QED.FourLoop.LoopC.Traces.Groups1
public import QED.FourLoop.LoopC.Traces.Groups2

/-!
# The value of the group IV(c)

`bareU_re_target`: the combination of values of the group is the value of the target list.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopC.Traces.Value

/-- The groups with their lists. -/
def groups : List Group := [
  .five Target.goal0 (.cons Place0.g0 .nil) (.cons Place3.g0 .nil),
  .five Target.goal1 (.cons Place0.g1 .nil) (.cons Place3.g1 .nil),
  .five Target.goal2 (.cons Place0.g2 .nil) (.cons Place3.g2 .nil),
  .five Target.goal3 (.cons Place0.g3 .nil) (.cons Place3.g3 .nil),
  .five Target.goal4 (.cons Place0.g4 .nil) (.cons Place3.g4 .nil),
  .six Target.goal5 (.cons Place1.g5 .nil) (.cons Place5.g5 .nil)
    (.cons Place6.g5 .nil) (.cons Place7.g5 .nil),
  .six Target.goal6 (.cons Place1.g6 .nil) (.cons Place5.g6 .nil)
    (.cons Place6.g6 .nil) (.cons Place7.g6 .nil),
  .six Target.goal7 (.cons Place1.g7 .nil) (.cons Place5.g7 .nil)
    (.cons Place6.g7 .nil) (.cons Place7.g7 .nil),
  .seven Target.goal8 (.cons Place2.g8 .nil) (.cons Place4.g8 .nil),
  .seven Target.goal9 (.cons Place2.g9 .nil) (.cons Place4.g9 .nil),
  .seven Target.goal10 (.cons Place2.g10 .nil) (.cons Place4.g10 .nil)]

theorem groups_ok : ∀ g ∈ groups, g.Ok (ord 72041036939001855 8 10) 0 8 :=
  List.forall_mem_cons.2 ⟨five_ok Groups.sum0,
    List.forall_mem_cons.2 ⟨five_ok Groups.sum1,
    List.forall_mem_cons.2 ⟨five_ok Groups.sum2,
    List.forall_mem_cons.2 ⟨five_ok Groups.sum3,
    List.forall_mem_cons.2 ⟨five_ok Groups.sum4,
    List.forall_mem_cons.2 ⟨six_ok Groups.sum5,
    List.forall_mem_cons.2 ⟨six_ok Groups.sum6,
    List.forall_mem_cons.2 ⟨six_ok Groups.sum7,
    List.forall_mem_cons.2 ⟨seven_ok Groups.sum8,
    List.forall_mem_cons.2 ⟨seven_ok Groups.sum9,
    List.forall_mem_cons.2 ⟨seven_ok Groups.sum10,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The groups contain the target. -/
theorem pairs_groups : groups.map Group.pair = Target.target := rfl

/-- All lists of the traces. -/
def all (k : Fin 8) : List Tab := TraceModel.tabs (![
  Place0.lists, Place1.lists, Place2.lists, Place3.lists, Place4.lists, Place5.lists,
  Place6.lists, Place7.lists] k)

theorem all_ok (k : Fin 8) : PlacePass k (all k) := by
  fin_cases k
  · exact Place0.pass
  · exact Place1.pass
  · exact Place2.pass
  · exact Place3.pass
  · exact Place4.pass
  · exact Place5.pass
  · exact Place6.pass
  · exact Place7.pass

/-- The parts of the traces are the lists of the groups. -/
theorem parts_groups (k : Fin 8) :
    (groups.flatMap fun g => TraceModel.tabs (g.lists k)).Perm (all k) := by
  fin_cases k <;> exact List.Perm.of_eq rfl

/-- **The value of the group IV(c)** is the value of the target, for every real `d` between the
bounds of the group. -/
theorem bareU_re_target {d : ℝ} (hd : d ∈ QED.FourLoop.SetThree.Num.Dims) :
    (bareU d 1).re = factor * (8 : ℕ) / (2 * (d - 3)) *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget Target.target)).re :=
  bareU_re_groups (o := fun _ => ord 72041036939001855 8 10)
    (fun _ => ord_injOn (by decide +kernel)) groups_ok all_ok parts_groups hd

end QED.FourLoop.LoopC.Traces.Value

end

end
