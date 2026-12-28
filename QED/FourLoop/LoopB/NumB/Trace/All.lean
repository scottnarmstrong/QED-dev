/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableGroups
public import QED.FourLoop.SetFour.TraceOrder
public import QED.FourLoop.LoopB.NumB.Trace.Passes
public import QED.FourLoop.LoopB.NumB.Trace.Group.G1
public import QED.FourLoop.LoopB.NumB.Trace.Group.G2
public import QED.FourLoop.LoopB.NumB.Trace.Group.G3

/-!
# The value of the group IV(b)

`bareAt_re_target`: the combination of values of the group is the value of the target list. This
file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopB.NumB.Trace

/-- The groups with their lists. -/
def groups : List Group := [
  .three goal0 two0_1, .three goal1 two1_1, .three goal2 two2_1, .three goal3 two3_1,
  .three goal4 two4_1, .three goal5 two5_1, .three goal6 two6_1, .three goal7 two7_1,
  .three goal8 two8_1, .three goal9 two9_1, .three goal10 two10_1, .three goal11 two11_1,
  .three goal12 two12_1, .three goal13 two13_1, .four goal14 two14_0 two14_2 one14,
  .four goal15 two15_0 two15_2 one15, .four goal16 two16_0 two16_2 one16,
  .four goal17 two17_0 two17_2 one17, .four goal18 two18_0 two18_2 one18,
  .four goal19 two19_0 two19_2 one19, .four goal20 two20_0 two20_2 one20,
  .four goal21 two21_0 two21_2 one21, .four goal22 two22_0 two22_2 one22,
  .four goal23 two23_0 two23_2 one23, .four goal24 two24_0 two24_2 one24,
  .four goal25 two25_0 two25_2 one25, .four goal26 two26_0 two26_2 one26]

theorem groups_ok : ∀ g ∈ groups, g.Ok (labOrder g.fam) 4 2 :=
  List.forall_mem_cons.2 ⟨three_ok sum0,
    List.forall_mem_cons.2 ⟨three_ok sum1,
    List.forall_mem_cons.2 ⟨three_ok sum2,
    List.forall_mem_cons.2 ⟨three_ok sum3,
    List.forall_mem_cons.2 ⟨three_ok sum4,
    List.forall_mem_cons.2 ⟨three_ok sum5,
    List.forall_mem_cons.2 ⟨three_ok sum6,
    List.forall_mem_cons.2 ⟨three_ok sum7,
    List.forall_mem_cons.2 ⟨three_ok sum8,
    List.forall_mem_cons.2 ⟨three_ok sum9,
    List.forall_mem_cons.2 ⟨three_ok sum10,
    List.forall_mem_cons.2 ⟨three_ok sum11,
    List.forall_mem_cons.2 ⟨three_ok sum12,
    List.forall_mem_cons.2 ⟨three_ok sum13,
    List.forall_mem_cons.2 ⟨four_ok sum14,
    List.forall_mem_cons.2 ⟨four_ok sum15,
    List.forall_mem_cons.2 ⟨four_ok sum16,
    List.forall_mem_cons.2 ⟨four_ok sum17,
    List.forall_mem_cons.2 ⟨four_ok sum18,
    List.forall_mem_cons.2 ⟨four_ok sum19,
    List.forall_mem_cons.2 ⟨four_ok sum20,
    List.forall_mem_cons.2 ⟨four_ok sum21,
    List.forall_mem_cons.2 ⟨four_ok sum22,
    List.forall_mem_cons.2 ⟨four_ok sum23,
    List.forall_mem_cons.2 ⟨four_ok sum24,
    List.forall_mem_cons.2 ⟨four_ok sum25,
    List.forall_mem_cons.2 ⟨four_ok sum26,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The groups contain the target. -/
theorem pairs_groups : groups.map Group.pair = target := rfl

/-- The parts of the passes are the lists of the groups. -/
theorem parts_groups (E : Fin 3) : (groups.flatMap fun g => tabs (g.two E)).Perm
    ((passes E).flatMap fun P => tabs P.lists) := by
  fin_cases E
  · exact perm_transpose 13 ((passes 0).map fun P => tabs P.lists) <|
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact perm_transpose 14 ((passes 1).map fun P => tabs P.lists) <|
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact perm_transpose 13 ((passes 2).map fun P => tabs P.lists) <|
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem parts_one : (groups.flatMap fun g => tabs g.one).Perm (tabs One.lists) :=
  List.Perm.of_eq rfl

/-- **The value of the group IV(b)** is the value of the target, for every real `d` except `3`. -/
theorem bareAt_re_target {d : ℝ} (hd : d ≠ 3) :
    (QED.FourLoop.LoopB.Link.bareAt d 1).re = QED.FourLoop.LoopB.Link.factor / (d - 3) *
      (QED.Algebra.RowCert.sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget target)).re :=
  bareAt_re_groups labOrder_injOn groups_ok passes_ok cover one_ok parts_groups parts_one hd

end QED.FourLoop.LoopB.NumB.Trace

end

end
