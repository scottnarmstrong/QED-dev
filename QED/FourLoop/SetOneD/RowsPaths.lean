/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueContour
public import QED.FourLoop.SetOneC.PolarizationValueLongitudinal
public import QED.FourLoop.SetOneC.PolarizationValueRows
public import QED.FourLoop.PowerCounting.PolarSetBare0
public import QED.FourLoop.PowerCounting.PolarSetBare1
public import QED.FourLoop.PowerCounting.PolarSetBare2
public import QED.FourLoop.PowerCounting.PolarSetKin
public import QED.FourLoop.PowerCounting.PolarSetOne

/-!
# The external momentum in the graphs with a single closed electron loop

The external momentum `-k` runs along the lines from the vertex of the photon `0` to the vertex of
the photon `1`. Here the layouts of the graphs are checked together with this choice.
-/

@[expose] public section
open QED.WickModel QED.TwoLoop.Enumeration QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.OrderNine.Campaign.Source
open QED.PowerCounting.Polarization QED.PowerCounting.Polarization.Book
open QED.GradedProof.VP2 QED.GradedProof.SE2
open QED.FourLoop.DressedLoop.PolarizationValue
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.QuenchedLoop.Rows

/-- The lines before the vertex number `p` of the loop carry the external momentum `-k`. -/
def before {l : ℕ} (p : ℕ) (i : Fin l) : ℤ := if i.val < p then -1 else 0

theorem before_le {l : ℕ} (p : ℕ) (i : Fin l) : |before p i| ≤ 1 := by
  unfold before
  split <;> simp

/-! ### The graphs without counterterm -/

theorem validP044 : Valid env_bare1 mark_bare1_0 pathP044 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP044 : Enters pathP044 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP045 : Valid env_bare2 mark_bare2_0 pathP045 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP045 : Enters pathP045 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP046 : Valid env_bare0 mark_bare0_0 pathP046 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP046 : Enters pathP046 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP047 : Valid env_bare0 mark_bare0_2 pathP047 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP047 : Enters pathP047 (before 3) := by
  unfold Enters
  decide +kernel

theorem validP048 : Valid env_bare0 mark_bare0_4 pathP048 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP048 : Enters pathP048 (before 5) := by
  unfold Enters
  decide +kernel

theorem validP049 : Valid env_bare0 mark_bare0_3 pathP049 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP049 : Enters pathP049 (before 4) := by
  unfold Enters
  decide +kernel

theorem validP050 : Valid env_bare0 mark_bare0_1 pathP050 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP050 : Enters pathP050 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP051 : Valid env_bare1 mark_bare1_4 pathP051 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP051 : Enters pathP051 (before 5) := by
  unfold Enters
  decide +kernel

theorem validP052 : Valid env_bare1 mark_bare1_3 pathP052 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP052 : Enters pathP052 (before 4) := by
  unfold Enters
  decide +kernel

theorem validP053 : Valid env_bare2 mark_bare2_1 pathP053 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP053 : Enters pathP053 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP055 : Valid env_bare1 mark_bare1_1 pathP055 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP055 : Enters pathP055 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP056 : Valid env_bare2 mark_bare2_3 pathP056 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP056 : Enters pathP056 (before 4) := by
  unfold Enters
  decide +kernel

theorem validP057 : Valid env_bare2 mark_bare2_4 pathP057 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP057 : Enters pathP057 (before 5) := by
  unfold Enters
  decide +kernel

theorem validP058 : Valid env_bare2 mark_bare2_2 pathP058 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP058 : Enters pathP058 (before 3) := by
  unfold Enters
  decide +kernel

theorem validP060 : Valid env_bare1 mark_bare1_2 pathP060 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP060 : Enters pathP060 (before 3) := by
  unfold Enters
  decide +kernel

/-! ### The two-loop graphs with one `fermionCt` -/

theorem validP014 : Valid env_single mark_kin2_0 pathP014 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP014 : Enters pathP014 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP016 : Valid env_single mark_kin3_0 pathP016 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP016 : Enters pathP016 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP018 : Valid env_single mark_kin1_0 pathP018 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP018 : Enters pathP018 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP020 : Valid env_single mark_kin3_2 pathP020 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP020 : Enters pathP020 (before 3) := by
  unfold Enters
  decide +kernel

theorem validP021 : Valid env_single mark_kin3_3 pathP021 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP021 : Enters pathP021 (before 4) := by
  unfold Enters
  decide +kernel

theorem validP024 : Valid env_single mark_kin3_1 pathP024 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP024 : Enters pathP024 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP026 : Valid env_single mark_kin2_1 pathP026 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP026 : Enters pathP026 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP029 : Valid env_single mark_kin2_3 pathP029 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP029 : Enters pathP029 (before 4) := by
  unfold Enters
  decide +kernel

theorem validP030 : Valid env_single mark_kin2_2 pathP030 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP030 : Enters pathP030 (before 3) := by
  unfold Enters
  decide +kernel

theorem validP034 : Valid env_single mark_kin1_1 pathP034 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP034 : Enters pathP034 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP035 : Valid env_single mark_kin1_2 pathP035 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP035 : Enters pathP035 (before 3) := by
  unfold Enters
  decide +kernel

theorem validP036 : Valid env_single mark_kin1_3 pathP036 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP036 : Enters pathP036 (before 4) := by
  unfold Enters
  decide +kernel

/-! ### The one-loop graph with two `fermionCt` -/

theorem validP001 : Valid loopEnv mark_one_0 pathP001 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP001 : Enters pathP001 (before 1) := by
  unfold Enters
  decide +kernel

theorem validP003 : Valid loopEnv mark_one_1 pathP003 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP003 : Enters pathP003 (before 2) := by
  unfold Enters
  decide +kernel

theorem validP004 : Valid loopEnv mark_one_2 pathP004 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP004 : Enters pathP004 (before 3) := by
  unfold Enters
  decide +kernel

/-! ### The two-loop graphs -/

theorem entersAtVA : Enters pathVA (before 3) := by
  unfold Enters
  decide +kernel

theorem entersAtVB : Enters pathVB (before 2) := by
  unfold Enters
  decide +kernel

theorem entersAtVC : Enters pathVC (before 1) := by
  unfold Enters
  decide +kernel

/-! ### The one-loop graph with no or one `fermionCt` -/

theorem entersLoop : Enters loopPath (before 1) := by
  unfold Enters
  decide +kernel

/-- One `fermionCt` after the photon `1`. -/
def line_after : Word 0 0 :=
  [⟨some (.inl 0), ![]⟩, ⟨some (.inl 1), ![]⟩, ⟨none, ![]⟩]

def pathP002 : Layout graphP002 0 0 0 3 where
  v := Sum.elim ![fv kP002 0, fv kP002 1, fv kP002 2] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![pg kP002 0, pg kP002 1] (Sum.elim ![] ![])
  e := Sum.elim ![⟨fv kP002 0, by decide +kernel⟩, ⟨fv kP002 1, by decide +kernel⟩,
    ⟨fv kP002 2, by decide +kernel⟩] (fun j => j.1.elim0)
  p := ![]
  rev := ![]

theorem validP002 : Valid loopEnv line_after pathP002 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP002 : Enters pathP002 (before 1) := by
  unfold Enters
  decide +kernel

/-- One `fermionCt` before the photon `1`. -/
def line_before : Word 0 0 :=
  [⟨some (.inl 0), ![]⟩, ⟨none, ![]⟩, ⟨some (.inl 1), ![]⟩]

def pathP006 : Layout graphP006 0 0 0 3 where
  v := Sum.elim ![fv kP006 0, fv kP006 1, fv kP006 2] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![pg kP006 0, pg kP006 2] (Sum.elim ![] ![])
  e := Sum.elim ![⟨fv kP006 0, by decide +kernel⟩, ⟨fv kP006 1, by decide +kernel⟩,
    ⟨fv kP006 2, by decide +kernel⟩] (fun j => j.1.elim0)
  p := ![]
  rev := ![]

theorem validP006 : Valid loopEnv line_before pathP006 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP006 : Enters pathP006 (before 2) := by
  unfold Enters
  decide +kernel

end QED.FourLoop.QuenchedLoop.Rows
end
