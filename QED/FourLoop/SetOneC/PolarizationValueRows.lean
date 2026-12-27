/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueContour
public import QED.FourLoop.PowerCounting.PolarSetContact0
public import QED.FourLoop.PowerCounting.PolarSetContact1
public import QED.FourLoop.PowerCounting.PolarSetDouble
public import QED.GradedProof.VP2Classes

/-!
# The words of the dressed polarization and of the two-loop polarization

The three two-loop polarization graphs have the same main electron loop as the nine graphs of the
dressed polarization: the external photon `1` is attached before, between or after the two ends of
the inner photon. Here the layouts are recorded with the lines that carry the external momentum.
-/

@[expose] public section
open QED.WickModel QED.TwoLoop.Enumeration QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.OrderNine.Campaign.Source
open QED.PowerCounting.Polarization QED.PowerCounting.Polarization.Book
open QED.GradedProof.VP2 QED.GradedProof.SE2
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.DressedLoop.PolarizationValue

/-! ### The lines that carry the external momentum -/

/-- The multiples of the external momentum when the photon `1` follows the photon `0`. -/
def shift0 : Fin 4 → ℤ := ![-1, 0, 0, 0]
/-- The multiples of the external momentum when one end of the inner photon lies between. -/
def shift1 : Fin 4 → ℤ := ![-1, -1, 0, 0]
/-- The multiples of the external momentum when both ends of the inner photon lie between. -/
def shift2 : Fin 4 → ℤ := ![-1, -1, -1, 0]

theorem shift0_le : ∀ i, |shift0 i| ≤ 1 := by decide
theorem shift1_le : ∀ i, |shift1 i| ≤ 1 := by decide
theorem shift2_le : ∀ i, |shift2 i| ≤ 1 := by decide

/-! ### The two-loop graphs -/

/-- One inner photon and no counterterm. -/
def env_single : Env 1 1 0 0 := env_kin1

def single_0 : Word 1 1 :=
  [⟨some (.inl 0), ![0]⟩, ⟨some (.inl 1), ![0]⟩, ⟨some (send 0), ![1]⟩, ⟨some (take 0), ![0]⟩]
def single_1 : Word 1 1 :=
  [⟨some (.inl 0), ![0]⟩, ⟨some (send 0), ![1]⟩, ⟨some (.inl 1), ![1]⟩, ⟨some (take 0), ![0]⟩]
def single_2 : Word 1 1 :=
  [⟨some (.inl 0), ![0]⟩, ⟨some (send 0), ![1]⟩, ⟨some (take 0), ![0]⟩, ⟨some (.inl 1), ![0]⟩]

def pathVA : Layout repVA 1 0 0 4 where
  v := Sum.elim ![fvK k_gggg 0, fvK k_gggg 3, fvK k_gggg 2, fvK k_gggg 1] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![psK k_gggg 0 0, psK k_gggg 1 0]
    (Sum.elim ![psK k_gggg 3 0] ![psK k_gggg 2 0])
  e := Sum.elim ![⟨fvK k_gggg 0, by decide +kernel⟩, ⟨fvK k_gggg 3, by decide +kernel⟩,
    ⟨fvK k_gggg 2, by decide +kernel⟩, ⟨fvK k_gggg 1, by decide +kernel⟩] (fun j => j.1.elim0)
  p := ![⟨psK k_gggg 2 0, by decide +kernel⟩]
  rev := ![true]

theorem validVA : Valid env_single single_2 pathVA 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersVA : Enters pathVA shift2 := by
  unfold Enters
  decide +kernel

def pathVB : Layout repVB 1 0 0 4 where
  v := Sum.elim ![fvK k_gggg 0, fvK k_gggg 3, fvK k_gggg 2, fvK k_gggg 1] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![psK k_gggg 0 0, psK k_gggg 2 0]
    (Sum.elim ![psK k_gggg 3 0] ![psK k_gggg 1 0])
  e := Sum.elim ![⟨fvK k_gggg 0, by decide +kernel⟩, ⟨fvK k_gggg 3, by decide +kernel⟩,
    ⟨fvK k_gggg 2, by decide +kernel⟩, ⟨fvK k_gggg 1, by decide +kernel⟩] (fun j => j.1.elim0)
  p := ![⟨psK k_gggg 1 0, by decide +kernel⟩]
  rev := ![true]

theorem validVB : Valid env_single single_1 pathVB 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersVB : Enters pathVB shift1 := by
  unfold Enters
  decide +kernel

def pathVC : Layout repVC 1 0 0 4 where
  v := Sum.elim ![fvK k_gggg 0, fvK k_gggg 3, fvK k_gggg 2, fvK k_gggg 1] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![psK k_gggg 0 0, psK k_gggg 3 0]
    (Sum.elim ![psK k_gggg 2 0] ![psK k_gggg 1 0])
  e := Sum.elim ![⟨fvK k_gggg 0, by decide +kernel⟩, ⟨fvK k_gggg 3, by decide +kernel⟩,
    ⟨fvK k_gggg 2, by decide +kernel⟩, ⟨fvK k_gggg 1, by decide +kernel⟩] (fun j => j.1.elim0)
  p := ![⟨psK k_gggg 1 0, by decide +kernel⟩]
  rev := ![true]

theorem validVC : Valid env_single single_0 pathVC 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersVC : Enters pathVC shift0 := by
  unfold Enters
  decide +kernel

/-! ### The dressed graphs -/

theorem gradeP013 : ∀ i, itemP013.grad i = 0 := by decide +kernel

theorem validP013 : Valid env_contact0 mark_contact0_0 pathP013 itemP013.grad := by
  constructor
  all_goals first
    | exact gradeP013
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP013 : Enters pathP013 shift0 := by
  unfold Enters
  decide +kernel

theorem gradeP027 : ∀ i, itemP027.grad i = 0 := by decide +kernel

theorem validP027 : Valid env_contact0 mark_contact0_1 pathP027 itemP027.grad := by
  constructor
  all_goals first
    | exact gradeP027
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP027 : Enters pathP027 shift1 := by
  unfold Enters
  decide +kernel

theorem gradeP028 : ∀ i, itemP028.grad i = 0 := by decide +kernel

theorem validP028 : Valid env_contact0 mark_contact0_2 pathP028 itemP028.grad := by
  constructor
  all_goals first
    | exact gradeP028
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP028 : Enters pathP028 shift2 := by
  unfold Enters
  decide +kernel

theorem gradeP015 : ∀ i, itemP015.grad i = 0 := by decide +kernel

theorem validP015 : Valid env_contact1 mark_contact1_0 pathP015 itemP015.grad := by
  constructor
  all_goals first
    | exact gradeP015
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP015 : Enters pathP015 shift0 := by
  unfold Enters
  decide +kernel

theorem gradeP032 : ∀ i, itemP032.grad i = 0 := by decide +kernel

theorem validP032 : Valid env_contact1 mark_contact1_1 pathP032 itemP032.grad := by
  constructor
  all_goals first
    | exact gradeP032
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP032 : Enters pathP032 shift1 := by
  unfold Enters
  decide +kernel

theorem gradeP033 : ∀ i, itemP033.grad i = 0 := by decide +kernel

theorem validP033 : Valid env_contact1 mark_contact1_2 pathP033 itemP033.grad := by
  constructor
  all_goals first
    | exact gradeP033
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP033 : Enters pathP033 shift2 := by
  unfold Enters
  decide +kernel

theorem gradeP043 : ∀ i, itemP043.grad i = 0 := by decide +kernel

theorem validP043 : Valid env_double mark_double_0 pathP043 itemP043.grad := by
  constructor
  all_goals first
    | exact gradeP043
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP043 : Enters pathP043 shift0 := by
  unfold Enters
  decide +kernel

theorem gradeP054 : ∀ i, itemP054.grad i = 0 := by decide +kernel

theorem validP054 : Valid env_double mark_double_1 pathP054 itemP054.grad := by
  constructor
  all_goals first
    | exact gradeP054
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP054 : Enters pathP054 shift1 := by
  unfold Enters
  decide +kernel

theorem gradeP059 : ∀ i, itemP059.grad i = 0 := by decide +kernel

theorem validP059 : Valid env_double mark_double_2 pathP059 itemP059.grad := by
  constructor
  all_goals first
    | exact gradeP059
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

theorem entersP059 : Enters pathP059 shift2 := by
  unfold Enters
  decide +kernel

end QED.FourLoop.DressedLoop.PolarizationValue
end
