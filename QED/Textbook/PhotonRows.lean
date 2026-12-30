/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonSchedule
public import QED.GradedProof.LeptonFamilies.PhotonZero
public import QED.FourLoop.SetOneD.RowsPaths

@[expose] public section

open Filter Topology MeasureTheory Complex
open QED.WickModel QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.FourLoop.DressedLoop.PolarizationValue
open QED.FourLoop.QuenchedLoop.Rows
open QED.LeptonFamilies
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {t G d s : ℕ} {P : Params} {D : Ct} {B : Env t G d s}

/-- A placed graph together with a verified routing of the external photon momentum. -/
def PlacedAt (B : Env t G d s) (r : Input) (w : Word t G) : Prop :=
  Placed B r w ∧ ∃ X : Layout r.2.rep G d s w.length,
    Valid B w X r.2.grad ∧ Enters X (before (probePosition w))

private theorem row_axis_limit (hP : Regulated P) (hD : Uniform (flavors P) D 3)
    {r : Input} {w : Word t G} (h : PlacedAt B r w) (z : ℝ) :
    Integrable (contourTotal P D B w z) ∧
    Tendsto (fun ε => Table.value {P with ε} (flavors P) D ![] ![] ![z • dir, -(z • dir)]
      ![] ![] ![2,2] r.2) (𝓝[>] 0)
      (𝓝 ((((-1:ℤ)^(s+1) : ℤ) : ℂ) * zeta^(t+1) *
        ((((2 * Real.pi)^(4*(t+1)) : ℝ) : ℂ)⁻¹ *
          ∫ x, contourTotal P D B w z x))) := by
  obtain ⟨⟨⟨hn, hsign, _, _⟩, hl⟩, X, hv, he⟩ := h
  have hs := sufficient (flavors P) D hD r.2.irreducible (.inr (by rw [r.2.degree]; decide))
  have hlim := graph_limit hP (.of_one r.2.irreducible (by decide)) hs (r.2.counted.trans hn)
    hl hv (before_le (probePosition w)) he (k := z • dir) (by simpa [dir_zero] using hP.hm)
    (fun _ => 2)
  rw [funext (contourTotal_eq B hl z)] at hlim
  refine ⟨hlim.1, ?_⟩
  have ht := hlim.2.const_mul (r.2.sign : ℂ)
  rw [hsign, ← mul_assoc] at ht
  refine ht.congr fun ε => ?_
  unfold Table.value
  rw [hsign]
  congr 2 <;> first
    | exact Subsingleton.elim _ _
    | funext i; fin_cases i <;> rfl

private theorem group_axis_limit (hP : Regulated P) (hD : Uniform (flavors P) D 3)
    {R : List Input} {A : Words t G} (hs : List.Forall₂ (PlacedAt B) R A) (z : ℝ) :
    Integrable (contourGroup P D B A z) ∧
      Tendsto (fun ε => (R.map fun r => Table.value {P with ε} (flavors P) D
        ![] ![] ![z • dir, -(z • dir)] ![] ![] ![2,2] r.2).sum) (𝓝[>] 0)
        (𝓝 ((((-1:ℤ)^(s+1) : ℤ) : ℂ) * zeta^(t+1) *
          ((((2 * Real.pi)^(4*(t+1)) : ℝ) : ℂ)⁻¹ *
          ∫ x, contourGroup P D B A z x))) := by
  induction hs with
  | nil =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [contourGroup]
  | @cons r w R A h _ ih =>
    obtain ⟨hi, ht⟩ := row_axis_limit hP hD h z
    have he : contourGroup P D B (w :: A) z =
        fun x => contourTotal P D B w z x + contourGroup P D B A z x := by
      funext x
      simp [contourGroup]
    rw [he]
    refine ⟨hi.add ih.1, ?_⟩
    simp only [List.map_cons, List.sum_cons, integral_add hi ih.1, mul_add]
    exact ht.add ih.2

private theorem group_axis_zero (hP : Regulated P) (hD : Uniform (flavors P) D 3)
    {R : List Input} {A : Words t G} {L : List (Words t G)} (hs : List.Forall₂ (PlacedAt B) R A)
    (hL : Schedule A L) (hu : ∀ U ∈ L, ∀ w ∈ U, unmarked w) {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε => (R.map fun r => Table.value {P with ε} (flavors P) D
      ![] ![] ![z • dir, -(z • dir)] ![] ![] ![2,2] r.2).sum) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hi, ht⟩ := group_axis_limit hP hD hs z
  rwa [contour_group_zero hP B hL hu hz hi, mul_zero, mul_zero] at ht

private theorem placed_at_one :
    List.Forall₂ (PlacedAt env_one) rows_one (cuts loop_one) := by
  rw [children_one]
  refine .cons ⟨⟨routedP001, by decide +kernel⟩, pathP001,
    by rw [show itemP001.grad = 0 from funext (by decide +kernel)]; exact validP001,
    entersP001⟩ ?_
  refine .cons ⟨⟨routedP003, by decide +kernel⟩, pathP003,
    by rw [show itemP003.grad = 0 from funext (by decide +kernel)]; exact validP003,
    entersP003⟩ ?_
  refine .cons ⟨⟨routedP004, by decide +kernel⟩, pathP004,
    by rw [show itemP004.grad = 0 from funext (by decide +kernel)]; exact validP004,
    entersP004⟩ ?_
  exact .nil

private theorem placed_at_kin :
    List.Forall₂ (PlacedAt env_kin1) rows_kin
      (cuts loop_kin1 ++ cuts loop_kin2 ++ cuts loop_kin3) := by
  rw [children_kin1,children_kin2,children_kin3]
  refine .cons ⟨⟨routedP018, by decide +kernel⟩, pathP018,
    by rw [show itemP018.grad = 0 from funext (by decide +kernel)]; exact validP018,
    entersP018⟩ ?_
  refine .cons ⟨⟨routedP034, by decide +kernel⟩, pathP034,
    by rw [show itemP034.grad = 0 from funext (by decide +kernel)]; exact validP034,
    entersP034⟩ ?_
  refine .cons ⟨⟨routedP035, by decide +kernel⟩, pathP035,
    by rw [show itemP035.grad = 0 from funext (by decide +kernel)]; exact validP035,
    entersP035⟩ ?_
  refine .cons ⟨⟨routedP036, by decide +kernel⟩, pathP036,
    by rw [show itemP036.grad = 0 from funext (by decide +kernel)]; exact validP036,
    entersP036⟩ ?_
  refine .cons ⟨⟨routedP014, by decide +kernel⟩, pathP014,
    by rw [show itemP014.grad = 0 from funext (by decide +kernel)]; exact validP014,
    entersP014⟩ ?_
  refine .cons ⟨⟨routedP026, by decide +kernel⟩, pathP026,
    by rw [show itemP026.grad = 0 from funext (by decide +kernel)]; exact validP026,
    entersP026⟩ ?_
  refine .cons ⟨⟨routedP030, by decide +kernel⟩, pathP030,
    by rw [show itemP030.grad = 0 from funext (by decide +kernel)]; exact validP030,
    entersP030⟩ ?_
  refine .cons ⟨⟨routedP029, by decide +kernel⟩, pathP029,
    by rw [show itemP029.grad = 0 from funext (by decide +kernel)]; exact validP029,
    entersP029⟩ ?_
  refine .cons ⟨⟨routedP016, by decide +kernel⟩, pathP016,
    by rw [show itemP016.grad = 0 from funext (by decide +kernel)]; exact validP016,
    entersP016⟩ ?_
  refine .cons ⟨⟨routedP024, by decide +kernel⟩, pathP024,
    by rw [show itemP024.grad = 0 from funext (by decide +kernel)]; exact validP024,
    entersP024⟩ ?_
  refine .cons ⟨⟨routedP020, by decide +kernel⟩, pathP020,
    by rw [show itemP020.grad = 0 from funext (by decide +kernel)]; exact validP020,
    entersP020⟩ ?_
  refine .cons ⟨⟨routedP021, by decide +kernel⟩, pathP021,
    by rw [show itemP021.grad = 0 from funext (by decide +kernel)]; exact validP021,
    entersP021⟩ ?_
  exact .nil

private theorem placed_at_contact0 :
    List.Forall₂ (PlacedAt env_contact0) rows_contact0 (cuts loop_contact0) := by
  rw [children_contact0]
  refine .cons ⟨⟨routedP013, by decide +kernel⟩, pathP013,
    validP013,
    entersP013⟩ ?_
  refine .cons ⟨⟨routedP027, by decide +kernel⟩, pathP027,
    validP027,
    entersP027⟩ ?_
  refine .cons ⟨⟨routedP028, by decide +kernel⟩, pathP028,
    validP028,
    entersP028⟩ ?_
  exact .nil

private theorem placed_at_contact1 :
    List.Forall₂ (PlacedAt env_contact1) rows_contact1 (cuts loop_contact1) := by
  rw [children_contact1]
  refine .cons ⟨⟨routedP015, by decide +kernel⟩, pathP015,
    validP015,
    entersP015⟩ ?_
  refine .cons ⟨⟨routedP032, by decide +kernel⟩, pathP032,
    validP032,
    entersP032⟩ ?_
  refine .cons ⟨⟨routedP033, by decide +kernel⟩, pathP033,
    validP033,
    entersP033⟩ ?_
  exact .nil

private theorem placed_at_double :
    List.Forall₂ (PlacedAt env_double) rows_double (cuts loop_double) := by
  rw [children_double]
  refine .cons ⟨⟨routedP043, by decide +kernel⟩, pathP043,
    validP043,
    entersP043⟩ ?_
  refine .cons ⟨⟨routedP054, by decide +kernel⟩, pathP054,
    validP054,
    entersP054⟩ ?_
  refine .cons ⟨⟨routedP059, by decide +kernel⟩, pathP059,
    validP059,
    entersP059⟩ ?_
  exact .nil

private theorem placed_at_bare0 :
    List.Forall₂ (PlacedAt env_bare0) rows_bare0 (cuts loop_bare0) := by
  rw [children_bare0]
  refine .cons ⟨⟨routedP046, by decide +kernel⟩, pathP046,
    by rw [show itemP046.grad = 0 from funext (by decide +kernel)]; exact validP046,
    entersP046⟩ ?_
  refine .cons ⟨⟨routedP050, by decide +kernel⟩, pathP050,
    by rw [show itemP050.grad = 0 from funext (by decide +kernel)]; exact validP050,
    entersP050⟩ ?_
  refine .cons ⟨⟨routedP047, by decide +kernel⟩, pathP047,
    by rw [show itemP047.grad = 0 from funext (by decide +kernel)]; exact validP047,
    entersP047⟩ ?_
  refine .cons ⟨⟨routedP049, by decide +kernel⟩, pathP049,
    by rw [show itemP049.grad = 0 from funext (by decide +kernel)]; exact validP049,
    entersP049⟩ ?_
  refine .cons ⟨⟨routedP048, by decide +kernel⟩, pathP048,
    by rw [show itemP048.grad = 0 from funext (by decide +kernel)]; exact validP048,
    entersP048⟩ ?_
  exact .nil

private theorem placed_at_bare1 :
    List.Forall₂ (PlacedAt env_bare1) rows_bare1 (cuts loop_bare1) := by
  rw [children_bare1]
  refine .cons ⟨⟨routedP044, by decide +kernel⟩, pathP044,
    by rw [show itemP044.grad = 0 from funext (by decide +kernel)]; exact validP044,
    entersP044⟩ ?_
  refine .cons ⟨⟨routedP055, by decide +kernel⟩, pathP055,
    by rw [show itemP055.grad = 0 from funext (by decide +kernel)]; exact validP055,
    entersP055⟩ ?_
  refine .cons ⟨⟨routedP060, by decide +kernel⟩, pathP060,
    by rw [show itemP060.grad = 0 from funext (by decide +kernel)]; exact validP060,
    entersP060⟩ ?_
  refine .cons ⟨⟨routedP052, by decide +kernel⟩, pathP052,
    by rw [show itemP052.grad = 0 from funext (by decide +kernel)]; exact validP052,
    entersP052⟩ ?_
  refine .cons ⟨⟨routedP051, by decide +kernel⟩, pathP051,
    by rw [show itemP051.grad = 0 from funext (by decide +kernel)]; exact validP051,
    entersP051⟩ ?_
  exact .nil

private theorem placed_at_bare2 :
    List.Forall₂ (PlacedAt env_bare2) rows_bare2 (cuts loop_bare2) := by
  rw [children_bare2]
  refine .cons ⟨⟨routedP045, by decide +kernel⟩, pathP045,
    by rw [show itemP045.grad = 0 from funext (by decide +kernel)]; exact validP045,
    entersP045⟩ ?_
  refine .cons ⟨⟨routedP053, by decide +kernel⟩, pathP053,
    by rw [show itemP053.grad = 0 from funext (by decide +kernel)]; exact validP053,
    entersP053⟩ ?_
  refine .cons ⟨⟨routedP058, by decide +kernel⟩, pathP058,
    by rw [show itemP058.grad = 0 from funext (by decide +kernel)]; exact validP058,
    entersP058⟩ ?_
  refine .cons ⟨⟨routedP056, by decide +kernel⟩, pathP056,
    by rw [show itemP056.grad = 0 from funext (by decide +kernel)]; exact validP056,
    entersP056⟩ ?_
  refine .cons ⟨⟨routedP057, by decide +kernel⟩, pathP057,
    by rw [show itemP057.grad = 0 from funext (by decide +kernel)]; exact validP057,
    entersP057⟩ ?_
  exact .nil


private theorem uniform_cleared (hD : BlockedBelow D leptonRep 2) :
    Uniform (flavors P) (cleared D 2) 3 := by
  intro f j hj
  have h1 := hD.cleared f j hj
  have h2 := hD.cleared (flavors P).openLine j hj
  rw [rep_eq] at h1 h2
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩

/-- The 39 graphs with no vertex counterterms and no level-one counterterms give, together and in
the limit `ε → 0⁺`, zero longitudinal polarization at nonzero spatial photon momentum. -/
theorem main_axis_zero (hP : Regulated P) (hD : BlockedBelow D leptonRep 2)
    {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε => mainPart P (flavors P) D ε (z • dir) 2 2) (𝓝[>] 0) (𝓝 0) := by
  let hh (R : List Input) (ε : ℝ) : ℂ := (R.map fun r =>
    Table.value {P with ε} (flavors P) (cleared D 2) ![] ![] ![z • dir, -(z • dir)]
      ![] ![] ![2,2] r.2).sum
  have he (ε : ℝ) : mainPart P (flavors P) D ε (z • dir) 2 2 =
      (1 / I) * hh assembled ε := by
    unfold mainPart hh
    rw [(accounting.map _).sum_eq]
  have hu := uniform_cleared (P := P) hD
  have h_one := group_axis_zero hP hu placed_at_one one_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_kin := group_axis_zero hP hu placed_at_kin kin_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_contact0 := group_axis_zero hP hu placed_at_contact0 contact0_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_contact1 := group_axis_zero hP hu placed_at_contact1 contact1_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_double := group_axis_zero hP hu placed_at_double double_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_bare0 := group_axis_zero hP hu placed_at_bare0 bare0_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_bare1 := group_axis_zero hP hu placed_at_bare1 bare1_schedule
    (by unfold unmarked; decide +kernel) hz
  have h_bare2 := group_axis_zero hP hu placed_at_bare2 bare2_schedule
    (by unfold unmarked; decide +kernel) hz

  have h := (((((((h_one.add h_kin).add h_contact0).add h_contact1).add h_double).add
    h_bare0).add h_bare1).add h_bare2).const_mul (1/I)
  simp only [add_zero, mul_zero] at h
  refine h.congr fun ε => ?_
  rw [he]
  simp only [hh, assembled, List.map_append, List.sum_append]

end

end QED.Textbook

end
