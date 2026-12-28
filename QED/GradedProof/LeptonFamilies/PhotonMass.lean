/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.WardLoop
public import QED.FourLoop.PowerCounting.PolarLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The photon-mass identity of order `e⁶`, for any family of leptons

The list `rows Pi.table` of the graphs with loops that contribute to the vacuum polarization of
order `e⁶` has 60 entries. `mainRows Pi.table` keeps the 39 of them that have no vertex counterterm
and whose other counterterm vertices are all of one-loop level.
`photon_mass_zero`: at zero momentum these 39 graphs add up to zero in the limit `ε → 0⁺`. The
family of leptons is arbitrary (`Admissible`), with any combination of leptons on the closed loops;
the one-loop counterterms only have to agree within the block of each lepton. For the electron alone
this is `QED.PowerCounting.Polarization.Book.zero_all`. The other 21 graphs reduce to the vacuum
polarization of lower orders; that step is not in this file.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open Complex (I)
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.PowerCounting QED.PowerCounting.Polarization QED.PowerCounting.Polarization.Book
open QED.GradedProof.X0 QED.Integration.ThreeLoop QED.TwoLoop.JointIntegralInvariance

namespace QED.LeptonFamilies

noncomputable section

variable {t G d s : ℕ} {Fl : Type} [Fintype Fl] [DecidableEq Fl]
variable {P : Params} {Φ : Lepton.Flavors Fl} {D : Counterterms Fl} {rep : Fl → Fl}
variable {B : Env t G d s}

/-- The one-loop fermion counterterms agree within the block of each lepton. -/
def OneLoopBlocked (D : Counterterms Fl) (rep : Fl → Fl) : Prop :=
  ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧ D.dm f 0 = D.dm (rep f) 0

/-- The regulated value at zero momentum of a vacuum-polarization graph, with its sign; both photon
indices are `2`. -/
def rowValue (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (r : Input) : ℂ :=
  (r.2.sign : ℂ) * Graded.contractionValue P Φ D r.2.rep r.2.grad 0 0 0 0 0 (fun _ => 2)

/-- The sum of the regulated values of a list of graphs. -/
def rowSum (P : Params) (Φ : Lepton.Flavors Fl) (D : Counterterms Fl) (R : List Input) : ℂ :=
  (R.map (rowValue P Φ D)).sum

theorem row_limit (hA : Admissible P Φ rep) (hD : OneLoopBlocked D rep) {r : Input}
    {w : Word t G} (h : Placed B r w) :
    Integrable (total P Φ D B w) ∧
    Tendsto (fun ε => rowValue {P with ε} Φ D r) (𝓝[>] 0)
      (𝓝 (phase t s * ∫ x, total P Φ D B w x)) := by
  obtain ⟨⟨hn, hr, X, hx⟩, hl⟩ := h
  have hb : Blocked Φ D r.2.grad rep r.2.rep := fun φ _ v _ => by
    rw [hx.level_zero]
    exact hD (φ v)
  have hc : External r.2.rep := .of_one r.2.irreducible (by decide)
  obtain ⟨hi, he⟩ := evaluation hx hl hA hb hc (r.2.counted.trans hn)
  refine ⟨hi, ?_⟩
  have hp := (prescription P 0 0 0 active.1 active.2.1 active.2.2 hA.toBlocks hb hc
    (hA.straight (Plane.zero_parts r.2.rep))).2
  rw [he] at hp
  have hh := hp.const_mul (r.2.sign : ℂ)
  rw [phase, ← hr, mul_assoc]
  exact hh

theorem group_limit (hA : Admissible P Φ rep) (hD : OneLoopBlocked D rep)
    {A : Words t G} {R : List Input} (h : List.Forall₂ (Placed B) R A) :
    Integrable (groupValue P Φ D B A) ∧
    Tendsto (fun ε => rowSum {P with ε} Φ D R) (𝓝[>] 0)
      (𝓝 (phase t s * ∫ x, groupValue P Φ D B A x)) := by
  induction h with
  | nil =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [rowSum, groupValue]
  | @cons r w R A h _ ih =>
    obtain ⟨ha, hb⟩ := row_limit hA hD h
    refine ⟨ha.add ih.1, ?_⟩
    simp only [rowSum, List.map_cons, List.sum_cons, groupValue_cons, integral_add ha ih.1, mul_add]
    exact hb.add ih.2

/-- All placements of the second photon on one skeleton add up to zero. -/
theorem group_zero (hA : Admissible P Φ rep) (hD : OneLoopBlocked D rep)
    {A : Words t G} {L : List (Words t G)} {R : List Input}
    (h : List.Forall₂ (Placed B) R A) (hs : Schedule A L) :
    Tendsto (fun ε => rowSum {P with ε} Φ D R) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hi, he⟩ := group_limit hA hD h
  rwa [vanishing hA hs hi, mul_zero] at he

/-- **The photon-mass identity of order `e⁶`, for any family of leptons**: the 39 graphs without
vertex counterterms and without counterterms of higher level add up to zero at zero momentum. -/
theorem photon_mass_zero (hA : Admissible P Φ rep) (hD : OneLoopBlocked D rep) :
    Tendsto (fun ε => rowSum {P with ε} Φ D (mainRows Pi.table)) (𝓝[>] 0) (𝓝 0) := by
  have hp (ε : ℝ) : rowSum {P with ε} Φ D (mainRows Pi.table) =
      rowSum {P with ε} Φ D assembled := (accounting.map _).sum_eq
  have ha (ε : ℝ) (R T : List Input) : rowSum {P with ε} Φ D (R ++ T) =
      rowSum {P with ε} Φ D R + rowSum {P with ε} Φ D T := by
    simp only [rowSum, List.map_append, List.sum_append]
  simp only [hp, assembled, ha]
  have hh := ((((((((group_zero (P := P) (Φ := Φ) (D := D) hA hD placement_one one_schedule).add
    (group_zero hA hD placement_kin kin_schedule)).add
    (group_zero hA hD placement_contact0 contact0_schedule)).add
    (group_zero hA hD placement_contact1 contact1_schedule)).add
    (group_zero hA hD placement_double double_schedule)).add
    (group_zero hA hD placement_bare0 bare0_schedule)).add
    (group_zero hA hD placement_bare1 bare1_schedule)).add
    (group_zero hA hD placement_bare2 bare2_schedule))
  simpa only [add_zero] using hh

end

end QED.LeptonFamilies

end
