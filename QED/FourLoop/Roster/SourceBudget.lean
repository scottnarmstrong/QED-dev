/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceLimits
public import QED.FourLoop.OpenLine.OpenCubature
public import QED.FourLoop.Roster.RosterComplete
public import QED.FourLoop.Statement.OrderNineNumerical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A numerical target with explicit finite source sums and no graph-coverage hypotheses
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

open QED.OpenCatalogue.Routing QED.OpenCatalogue.Routing.Grades
open QED.ChainPilot

def residual : Amplitude := ∑ j ∈ fresh.toFinset, signed Ledger.roster j

theorem residual_eq : otherSector = residual := by
  have hh := Ledger.decomposition
  rw [split_two,split_open] at hh
  exact add_left_cancel (add_left_cancel hh)

/-- A radius for the ten remaining signed sums after the two solved blocks and
the open-line cubature. The latter is used at each fixed regulator point.
No separate limit of an individual summand is demanded. -/
def Budget (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Limits X D s a c b ∧
      let E := canonical X D s a c b
      ∃ (A : Grades.Inputs X (flavors X) E) (m : ℕ),
        let δ := (1/2:ℝ)^m * priceSum X (flavors X) E A
        δ < η/4 ∧ At residual ((B:ℂ) - estimateSum X (flavors X) E A m) (η+r-δ) X E

variable {B r : ℝ}

theorem budget_iff : Budget B r ↔ WithSources Mixed.others B r := by
  rw [← offset_iff]
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,A,m,_,hq⟩
    refine ⟨D,hd,s,a,c,b,(source_iff ..).mpr hs,?_⟩
    rw [residual_eq]
    refine hq.recenter ?_
    rw [sub_sub_sub_cancel_left]
    have hh := cubature X (flavors X) (canonical X D s a c b) hx.hm hx.hγ hx.hΛ hx.he A m
    unfold openValue
    linarith
  · intro h P he hm η hη
    apply Cutoffs.zip (regulated he hm) (h P he hm _ (half_pos hη))
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    let E := canonical X D s a c b
    obtain ⟨A⟩ := data_exists X (flavors X) E hx.hm hx.hγ hx.hΛ
    obtain ⟨m,hr⟩ := QFT.Cubature.fits_tolerance (show 0 < η/4 by positivity)
      (priceSum X (flavors X) E A)
    rw [residual_eq] at hq
    refine ⟨D,hd,s,a,c,b,(source_iff ..).mp hs,A,m,hr,hq.recenter ?_⟩
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    have hh := cubature X (flavors X) E hx.hm hx.hγ hx.hΛ hx.he A m
    unfold openValue
    dsimp only [E] at *
    linarith

theorem window_iff_budget : Window B r ↔ Budget (B-knownValue) r := by
  rw [budget_iff,window_iff_sources]

def Refine := ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, Budget a ε

theorem refine_iff : Refine ↔ ∃! A : ℝ, Target A := by
  simp only [Refine,budget_iff,← refinable_iff,Refinable]

theorem coarse_goal (ex : Refine) (h : Budget (-1.92845) 0.000045) :
    Enclosed (-1.91230) (-1.91220) 0.0001 :=
  first_pass (refinable_iff.mpr (refine_iff.mp ex)) (budget_iff.mp h)

theorem fine_goal (ex : Refine) (h : Budget (-1.9284479) 0.00000049) :
    Enclosed (-1.91224625) (-1.91224525) 0.000001 :=
  second_pass (refinable_iff.mpr (refine_iff.mp ex)) (budget_iff.mp h)

end Campaign.Source

end
end QED.OrderNine
end
