/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkFixed
public import QED.FourLoop.Results.NineteenResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove evaluated pieces without interchanging the physical limits
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
namespace QED.OrderNine.SixtyOne
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {P : Params} {D : Ct} {A r : ℝ}
variable {f g : Params → ℝ} {Y Z : Amplitude}

def Moving (Y : Amplitude) (f : Params → ℝ) (A r : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∀ D, through X D → CloseAt Y (A - f X) (η+r) X D

theorem combine (hy : Evaluates Y f) (hz : Evaluates Z g) :
    Evaluates (Y + Z) (fun P => f P + g P) := by
  intro P he hm
  apply Cutoffs.zip (hy P he hm) (hz P he hm)
  intro X _ _ h j
  refine ⟨h.1,fun D hd η hη => ?_⟩
  have hv := (h.2 D hd _ (half_pos hη)).add (j.2 D hd _ (half_pos hη))
  rwa [add_halves,← ofReal_add] at hv

theorem moving (hy : Evaluates Y f) : Band (Y + Z) A r ↔ Moving Z f A r := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (hy P he hm) (h P he hm _ (half_pos hη))
    intro X _ _ h₀ h₁ D hd
    have hc := (h₀.2 D hd _ (half_pos hη)).neg
    have ha : CloseAt (Y+Z) A (η/2+r) X D := h₁ D hd
    have hb := ha.plus (close_iff.mpr (show At (-Y) ((-f X:ℝ):ℂ) (η/2) X D from
      by simpa only [ofReal_neg] using hc))
    rwa [add_comm Y Z,add_assoc Z Y,add_neg_cancel,add_zero,←sub_eq_add_neg,
      show η/2+r+η/2 = η+r by ring] at hb
  intro h P he hm η hη
  apply Cutoffs.zip (hy P he hm) (h P he hm _ (half_pos hη))
  intro X _ _ h₀ h₁ D hd
  have hb := (close_iff.mpr (h₀.2 D hd _ (half_pos hη))).plus (h₁ D hd)
  rw [add_sub_cancel,← add_assoc,add_halves] at hb
  exact hb
end
end QED.OrderNine.SixtyOne
end
