/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointSoft
public import QED.FourLoop.PowerCounting.BendScreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An equivalent approximation by a single rest-frame number at each admissible input
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {r : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}
variable {k : ℕ} {u' v : Data r → Vec}
open Network
open QED.GradedProof.X1D (pairY)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof QED.ChainProof.SetEFixed QED.ChainProof.SetECtSmooth
open QED.TwoLoop.LimitCovariance QED.Dirac QED.ChainProof.SetECtNumLink
open Matrix

variable {ρ η : ℝ}

theorem fixed_upper (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : Transforms P (fixedCt P D)) (hη : 0 < η)
    (hc : Checks total0 P D (fun z => ‖z - (A:ℂ)‖ < η + ρ)) :
    matching P D ∧ ‖soft P (fixedCt P D) - (A:ℂ)‖ < (η+η) + ρ := by
  obtain ⟨hm,Q,hQ,_,ht⟩ := hc
  have he := (fixed_valid hp hd hm).lower
  obtain ⟨R,hR,hr⟩ := close hp he h hη
  obtain ⟨p',p,hs,hs'⟩ := OrderNine.pair hp.hm hQ hR
  obtain ⟨hf,hb⟩ := ht p' p hs
  have hv := Network.spacelike_limit hp he hs.1 hs.2.1 hs.2.2.2.2.1.le
  have h₁ := (hr _ _ hs' _ hv).2 _ ((fits_iff hp hs.1 hs.2.1).mp hf)
  rw [norm_sub_rev] at h₁
  refine ⟨hm, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (pauli0 P p' p (total0 P (fixedCt P D) p' p)) _) ?_⟩
  rw [add_assoc]
  exact add_lt_add h₁ hb

theorem fixed_lower (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : Transforms P (fixedCt P D)) (hη : 0 < η)
    (hm : matching P D) (hb : ‖soft P (fixedCt P D) - (A:ℂ)‖ < η + ρ) :
    Checks total0 P D (fun z => ‖z - (A:ℂ)‖ < (η+η) + ρ) := by
  have he := (fixed_valid hp hd hm).lower
  obtain ⟨Q,hQ,ht⟩ := close hp he h hη
  refine ⟨hm,min Q (interval P 9),lt_min hQ (interval_pos hp (by decide)),
    min_le_right _ _,fun p' p hs => ?_⟩
  have hv := Network.spacelike_limit hp he hs.1 hs.2.1 hs.2.2.2.2.1.le
  obtain ⟨⟨F,hF⟩,h₁⟩ := ht p' p (subshell hs (min_le_left _ _)) _ hv
  rw [proj_eq hp hs hF] at hF
  refine ⟨(fits_iff hp hs.1 hs.2.1).mpr hF,lt_of_le_of_lt
    (norm_sub_le_norm_sub_add_norm_sub _ (soft P (fixedCt P D)) _) ?_⟩
  rw [add_assoc]
  exact add_lt_add (h₁ _ hF) hb

def RestWindow (A ρ : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧ matching X D ∧
      ‖soft X (fixedCt X D) - (A:ℂ)‖ < η + ρ

def LorentzLaw := ∀ P, Regulated P → ∀ D, through P D → Transforms P D

theorem window_iff (h : LorentzLaw) : Window A ρ ↔ RestWindow A ρ := by
  rw [direct_correct.window]
  constructor
  · intro hw P he hm η hη
    apply Cutoffs.zip (regulated he hm) (hw P he hm (η/2) (half_pos hη))
    rintro X _ _ hx ⟨D,hd,hc⟩
    refine ⟨D,hd,?_⟩
    simpa only [add_halves] using fixed_upper hx hd
      (h X hx _ (fixed_valid hx hd hc.1)) (half_pos hη) hc
  · intro hw P he hm η hη
    apply Cutoffs.zip (regulated he hm) (hw P he hm (η/2) (half_pos hη))
    rintro X _ _ hx ⟨D,hd,hc,hb⟩
    refine ⟨D,hd,?_⟩
    simpa only [add_halves] using fixed_lower hx hd
      (h X hx _ (fixed_valid hx hd hc)) (half_pos hη) hc hb

end
end QED.PowerCounting.Joint
end
