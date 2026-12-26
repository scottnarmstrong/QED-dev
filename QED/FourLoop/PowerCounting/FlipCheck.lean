/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rational acceptance test for a fixed target and budget
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}
open QED.ChainProof.SetECtNumLink (linkProj)
open Joint (Transforms)
open QFT.PowerSimplex.Adaptive
variable {ρ R : ℝ}

def reSum (b : Boxes) : ℚ := ∑ i, ∑ j, (b i j).a
def imSum (b : Boxes) : ℚ := ∑ i, ∑ j, (b i j).b

def fits (b : Boxes) (a r : ℚ) : Bool :=
  decide (radius b < r ∧ (reSum b - a)^2 + (imSum b)^2 < (r - radius b)^2)

variable {b : Boxes} {a r : ℚ}

theorem components (b : Boxes) :
    (center b).re = (reSum b:ℝ) ∧ (center b).im = (imSum b:ℝ) := by
  simp [center,Disc.center,reSum,imSum]

theorem fits_iff : fits b a r = true ↔ Accept b a r := by
  rw [fits,decide_eq_true_eq]
  conv_rhs => rw [Accept,← lt_sub_iff_add_lt]
  have hs : ‖center b - (a:ℂ)‖ ^ 2 =
      (((reSum b - a)^2 + (imSum b)^2:ℚ):ℝ) := by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp only [sub_re,sub_im,ratCast_re,ratCast_im,sub_zero,(components b).1,(components b).2]
    push_cast
    ring
  rw [ofReal_ratCast]
  constructor
  · rintro ⟨hl,hs'⟩
    have hp : 0 < (r:ℝ) - radius b := sub_pos.mpr (by exact_mod_cast hl)
    have hsq : ‖center b - (a:ℂ)‖ ^ 2 < ((r:ℝ) - radius b)^2 := by
      rw [hs]
      exact_mod_cast hs'
    nlinarith
  · intro h
    have hn := norm_nonneg (center b - (a:ℂ))
    have hp := sub_pos.mp (hn.trans_lt h)
    have hsq : ‖center b - (a:ℂ)‖ ^ 2 < ((r:ℝ) - radius b)^2 := by nlinarith
    rw [hs] at hsq
    exact ⟨by exact_mod_cast hp,by exact_mod_cast hsq⟩

def Receipts (a r : ℚ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ s : ℚ, 0 < s →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧ matching X D ∧
      ∃ b, Covers b X (fixedCt X D) ∧ fits b a (s+r) = true

theorem receipts_iff (h : Joint.LorentzLaw) : Receipts a r ↔ Window a r := by
  rw [window_iff h]
  constructor
  · intro hw P he hm η hη
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hη
    apply Cutoffs.zip (regulated he hm) (hw P he hm s (by exact_mod_cast hs))
    rintro X _ _ _ ⟨D,hd,hc,b,hb,hf⟩
    have hf' := fits_iff.mp hf
    rw [Rat.cast_add] at hf'
    exact ⟨D,hd,hc,b,hb,lt_trans hf' (add_lt_add_left hs' _)⟩
  · intro hw P he hm s hs
    apply Cutoffs.zip (regulated he hm) (hw P he hm s (by exact_mod_cast hs))
    rintro X _ _ _ ⟨D,hd,hc,b,hb,hf⟩
    refine ⟨D,hd,hc,b,hb,fits_iff.mpr ?_⟩
    rw [Rat.cast_add]
    exact hf

end
end QED.PowerCounting.SpinFlip
end
