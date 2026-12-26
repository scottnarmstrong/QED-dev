/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorCross
public import QED.FourLoop.SetOne.CubicLadderMove
public import QED.FourLoop.SetOne.CubicSelfMove
public import QED.FourLoop.SetOne.CubicCornerMove
public import QED.TwoLoop.UnitSCReduceCChengWu
public import QED.TwoLoop.UnitSCReduceSChengWu
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cheng–Wu homogeneity for arbitrary signed insertions
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.ChainProof.SetCUnitM QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitLLink
open QED.Integration.ChengWu QED.Integration.Feynman

private theorem point {m : ℝ} (E H W : ℝ) (ht : 0 < t) :
    (t*E + m*(t*H))/(t*W) = (E+m*H)/W := by
  rw [show t*E+m*(t*H) = t*(E+m*H) by ring, mul_div_mul_left _ _ ht.ne']

private theorem gU_scale (t A B a b : ℝ) :
    gU (t*A) (t*B) (t*a) (t*b) = t^2*gU A B a b := by
  unfold gU ga gS gc
  ring

theorem ladder_scale {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (R : ℝ → ℝ) (o : Bool) (u : ℝ) :
    ladderDressedTerm R o u (t • w) = (t^4)⁻¹ * ladderDressedTerm R o u w := by
  have hU := gU_pos (hw 0) (hw 1) (hw 2) (hw 3)
  have eq (A B a b : ℝ) : gQ (t*A) (t*B) (t*a) (t*b) = t^5*gQ A B a b := by
    unfold gQ ga gS gc
    ring
  have ec (B b : ℝ) : gc (t*B) (t*b) = t^2*gc B b := by unfold gc; ring
  have ea (A B b : ℝ) : ga (t*A) (t*B) (t*b) = t^2*ga A B b := by unfold ga gS gc; ring
  have h2 := hw 2
  have h3 := hw 3
  cases o <;> simp only [ladderDressedTerm,Pi.smul_apply,smul_eq_mul,
    Bool.false_eq_true,ite_true,ite_false,gU_scale,eq,ec,ea,gE_smul ht hU.ne',point _ _ _ ht]
  all_goals field_simp

theorem self_scale {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (R : ℝ → ℝ) (o : Bool) (u : ℝ) :
    selfDressedTerm R o u (t • w) = (t^4)⁻¹ * selfDressedTerm R o u w := by
  have hU := gU_pos (hw 0) (hw 1) (hw 2) (hw 3)
  have e1 (A B a b : ℝ) : selfN1 (t*A) (t*B) (t*a) (t*b) = t^8*selfN1 A B a b := by
    unfold selfN1 gU ga gS gc
    ring
  have e2 (A B a b : ℝ) : selfN2 (t*A) (t*B) (t*a) (t*b) = t^5*selfN2 A B a b := by
    unfold selfN2 gU ga gS gc
    ring
  have h2 := hw 2
  have h3 := hw 3
  cases o <;> simp only [selfDressedTerm,selfE,selfCoef1,selfCoef2,Pi.smul_apply,
    smul_eq_mul,Bool.false_eq_true,ite_true,ite_false,gU_scale,e1,e2,gE_smul ht hU.ne',
    point _ _ _ ht]
  all_goals field_simp

theorem corner_scale {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (R : ℝ → ℝ) (o : Bool) (u : ℝ) :
    Frame.termC o u R (t • w) = (t^5)⁻¹ * Frame.termC o u R w := by
  have hU := gCU_pos (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
  have h3 := hw 3
  have h4 := hw 4
  have eE : gCE (t*w 0) (t*w 1) (t*w 2) (t*w 3) (t*w 4) =
      t*gCE (w 0) (w 1) (w 2) (w 3) (w 4) := by
    unfold gCE
    rw [gCEn_smul,gCU_smul]
    field_simp
  cases o <;> simp only [Frame.termC,cornerTermDressed,Pi.smul_apply,smul_eq_mul,
    Bool.false_eq_true,ite_true,ite_false,eE,show t*w 0/2=t*(w 0/2) by ring,
    gCU_smul,gCW_smul,gCM1_smul,gCM2_smul,point _ _ _ ht]
  all_goals field_simp
end
end QED.ChainPilot.Centered
end
