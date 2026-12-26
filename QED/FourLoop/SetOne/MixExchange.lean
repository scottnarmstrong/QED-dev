/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSingle

/-!
# Two successive exchanges of the outer time, one polarization at a time
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

noncomputable section

variable {Y Z : Type} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    [MeasureSpace Z] [SigmaFinite (volume : Measure Z)]
    {O : ℝ → ℂ} {F : ℝ → Y → ℂ} {G : ℝ → Z → ℂ}


def full (F : ℝ → Y → ℂ) (t : ℝ) := ∫ y, F t y

def before (O : ℝ → ℂ) (F : ℝ → Y → ℂ) (G : ℝ → Z → ℂ) (p : Y × Z) :=
  ∫ t, O t * F t p.1 * G t p.2

def after (O : ℝ → ℂ) (F : ℝ → Y → ℂ) (G : ℝ → Z → ℂ) (t : ℝ) :=
  O t * full F t * full G t

def Exchange (O : ℝ → ℂ) (F : ℝ → Y → ℂ) (G : ℝ → Z → ℂ) : Prop :=
  Integrable (after O F G) ∧
  (Integrable (before O F G) → (∫ p, before O F G p) = ∫ t, after O F G t)

theorem exchange (mO : StronglyMeasurable O) (mF : Smooth F) (mG : Smooth G)
    (ho : Growth O (-14)) (hs : ∀ y, Growth (fun t => F t y) 4)
    (hu : Growth (full G) 4)
    (hF : Profile F (17/2)) (hG : Profile G (17/2)) :
    Exchange O F G := by
  let W := fun t => O t * full G t
  have hk : Integrable (fun p : ℝ × Y => W p.1 * F p.1 p.2) :=
    profile_time ((ho.mul hu).weaken (by norm_num)) hF (mO.mul mG.int) mF
  have hi (t : ℝ) :
      (∫ y, W t * F t y) = after O F G t := by
    rw [integral_const_mul]
    exact mul_right_comm (O t) (full G t) (full F t)
  refine ⟨hk.integral_prod_left.congr (.of_forall hi),fun h => ?_⟩
  have hj (y : Y) : (∫ z, before O F G (y,z)) = ∫ t, W t * F t y := by
    have hm : Integrable fun p : ℝ × Z => O p.1 * F p.1 y * G p.1 p.2 :=
      profile_time ((ho.mul (hs y)).weaken (by norm_num)) hG (mO.mul (mF.eval y)) mG
    refine (integral_integral_swap (f:=fun z t => O t * F t y * G t z) hm.swap).trans ?_
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [integral_const_mul]
    exact mul_right_comm (O t) (F t y) (full G t)
  refine (integral_prod _ h).trans ((integral_congr_ae (.of_forall hj)).trans ?_)
  exact (integral_integral_swap (f:=fun y t => W t * F t y) hk.swap).trans
    (integral_congr_ae (.of_forall hi))

theorem Exchange.flip (h : Exchange O F G) : Exchange O G F := by
  have hc : after O G F = after O F G := funext fun s => mul_right_comm _ _ _
  have ht : before O G F ∘ Prod.swap = before O F G := by
    funext p
    exact integral_congr_ae (.of_forall fun s => mul_right_comm _ _ _)
  unfold Exchange
  rw [hc]
  refine ⟨h.1,fun hi => ?_⟩
  have hi' : Integrable (before O F G) := ht ▸ hi.swap
  rw [← h.2 hi',← ht]
  exact (integral_prod_swap (before O G F)).symm

end

end QED.ChainPilot.Mixed
end
