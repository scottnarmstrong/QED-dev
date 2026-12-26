/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact cutoff criterion involving only the error in one scalar polarization
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

open QFT.Corner (result)
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger

def restore (P : Params) (R : ℝ → ℝ) (x : ℝ) := R (x/P.m^2)/P.m^2

def discrepancy (P : Params) := Frame.host P (restore P (photonError P))

theorem restore_normalize (hp : Regulated P) (R : ℝ → ℝ) :
    restore P (Frame.normalize P R) = R := by
  have hm := (pow_ne_zero 2 hp.hm.ne')
  funext x
  rw [restore,Frame.normalize,mul_div_cancel₀ _ hm,mul_div_cancel_left₀ _ hm]

theorem formula (hp : Physical P) :
    full P - Insert.testValue P P = discrepancy P := by
  rw [residual_value hp,discrepancy,← normalized hp.toRegulated,
    restore_normalize hp.toRegulated]

theorem agrees (he : P.e ≠ 0) (hm : 0 < P.m) :
    Cutoffs P fun X => Frame.distance P X = discrepancy X := by
  refine ⟨P.m,?_⟩
  intro M N c d hM hN _ _ hc hd
  refine ⟨2*P.m,by positivity,2*P.m,?_⟩
  intro m L hg hL ht hu
  let X := { P with M₁ := M, M₂ := N, c₁ := c, c₂ := d, mγ := m, Λ := L }
  have hp : Physical X := ⟨⟨he,hm,hg,hL,hM,hN,hc,hd⟩,ht.trans hu,ht⟩
  change Frame.distance P X = discrepancy X
  rw [Frame.distance,← Frame.real_response hp,← formula hp]
  rfl

variable {ρ : ℝ} {σ : Scheme}

def Bound (ρ : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => |discrepancy X| < η + ρ

theorem equivalence : Frame.Control ρ ↔ Bound ρ := by
  constructor
  · intro h P he hm η hη
    exact Cutoffs.zip (agrees he hm) (h P he hm η hη) (fun X _ _ e v => e ▸ v)
  intro h P he hm η hη
  exact Cutoffs.zip (agrees he hm) (h P he hm η hη) (fun X _ _ e v => e.symm ▸ v)

theorem criterion (hg : Sends σ) : Band (contribution σ) result ρ ↔ Bound ρ :=
  (Frame.criterion hg).trans equivalence

theorem done (hg : Sends σ) (h : Bound 0) : Block (contribution σ) result :=
  Frame.done hg (equivalence.mpr h)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
