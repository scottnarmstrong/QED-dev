/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripBridge
public import QED.LeptonProof.EmbedRelabel
public import QED.FourLoop.SetOne.ChainGrading
public import QED.FourLoop.SetOne.TripleJoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of actual graded chains from the one-flavor theorem
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open ChainPilot QED.ChainProof.EG4 QED.ChainProof

def update (P : Params) (D : Ct) := {P with δ₃ := P.e ^ 2 * D.d₃ 0}

theorem chain_amplitude (P : Params) (D : Ct)
    {n : ℕ} (h : VPChain.IsVPChain n C) (hg : Graded.gradedOrder κ g = 2*n+3) :
    Graded.regulatedAmplitude P (OrderNine.flavors P) D C g =
      regulatedAmplitude₂ (update P D) C := by
  let Q := update P D
  let e := Lepton.Proof.leptonFlavorsZeroEquiv
  have hmass : ∀ f, (chainFlavors Q).mass (e f) = (OrderNine.flavors P).mass f := by
    rintro (i | ⟨j,_⟩)
    · rfl
    · exact j.elim0
  have hcoeff : ∀ f, (chainFlavors Q).coeff (e f) = (OrderNine.flavors P).coeff f := by
    rintro (i | ⟨j,_⟩)
    · rfl
    · exact j.elim0
  have hk := kind_of_isVPChain h
  have hr := Lepton.Proof.regulatedAmplitude₂_relabel
    (Φ := OrderNine.flavors P) (Ψ := chainFlavors Q) e rfl Q hmass hcoeff C
  rw [grading_eq_zero_of_isVPChain h hg]
  funext pIn kIn k αOut βIn μ
  rw [QED.GradedProof.regulatedAmplitude_zero_eq P Q _ D C
    (fun t ht => absurd ((hk t.1).resolve_right t.2) ht) rfl rfl rfl rfl
    (fun t h => by rcases hk t with h' | h' <;> rw [h'] at h <;> cases h)
    (fun t h => by rcases hk t with h' | h' <;> rw [h'] at h <;> cases h)
    (fun _ _ => rfl),hr]
  rfl

theorem triple {P : Params} {D : Ct} (hp : Mixed.PositiveData P D)
    (h : VPChain.IsVPChain 3 C) (hg : Graded.gradedOrder κ g = 9)
    {pOut pIn kIn : Fin 1 → Momentum} (hm : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    VertexReduction.Regular P (OrderNine.flavors P) D C g pOut pIn kIn αOut βIn μ := by
  unfold VertexReduction.Regular density
  rw [chain_amplitude P D h hg]
  exact Spectral.Path.jointEnergyFirstIntegrable_vertexChain_three (update P D) hp.he
    hp.phys.ha hp.phys.hb C h hm αOut βIn μ

end
end QED.OrderNine.Campaign.Charge
end
