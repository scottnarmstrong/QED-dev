/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Move a fermionic level down by one with the exact coupling factor
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.GradedProof.VP2 QED.OrderNine.VertexReduction
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Spectator
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open Ledger QED.Graded

def offset (P : Params) (D : Ct) : Ct where
  d₁ f _ := P.e^2 * D.d₁ f 1
  d₂ f _ := P.e^2 * D.d₂ f 1
  dm f _ := P.e^2 * D.dm f 1
  d₃ := D.d₃

variable (P : Params) (D : Ct)

theorem lower_one (φ : Flavoring Fields κ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) :
    part P (flavors P) D φ (up κ) α β lor kψ kA t =
      part P (flavors P) (offset P D) φ 0 α β lor kψ kA t := by
  have h (x : ℝ) : P.e^(2*(1+1)) * x = P.e^2 * (P.e^2 * x) := by ring
  unfold part
  simp only [level,offset,up,Pi.zero_apply]
  unfold Wick.vertexFactor
  split
  · rfl
  all_goals rename_i he; simp [he,h]

theorem lower_row (C : Contraction 1 1 κ) (p' p : Momentum) (μ i j : Fin 4) :
    term P D p' p μ i j ⟨κ,C,up κ⟩ =
    term P (offset P D) p' p μ i j ⟨κ,C,0⟩ := by
  have hr (φ : Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude P (flavors P) D C φ (up κ) (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      Graded.contractionAmplitude P (flavors P) (offset P D) C φ 0 (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    exact Finset.prod_congr rfl fun t _ => lower_one P D φ α β lor
      (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p'-p) k) t
  simp only [term,Graded.contractionValue,Graded.regulatedAmplitude,hr]
end
end QED.OrderNine.Campaign.Spectator
end
