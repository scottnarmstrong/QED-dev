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
# Invariance of all other III terms under a fermionic level-one change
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

def Only (D E : Ct) : Prop :=
  D.d₃ = E.d₃ ∧ ∀ f n, n ≠ 1 →
    D.d₁ f n = E.d₁ f n ∧ D.d₂ f n = E.d₂ f n ∧ D.dm f n = E.dm f n

theorem same_part (ho : Only D E) (P : Params) (g : Grading κ)
    (h : ¬ ∃ t, g t = 1 ∧ κ t.1 ≠ .photonCt)
    (φ : Flavoring Fields κ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) :
    part P (flavors P) D φ g α β lor kψ kA t = part P (flavors P) E φ g α β lor kψ kA t := by
  unfold part
  rw [ho.1]
  by_cases h₁ : level g t = 1
  · have hh : κ t = .photonCt := by
      by_contra hn
      by_cases hx : κ t = .gauge
      · simp [level,hx] at h₁
      · exact h ⟨⟨t,hx⟩,by simpa [level,hx] using h₁,hn⟩
    dsimp only
    unfold Wick.vertexFactor
    split <;> first | rfl | (rename_i ht;rw [ht] at hh;contradiction)
  · obtain ⟨ha,hb,hc⟩ := ho.2 (source (flavors P) φ t) _ h₁
    dsimp only
    rw [ha,hb,hc]

theorem equal (ho : Only D E) (P : Params) (p' p : Momentum) (μ i j : Fin 4)
    (r : RepC N) (h : touches r = false) :
    term P D p' p μ i j r = term P E p' p μ i j r := by
  rcases r with ⟨κ,C,g⟩
  have he := of_decide_eq_false h
  have hr (φ : Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude P (flavors P) D C φ g (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      Graded.contractionAmplitude P (flavors P) E C φ g (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    exact Finset.prod_congr rfl fun t _ => same_part ho P g he φ α β lor
      (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p'-p) k) t
  simp only [term,Graded.contractionValue,Graded.regulatedAmplitude,hr]
end
end QED.OrderNine.Campaign.Spectator
end
