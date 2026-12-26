/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryMatch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reduction to a single first-order polarization and the five open sites
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}

theorem leaf (hp : Regulated P) (hd : Uniform (flavors P) D 2) (hb : band P p' p)
    (n : ℕ) (H : Host) (h : H ∈ hosts n) (t : Ends) :
    Integrable (placed P D H p' p t (oneLoop P D)) ∧
    Tendsto (fun ε => term {P with ε} D p' p t H) (𝓝[>] 0)
      (𝓝 (zeta^H.s * ∫ x, placed P D H p' p t (oneLoop P D) x)) := by
  obtain ⟨c,hc⟩ := find n h
  obtain ⟨X,hv,_⟩ := hc.matchRows
  have hx := decompose hv.split hc.tidy (hc.works hp hd hb) t
  obtain ⟨hi,he⟩ := Coil.replace (Tube.many hc.first hp D p' p) hv.count hx
  rw [← he]
  exact ⟨hi,hx.limit⟩

theorem offset_shared (P : Params) (hd : Uniform (flavors P) D 2) :
    Uniform (flavors P) (Spectator.offset P D) 2 := by
  intro f i hi
  obtain ⟨h₁,h₂,h₃⟩ := hd f 1 (by decide)
  simp only [Spectator.offset,h₁,h₂,h₃,and_self]

theorem formula (hp : Regulated P) (hd : Uniform (flavors P) D 2) (hb : band P p' p) :
    let E := Spectator.offset P D
    (∀ t i, Integrable (body P E p' p t (shapes i) (low (oneLoop P E)))) ∧
    Approaches (Spectator.borrowed P D p' p)
      (assembledBody shapes P E p' p (low (oneLoop P E))) := by
  intro E
  have ht := leaf hp (offset_shared P hd) hb
  have hint := panels.integrable (fun n H h t => (ht n H h t).1)
  have hv : Approaches (Spectator.borrowed P D p' p)
      (substituted (oneLoop P E) hosts P E p' p) := by
    intro μ i j
    simp only [substituted,Matrix.of_apply,fun ε => positive P D p' p (i,j,μ) ε]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun n _ => ?_)
    exact tendsto_list _ _ _ (fun H h => (ht n H h (i,j,μ)).2)
  have hw := gives (oneLoop P E)
  constructor
  · intro t i
    rw [← hw.body_eq]
    exact integrable_finsetSum _ (fun a _ => hint t i a)
  · have he : sorted shapes single P E p' p (oneLoop P E) =
        assembledBody shapes P E p' p (low (oneLoop P E)) := by
      funext μ
      ext i l
      simp only [sorted,assembledBody,Matrix.of_apply]
      refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun k _ => ?_)
      rw [← hw.body_eq,integral_finsetSum _ (fun a _ => hint (i,l,μ) k a),Finset.mul_sum]
      rfl
    rwa [panels.exact,he] at hv
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
