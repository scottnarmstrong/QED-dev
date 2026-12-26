/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contour passage with different spectral and ordinary prescriptions
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

variable {a : ι → Row L} {q : ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

theorem scaled {b : ι → ℝ} (hb : ∀ i, 0 < b i) (hθ : Continuous θ) (hl : ∀ i, ∀ M ∈ ms i, (m i)^2 ≤ M^2)
    (hg : ∀ i, Gap (a i) (q i) θ (m i) (δ i)) (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₁ : Integrable (factorBound (E:=ℝ) a (fun i => 2*(ms i).length - d i)))
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ) :
    Passage (fun ε x => weighted N a q ms b ε c (fun i => cv (x i)))
      (fun ε x => weighted N a q ms b ε c (bent θ x)) := by
  choose C hC hNc using hp
  let A (i : ι) := prices (C i) (7+|m i|+3*‖Fin.tail (q i)‖) (d i) (ms i) (fun _ => 18/δ i)
  let g := fun x => (‖c‖ * ∏ i, A i) * factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i) x
  have hgi : Integrable g := h₄.const_mul _
  have hgb (ε : ℝ) (hε : 0 ≤ ε) (x : E L) : ‖weighted N a q ms b ε c (bent θ x)‖ ≤ g x :=
    bound c A _ fun i => (hg i).final (hC i) (hNc i) (hd i) (hl i) (mul_nonneg (hb i).le hε) x
  have hgc (ε : ℝ) (hε : 0 ≤ ε) : Continuous fun x => weighted N a q ms b ε c (bent θ x) :=
    continuous_iff_continuousAt.mpr fun x => ContinuousAt.comp (f:=bent θ)
      (analytic_product hN c (fun i M hM => (hg i).final_ne (hl i M hM) (mul_nonneg (hb i).le hε) x)).continuousAt
      (bent_cont hθ).continuousAt
  refine ⟨⟨g,hgi,hgb⟩,hgc,fun x => ?_,fun ε hε => ?_⟩
  · exact (prescription N c (fun i M hM =>
      (hg i).final_ne (hl i M hM) (mul_nonneg (hb i).le le_rfl) x)).tendsto.mono_left nhdsWithin_le_nhds
  · refine deform θ _ (fun v τ z hz => analytic_product hN c
      (fun i M hM => (hg i).rect (hl i M hM) (mul_pos (hb i) hε) v τ hz)) h₁ (fun v => ?_)
      (hgi.mono' (hgc ε hε.le).aestronglyMeasurable (ae_of_all _ (hgb ε hε.le)))
    choose K hK using fun i => (hg i).inner (hC i) (hNc i) (hd i) (hl i) (mul_pos (hb i) hε) v
    exact ⟨‖c‖ * ∏ i, K i, fun z hz τ =>
      bound c K _ fun i => hK i z hz τ⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
