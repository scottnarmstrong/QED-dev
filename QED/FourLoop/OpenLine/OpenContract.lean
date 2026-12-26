/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeCov, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenPhotonSlots

/-!
# The spin action on an open word with any number of internal photons
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open QED.Dirac QED.TwoLoop.LimitCovariance
open Function
variable {A : LiftMat} {S T : Spin}

abbrev Active (L : ℕ) := MultilinearMap ℂ (fun _ : Fin (L+L+1) => Spin) Spin

def contract (F : Active L) (μ : Fin 4) : Spin :=
  ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
    F (fun i => gamma (label μ r i))

theorem expand {X : Type} (g : Fin 4 → X) (μ : Fin 4) (r : Fin L → Fin 4) :
    (fun i => g (label μ r i)) = Fin.cons (g μ) (fun v => g (r (pair v))) := by
  funext i
  cases i using Fin.cases <;> simp [label]

theorem contract_map (hS : IsSpinLift A S T) (F G : Active L)
    (he : ∀ g, S * G g * T = F (fun v => S * g v * T)) (μ : Fin 4) :
    S * contract G μ * T = vecAct A (contract F) μ := by
  have hx (r : Fin L → Fin 4) (a : Fin 4) :
      F (fun i => gamma (label a r i)) =
      F.curryLeft (gamma a) (fun v => gamma (r (pair v))) := by
    rw [expand]
    rfl
  have hy (r : Fin L → Fin 4) : S * G (fun i => gamma (label μ r i)) * T =
      F.curryLeft (S * gamma μ * T) (fun v => S * gamma (r (pair v)) * T) := by
    rw [he,expand (fun a => S * gamma a * T)]
    rfl
  simp only [contract,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hy]
  rw [SetEThree.photon_sum_map hS pair ends,hS.mul_gamma_mul]
  simp only [vecAct,contract,hx,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => smul_comm _ _ _

theorem active_map {ι : Type} (hS : IsSpinLift A S T) (p : ι ↪ Fin (n+1))
    (w : Fin (n+1) → ℂ) (D D' : Fin (n+1) → Spin) (E E' : Fin n → Spin)
    (hD : ∀ i, S * D' i * T = D i) (hE : ∀ i, S * E' i * T = E i) (g : ι → Spin) :
    S * active p w D' E' g * T = active p w D E (fun v => S * g v * T) := by
  rw [active_eq,active_eq,line_map hS]
  simp only [hE,Matrix.mul_smul,Matrix.smul_mul]
  refine congrArg (fun v => lineProd n v E) ?_
  funext i
  by_cases h : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := h
    simp only [p.injective.extend_apply]
  · rw [extend_apply' _ _ _ h,extend_apply' _ _ _ h,hD]

end Shell

end
end QED.OpenCatalogue.Routing
end
