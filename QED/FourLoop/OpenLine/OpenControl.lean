/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEstimate

/-!
# Weighted boundary control of the soft Pauli density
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

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

open QFT.PowerSimplex

variable (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
  {b : Fin L → ℝ} (hb : Safe Q b)
include h ho hl hb

theorem density_estimate (μ i j : Fin 4) (w : PairArgs) :
    Controlled (reserve t) (density O Q U d side e μ i j w) := by
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  obtain ⟨B,hB,hf⟩ := photon_bound O Q d side e h ho hl
  let W := Motion.shifted O Q (row d) side (w 0) (w 1)
  exact carries (sorted W e) (atPair side e (base Q.m)) (polynomial O Q U W μ i j) hl
    (projDeg κ O ∘ e) (grows O Q U W e μ i j) hB hc hf (span O Q d side e ho) hv (strict O e h hl)

theorem array_estimate (k : ProjIx) :
    Controlled (reserve t) (fun x => array O Q U d side e x k) := by
  have he := density_estimate O Q U d side e h ho hl hb
  rcases k with ⟨μ,i,j⟩|⟨a,μ,i,j⟩
  · exact (he μ i j (base Q.m)).mul_left _
  · simp only [array,Sum.elim_inr]
    apply Controlled.mul_left
    apply Controlled.mul_left
    exact Controlled.sum _ fun r _ => (he μ i j (grid O Q.m a r)).mul_left _

theorem pauli_estimate :
    Controlled (reserve t) (pauli O Q U d side e) := by
  unfold pauli
  simp only [seLin_eq_sum (array O Q U d side e _)]
  exact Controlled.sum _ fun k _ => (array_estimate O Q U d side e h ho hl hb k).mul_right _

end Shell

end
end QED.OpenCatalogue.Routing
end
