/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenTree
public import QED.ChainProof.SetECtNumLinkLimit

/-!
# The last unconstrained tree contributes zero to the soft projection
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

open SetEFixed
theorem tree_zero {m : ℝ} (hm : 0 < m) (z : ℂ) :
    linkProj m (fun _ _ μ => z • Dirac.gamma μ) = 0 := by
  let A : VertexFun := fun _ _ μ => z • Dirac.gamma μ
  have hd : LinkDiff m A := fun _ _ _ => differentiableAt_const _
  have ht := tendsto_pauliAtCanonical_linkProj (e:=1) (covFamily_gamma hm z) hd
    (.of_forall fun x _ => entryLim_gamma z x.1 x.2)
  have hz := ht.congr' (f₂:=fun _ => (0:ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact pauliAtCanonical_gamma hm z 1 hq)
  simpa using (tendsto_nhds_unique hz tendsto_const_nhds)


end
end QED.OpenCatalogue.Routing
end
