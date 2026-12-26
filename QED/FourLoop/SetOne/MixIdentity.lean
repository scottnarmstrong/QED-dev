/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixRotation
public import QED.FourLoop.Statement.KsDomain

/-!
# Equality between the selected Wick amplitude and the mixed vertex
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

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

theorem ready (h : PositiveData P D) (p' p : Momentum) (t : Ends) :
    Ready P D p' p t := by
  intro j d
  obtain ⟨F,hf,e₁⟩ := local_lift h (left j) d.2.1
  obtain ⟨G,hg,e₂⟩ := local_lift h (right j) d.2.2
  obtain ⟨u,hu,hu1,ho⟩ := outside h.he (frame p' p t d) (leader P d)
  rw [along_eq,e₁,e₂]
  exact ⟨ho.regular hu,hf.regular,hg.regular,both_stages ho hf hg h.he hu hu1⟩

theorem eq_positive (h : PositiveData P D) (p' p : Momentum) :
    selected P D p' p P.ε = mixedVertex P D p' p P.ε := by
  funext μ
  ext i j
  have hh := reduce_all h (ready h p' p (i,j,μ))
  dsimp only at hh
  exact hh

theorem prescription (h : Physical P) (hd : OrderNine.lower P D) (p' p : Momentum)
    {ε : ℝ} (he : 0 < ε) (ht : ε ≤ 1) :
    selected P D p' p ε = mixedVertex P D p' p ε := by
  let X := {P with ε}
  have hX : PositiveData X D :=
    ⟨⟨⟨h.he,h.hm,h.hγ,h.hΛ,h.h₁,h.h₂,h.ha,h.hb⟩,h.hL,h.ht⟩,hd,he,ht⟩
  have e := eq_positive hX p' p
  have hs : selected P D p' p ε = selected X D p' p X.ε := by
    have hf : flavors P = flavors X := by rfl
    unfold selected part
    rw [hf]
  have hm : mixedVertex X D p' p X.ε = mixedVertex P D p' p ε := by
    unfold mixedVertex Dispersion.vertex Dispersion.integrand insertion vp Spectral.prop
    rfl
  exact hs.trans (e.trans hm)

theorem approaches_iff (h : Physical P) (hd : OrderNine.lower P D) (p' p : Momentum)
    (V : Vertex) :
    Approaches (selected P D p' p) V ↔ Approaches (mixedVertex P D p' p) V := by
  have he (μ i j : Id) : (fun ε => selected P D p' p ε μ i j) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε => mixedVertex P D p' p ε μ i j) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ε he ht
    rw [prescription h hd p' p he ht]
  exact ⟨fun h μ i j => (h μ i j).congr' (he μ i j),
    fun h μ i j => (h μ i j).congr' (he μ i j).symm⟩

end QED.ChainPilot.Mixed
end
