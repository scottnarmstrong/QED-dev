/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixIdentity

/-!
# An enclosure for a second contribution of the frozen order-nine Wick expansion

The selector is defined by a disjoint union of relabeling orbits. All
counterterms through order two are quantified over, including existence.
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

theorem mixed_value (he : P.e ≠ 0) (hm : 0 < P.m) : VertexValue selected P mixed := by
  intro η hη
  apply Cutoffs.zip (physical he hm) (KS.nested he hm η hη)
  rintro X _ _ ⟨hX,_⟩ ⟨he,hh⟩
  refine ⟨he,fun D hD => ?_⟩
  obtain ⟨Q,hQ,h⟩ := hh D hD
  refine ⟨Q,hQ,fun p' p hs => ?_⟩
  simp only [approaches_iff hX hD p' p]
  exact h p' p hs

theorem mixed_block : Block selected mixed :=
  KS.block fun _ => mixed_value

theorem certified_mixed_class (he : P.e ≠ 0) (hm : 0 < P.m) :
    (∃! A : ℝ, VertexValue selected P A) ∧
    ∀ A, VertexValue selected P A →
      (0.01532528290201293 < A ∧ A < 0.01532528290201343) ∧ Block selected A := by
  have h := mixed_value he hm
  refine ⟨⟨_,h,fun _ hu => hu.unique hm h⟩,fun A hA => ?_⟩
  rw [hA.unique hm h]
  exact ⟨KS.enclosure,mixed_block⟩

end QED.ChainPilot.Mixed
end
