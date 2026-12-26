/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtNumLinkAmp, for vertex-dependent parameters.
-/
module


public import QED.FourLoop.OpenLine.OpenSpinSum

/-!
# The finite matrix integrand for all counterterm levels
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
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Levels
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
variable (O : OpenData C L) (g : Graded.Grading κ)
theorem collapse (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      (∏ c, (1 / I) * photonScalar P.mγ P.Λ P.ε (k (.inr (O.phot c)))) *
      ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        lineProd n (fun i => vtxM (localParams P Φ D g (O.ord i)) (κ (O.ord i)) (O.lab (μ 0) r (O.ord i))
            (OpenData.prev (pIn 0) (fun i => k (.inl (O.line i))) i))
          (fun i => (1 / I) • QED.OneLoop.electronPropagator (Φ.mass Φ.openLine) P.ε (k (.inl (O.line i))))
          (αOut 0) (βIn 0) := by
  classical
  rw [spin_sum P Φ D O g]
  have h1 : ∀ lor : Wick.PhotonSlot κ → Fin 4, (∏ g : PhotonLine C, (1 / I) *
      QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr g)) (lor g.1) (lor g.head)) =
      ∏ c, ((1 / I) * photonScalar P.mγ P.Λ P.ε (k (.inr (O.phot c)))) *
        ((Minkowski.metric (lor (O.phot c).1) (lor (O.phot c).head) : ℝ) : ℂ) := by
    intro lor
    rw [← (Equiv.ofBijective _ O.hphot).prod_comp]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [QED.TwoLoop.Insertion.photonPropagator_eq_metric_mul, Equiv.ofBijective_apply]
    ring
  simp only [h1]
  rw [O.sum_lorentz _ _ fun lor => lineProd n (fun i => vMat (localParams P Φ D g (O.ord i)) κ lor (psiMomentum₂ C pIn k)
    (O.ord i)) (fun i => (1 / I) • QED.OneLoop.electronPropagator (Φ.mass Φ.openLine) P.ε (k (.inl (O.line i))))
    (αOut 0) (βIn 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 3
  funext i
  rw [vMat_eq_vtxM (localParams P Φ D g (O.ord i)) _ _ _ (O.hκ _) (O.lab (μ 0) r (O.ord i)) fun a ha => by rw [ha]]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h := O.h0
    unfold vtxM
    split <;> simp_all
  · have h : (⟨O.ord i.succ, O.hκ _⟩ : Wick.FermionVertex κ) = (O.line i).1 :=
      Subtype.ext (O.hhead i).symm
    rw [h, psiMomentum₂_line]
    rfl


open SetANest

theorem ordered_formula (h : Standard C) (d : Fin L ≃ PhotonLine C) (ε : ℝ)
    (ℓ : Fin L → Vec) (p' p : Vec) (μ : Lor) :
    entry (h.routing d) {P with ε:=ε} Φ D g ℓ p' p μ =
      Motion.ordered O (Index.physical P Φ) (localParams P Φ D g) (row d) (external h) ε ℓ p' p μ := by
  ext i j
  simp only [entry,routedIntegrand,Matrix.of_apply,collapse {P with ε:=ε} Φ D O g,
    Motion.ordered]
  have he (v : Fin (n+1)) (r : Wick.VertexKind) :
      vtxM (localParams {P with ε:=ε} Φ D g v) r = vtxM (localParams P Φ D g v) r := by
    cases r <;> rfl
  simp only [he]
  rfl

end Levels

end
end QED.OpenCatalogue.Routing
end
