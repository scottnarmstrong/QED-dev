/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCuts

/-!
# Every open contraction in photon coordinates

Only the order and number of the photons are fixed by a choice of
enumeration. Arbitrary counterterm gradings are allowed.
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetANest

variable {F : Type} [Fintype F] [DecidableEq F]

def factor (L : ℕ) := (((2*π)^(4*L):ℝ):ℂ)⁻¹

def entry (R : Rows C L) (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (g : Graded.Grading κ) (ℓ : Fin L → Vec) (p' p : Vec) (μ : Lor) : Matrix Lor Lor ℂ :=
  Matrix.of fun i j =>
    routedIntegrand P Φ D C g L (fun _ => p) (fun _ => p'-p) (rowMom R.row R.ext p p' ℓ)
      (fun _ => i) (fun _ => j) (fun _ => μ)

namespace Standard
variable (h : Standard C) (d : Fin L ≃ PhotonLine C) (P : Params)
  (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (g : Graded.Grading κ)
  (p' p : Vec) (μ i j : Lor)
include h

theorem joint (hε : 0 < P.ε) :
    jointEnergyFirstIntegrable L fun ℓ => entry (h.routing d) P Φ D g ℓ p' p μ i j :=
  (h.routing d).change_integrable p p' (fun k =>
      routedIntegrand P Φ D C g L (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ))
    (jointEnergyFirstIntegrable_openLine_graded P Φ D g hε h.open_only h.one.1 h.one.2.1
      _ _ _ _ _ _ _)

theorem value :
    Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p'-p)
      (fun _ => i) (fun _ => j) (fun _ => μ) =
      jointEnergyFirstIntegral L fun ℓ => entry (h.routing d) P Φ D g ℓ p' p μ i j := by
  unfold Graded.contractionValue
  have hm : factor (loopCount C) = factor L := congrArg factor (h.routing d).count
  change (jointEnergyFirstIntegral _ (fun ℓ => factor (loopCount C) * _)) = _
  simp only [hm]
  exact (h.routing d).change_integral p p' (fun k =>
    routedIntegrand P Φ D C g L (fun _ => p) (fun _ => p'-p) k
      (fun _ => i) (fun _ => j) (fun _ => μ))

theorem uniform (k : ℕ) (ℓ : Fin L → Vec) :
    entry (h.routing d) P Φ D (fun _ => k) ℓ p' p μ =
    linkIntegrand (ctParamsLevel P Φ D k) C (row d) (external h) ℓ p' p μ := by
  ext i j
  simp only [entry,linkIntegrand,routedIntegrand,Matrix.of_apply,
    regulatedAmplitude_eq_ctLevel P Φ D C h.cyc k,
    Insertion.regulatedAmplitude₂_eq_zeroFlavoring _ h.cyc]
  rfl

def numbering : Fin (loopCount C) ≃ PhotonLine C :=
  (Fintype.equivFinOfCardEq h.n_photons).symm

end Standard

/-- The ordered list already in the original enumeration. No dimension
or sum order is changed between different entries. -/
def loaded {K : ℕ} (hK : 0 < K) (P : Params) (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (p' p : Vec) (μ i j : Lor)
    (r : {R // R ∈ entries K (n+1)}) : ℂ :=
  let h := standard_of_entry hK r.1 r.2
  jointEnergyFirstIntegral (loopCount r.1.rep) fun ℓ =>
    entry (h.routing h.numbering) P Φ D r.1.grad ℓ p' p μ i j

theorem every_term {K : ℕ} (hK : 0 < K) (P : Params) (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (p' p : Vec) (μ i j : Lor) (hε : 0 < P.ε)
    (r : {R // R ∈ entries K (n+1)}) :
    let h := standard_of_entry hK r.1 r.2
    jointEnergyFirstIntegrable (loopCount r.1.rep)
      (fun ℓ => entry (h.routing h.numbering) P Φ D r.1.grad ℓ p' p μ i j) ∧
    Graded.contractionValue P Φ D r.1.rep r.1.grad
      (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ) =
        loaded hK P Φ D p' p μ i j r := by
  let h := standard_of_entry hK r.1 r.2
  exact ⟨h.joint _ P Φ D _ p' p μ i j hε,h.value _ P Φ D _ p' p μ i j⟩

end
end QED.OpenCatalogue.Routing
end
