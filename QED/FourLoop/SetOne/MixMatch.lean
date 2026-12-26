/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixInput
public import QED.FourLoop.Statement.KsSecond
import QED.GradedProof.LevelOnePhoton
import QED.LeptonProof.EmbedRelabel
import QED.WickModel.TwoPointClassification
import QED.GradedProof.VP2Weights

/-!
# Combining all input rows at positive prescription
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

theorem dot_neg (k : Momentum) : Minkowski.dot (-k) (-k) = Minkowski.dot k k := by
  simp [Minkowski.dot]

theorem vp_neg_one (h : Physical P) (hd : OrderNine.lower P D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (k : Momentum) : vp P D 1 P.ε (-k) = vp P D 1 P.ε k := by
  obtain ⟨_,_,_,_,eq⟩ := h.simple hd
  rw [eq _ he ht,eq _ he ht]
  funext a b
  simp only [VPHalfAtAssembly.vpT,dot_neg,Pi.neg_apply,neg_mul_neg]

theorem vp_neg_two (h : Physical P) (hd : OrderNine.lower P D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (k : Momentum) : vp P D 2 P.ε (-k) = vp P D 2 P.ε k := by
  obtain ⟨_,eq⟩ := h.spectrum hd
  rw [eq _ he ht,eq _ he ht]
  funext a b
  simp only [Dispersion.gap, Nat.sub_self,pow_zero,Dispersion.Pair.tensor_apply,dot_neg,
    Pi.neg_apply,ofReal_neg,mul_neg,neg_mul,neg_neg]

theorem first_sum (h : Physical P) (hd : OrderNine.lower P D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (k : Momentum) (a : Duo) :
    ∑ i, input P D k (first i) a = vp P D 1 P.ε k a.1 a.2 := by
  rw [← vp_neg_one h hd he ht]
  let Y := update₃ P D
  unfold vp vacuumPolarizationPart
  rw [show 2*1 = 2 from rfl,GradedProof.onePIPart_two_photon]
  change _ = (1/I) * Lepton.onePIFunction₂ { Y with ε:=P.ε } (Lepton.leptonFlavors Y noHeavy)
    0 2 2 ![] ![] ![-k,-(-k)] ![] ![] ![a.1,a.2]
  rw [Lepton.Proof.onePIFunction₂_leptonFlavors_zero_polarization,
    onePIFunction_vacuumPolarization,Fin.sum_univ_three]
  change input P D k .bubble a + input P D k (.tree 0 0) a + input P D k (.tree 0 1) a =
    (1/I) * (-I * (((P.e^2 * D.d₃ 0) * (Minkowski.dot (-k) (-k) *
      Minkowski.metric a.1 a.2 - (-k) a.1 * (-k) a.2) : ℝ) : ℂ) +
    energyFirstIntegral (fun q => vacuumPolarizationIntegrand P P.ε (-k) q a.1 a.2))
  rw [input_bubble,input_tree,input_tree]
  simp only [ctTerm,photonCtFactor,dot_neg,Pi.neg_apply,neg_mul_neg]
  ring

theorem second_sum (h : Physical P) (hd : OrderNine.lower P D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (k : Momentum) (a : Duo) :
    ∑ i, input P D k (second i) a = vp P D 2 P.ε k a.1 a.2 := by
  rw [← vp_neg_two h hd he ht,vp,vacuumPolarizationPart_two_eq]
  have s9 (f : Piece → ℂ) :
      ∑ i, f (second i) = f .VA + (f .VB + (f .VC + (f .G0 + (f .G1 +
        (f .F0 + (f .F1 + (f (.tree 1 0) + f (.tree 1 1)))))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [s9 (fun A => input P D k A a),input_VA _ _ _ he.ne',input_VB _ _ _ he.ne',
    input_VC _ _ _ he.ne',input_G0,input_G1,input_F0,input_F1,input_tree,input_tree]
  simp only [ctTerm,photonCtFactor,dot_neg,Pi.neg_apply,neg_mul_neg,one_div,Complex.inv_I]
  ring_nf!
  rw [Complex.I_sq]
  ring

end QED.ChainPilot.Mixed
end
