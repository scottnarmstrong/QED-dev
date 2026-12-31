module

public import QED.FourLoop.MuonTau.ReduceIa.Tensor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OneLoop QED.ChainProof QED.ChainProof.HCValue
open QED.ChainPilot QED.ChainPilot.Words QED.ChainPilot.Spectral QED.ChainPilot.Spectral.Path
open QED.ChainProof.Enum
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.GradedProof.X2 (hmParams)
open QED.TwoLoop.NestedVP QED.TwoLoop.Insertion
open QED.ChainProof.HCBB2

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The actual representative row with the full flavour data and the installed photon
counterterm. -/
def flavorRow (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (r : Row Eight.table) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j =>
    (1/I) * ((fermionSign (repAt Eight.table r).rep : ℂ) *
      Lepton.contractionValue₂ { hmParams P D with ε } (leptonFlavors P H)
        (repAt Eight.table r).rep (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => i) (fun _ => j) (fun _ => μ))

/-- Sum the verified representatives using the factorial cancellation of the catalogue. -/
theorem flavorRow_sum (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Vec) (ε : ℝ) :
    Graded.familyVertex { P with ε } (leptonFlavors P H) D Family.Ia.select 9 p' p =
      ∑ r : Row Eight.table, flavorRow P H D r p' p ε := by
  funext μ
  ext i j
  rw [ia_familyVertex, vertex_eq Eight.table, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [Row, Fintype.sum_sigma, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rfl

/-- The nested row and its effective scalar tensor are equal at positive prescription. -/
theorem flavorRow_eq (hp : Physical P H) (hc : Family.Ia.convergent P H D)
    (r : Row Eight.table) (p' p : Vec) {ε : ℝ} (hε : 0 < ε) :
    flavorRow P H D r p' p ε =
      integrated P (wordMetric hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev))
        (wordLong hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev)) p' p ε := by
  obtain ⟨k,d,S,X,hk,hfit,h⟩ := checked r
  change Fits S (key Eight.table r ∘ Fin.rev) at hfit
  let R := repAt Eight.table r
  let Q : Params := { hmParams P D with ε }
  have hl : loopCount R.rep = k+1 := R.loops.trans (by omega)
  have hs : fermionSign R.rep = (-1)^k := R.sign.trans (congrArg ((-1 : ℤ)^·) (by omega))
  have hC : IsOnePI R.rep ∧ VPChain.IsVPChain 3 R.rep :=
    ⟨R.onePI, (isVPChain_iff 3 _).mpr ⟨_, R.body⟩⟩
  funext μ
  ext i j
  simp only [flavorRow, integrated, Matrix.of_apply]
  refine congrArg ((1/I)*·) ?_
  rw [h.flavor_value (leptonFlavors P H) hl hs Q rfl]
  change TwoLoop.jointEnergyFirstIntegral (k+1) (flavorRaw Q (leptonFlavors Q H) S p' p μ i j) = _
  rw [flavor_nested Q H (fermions_hmParams (D := D) hp ε) hε S p' p μ i j
    (ia_routed_joint h hl hC hc p' p μ i j hε)]
  have he (q : Vec) :
      (∑ u, ∑ v, ∑ a : Assign, coef Q u v a * (outerPart Q p' p q μ i j u v
        (a ∘ S.ct) * flavorDone Q H (a ∘ S.bubble) q)) =
      wordLine hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev) p' p ε q μ i j := by
    unfold wordLine
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [wordTensor_product hp hfit D hε a q, ← show prop Q Q.ε q = prop P ε q from rfl,
      strand_eq, coef, outerPart]
    unfold spinor
    change _ = kap Q.e * _ * _ * _
    simp only [show Q.m = P.m from rfl, show Q.ε = ε from rfl,
      show ({ hmParams P D with ε } : Params) = Q from rfl]
    ring
  simp_rw [he, wordLine_entry]
  exact energyFirstIntegral_neg_eq_self (fun q => entry P
    (wordMetric hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev))
    (wordLong hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev)) p' p ε q μ i j)

theorem wordKernel_rev (P : Params) (H : Fin n → HeavyLepton) (δ : ℝ) (w : Word) :
    wordKernel P H δ (w ∘ Fin.rev) = wordKernel P H δ w := by
  funext s
  simp only [wordKernel, Fin.prod_univ_three, Function.comp_apply]
  have h0 : Fin.rev (0 : Fin 3) = 2 := rfl
  have h1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have h2 : Fin.rev (2 : Fin 3) = 0 := rfl
  rw [h0, h1, h2]
  ring

/-- Each selected row has its verified one-loop projection with the full flavour word kernel. -/
theorem flavorRow_results (hp : Physical P H) (hc : Family.Ia.convergent P H D)
    (r : Row Eight.table) :
    Results P (flavorRow P H D r) (wordKernel P H (hmParams P D).δ₃ (key Eight.table r)) := by
  rw [← wordKernel_rev]
  exact (word_results hp (hmParams P D).δ₃ (key Eight.table r ∘ Fin.rev)).congr
    fun p' p _ ε hε => (flavorRow_eq hp hc r p' p hε).symm

end QED.FourLoop.MuonTau
end
end
