/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSpan
import QED.ChainProof.SetELinkPowerCount
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Fixed-regulator power counting in any number of photon variables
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Standard
variable (h : Standard C) (d : Fin L ≃ PhotonLine C) (O : OpenData C L)

theorem photon_rowv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L → E) (c : Fin L) : rowv (row d (.inr (d c))) ℓ = ℓ c := by
  simp [rowv,photon_row]

def eDen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L → E) := ∏ i ∈ kept O, (1 + ‖rowv (energyRow d O i) ℓ‖)

def pDecay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L → E) := ∏ c, ((1 + ‖ℓ c‖)^4)⁻¹

variable (Q : Params) (side : Fin n → Bool)
theorem factor_maj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : O.phot = d) (ℓ : Fin L → E) :
    (projLines O Q (row d) side).maj (projDeg κ O) ℓ = pDecay ℓ * (eDen d O ℓ)⁻¹ := by
  unfold ProjLines.maj
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool,projLines,
    Sum.elim_inl,Sum.elim_inr,ho,photon_rowv,projDeg,Pi.zero_apply,pow_zero,one_mul]
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact Finset.prod_congr rfl fun i _ => by field_simp
  · rw [eDen,kept,Finset.prod_filter,← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold energyRow
    by_cases hk : κ (O.ord i.succ) = .fermionCt <;> simp [hk] <;> field_simp

theorem one_le_eDen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L → E) : 1 ≤ eDen d O ℓ :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (norm_nonneg _)

theorem energy_bound : Integrable (pDecay (L:=L) (E:=ℝ)) := by
  have h1 : Integrable fun x : ℝ => ((1+‖x‖)^4)⁻¹ := by
    refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 4) (by norm_num)).congr
      (.of_forall fun x => ?_)
    simp only
    rw [Real.rpow_neg (by positivity)]
    norm_num
  exact Integrable.fintype_prod fun _ => h1

theorem aesm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] :
    AEStronglyMeasurable ((projLines O Q (row d) side).maj (projDeg κ O) (E:=E)) volume := by
  unfold ProjLines.maj
  refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ => ?_)
  have := continuous_rowv (E := E) ((projLines O Q (row d) side).row i)
  exact ((continuous_const.add this.norm).pow _).mul
    (((continuous_const.add this.norm).pow 2).inv₀ fun ℓ =>
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')

include h in
theorem power (ho : O.phot = d) (hl : 0 < L) :
    (projLines O Q (row d) side).PowerCount (projDeg κ O) := by
  constructor
  · refine energy_bound.mono' (aesm d O Q side) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (ProjLines.maj_nonneg ..),factor_maj d O Q side ho]
    exact mul_le_of_le_one_right (by unfold pDecay; positivity)
      (inv_le_one_of_one_le₀ (one_le_eDen d O x))
  · obtain ⟨B,hB,hb⟩ := h.spatial_growth d O
    refine ((integrable_setE_photonPowerCount hl le_rfl).const_mul B).mono' (aesm d O Q side)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (ProjLines.maj_nonneg ..),factor_maj d O Q side ho]
    change _ ≤ B * (pDecay x * (1+‖x‖)⁻¹)
    rw [mul_left_comm B]
    apply mul_le_mul_of_nonneg_left _ (by unfold pDecay; positivity)
    have he := zero_lt_one.trans_le (one_le_eDen d O x)
    field_simp
    rw [mul_comm]
    exact hb x

end Standard

end
end QED.OpenCatalogue.Routing
end
