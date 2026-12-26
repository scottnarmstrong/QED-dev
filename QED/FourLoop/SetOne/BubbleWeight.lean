/-
Released under Apache 2.0.
-/
module

public import QED.ChainProof.RepsIntBBJoint
import Mathlib.MeasureTheory.Integral.Pi

/-!
# An integrable bound for any number of independent bubbles

The translated bubble momenta all involve the *same* photon. Integrate all
bubble momenta first in the positive majorant. Its inner integral is
constant in the shift. No factor of 2^n in the number of proof cases.
-/

@[expose] public section
open MeasureTheory QED.ChainProof.RepsIntBB
namespace QED.ChainPilot.Energy

abbrev Vec := Fin 4 → ℝ
abbrev Spatial := Fin 3 → ℝ
abbrev Mom := Fin 4 → ℂ

noncomputable def shift (k q : Vec) := jb 5 (q+k) + jb 5 q
noncomputable def weight (n : ℕ) (ℓ : Fin (n+1) → Vec) :=
  jb 5 (ℓ 0) * ∏ i : Fin n, shift (ℓ 0) (ℓ i.succ)

theorem shift_nonneg (k q : Vec) : 0 ≤ shift k q :=
  add_nonneg (jb_nonneg _ _) (jb_nonneg _ _)

theorem shift_integrable (k : Vec) : Integrable (shift k) :=
  ((integrable_jb (by decide : 5 ≤ 5)).comp_add_right k).add (integrable_jb (by decide))

theorem critical (k : Vec) (n : ℕ) :
    (∫ q : Fin n → Vec, ∏ i, shift k (q i)) = ((∫ q, jb 5 q) + (∫ q, jb 5 q)) ^ n := by
  have h := integrable_jb (by decide : 5 ≤ 5)
  rw [volume_pi,integral_fintype_prod_eq_prod (fun _ : Fin n => shift k)]
  simp only [shift, integral_add (h.comp_add_right k) h, integral_add_right_eq_self,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem weight_int (n : ℕ) : Integrable (weight n) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Vec) 0).symm
  rw [← e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  let f : Vec × (Fin n → Vec) → ℝ := fun x => jb 5 x.1 * ∏ i, shift x.1 (x.2 i)
  have he : weight n ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec) 0).symm = f := by
    funext x
    simp [weight,f,MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [he]
  have hf : Continuous f := by
    have hj : Continuous (jb 5) := by
      unfold jb
      exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
    unfold f shift
    exact (hj.comp continuous_fst).mul (continuous_finsetProd _ fun i _ =>
      (hj.comp (by fun_prop)).add (hj.comp (by fun_prop)))
  change Integrable f ((volume : Measure Vec).prod volume)
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun k => ?_,?_⟩
  · exact (Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure Vec))
      (f := fun _ => shift k) fun _ => shift_integrable k).const_mul (jb 5 k)
  · refine ((integrable_jb (by decide : 5 ≤ 5)).mul_const
      (((∫ q, jb 5 q) + (∫ q, jb 5 q)) ^ n)).congr (Filter.Eventually.of_forall fun k => ?_)
    have hpos (q : Fin n → Vec) : 0 ≤ f (k,q) :=
      mul_nonneg (jb_nonneg _ _) (Finset.prod_nonneg fun _ _ => shift_nonneg _ _)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _), f,integral_const_mul,critical]

noncomputable def axis (x : ℝ) := ((1+|x|)^2)⁻¹
noncomputable def energyBound (n : ℕ) (τ : Fin (n+1) → ℝ) := ∏ i, axis (τ i)
theorem energyBound_int (n : ℕ) : Integrable (energyBound n) :=
  Integrable.fintype_prod (μ := fun _ : Fin (n+1) => (volume : Measure ℝ))
    (f := fun _ => axis) fun _ => integrable_inv_one_add_abs_pow (by decide)

end QED.ChainPilot.Energy
end
