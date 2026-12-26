/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenLayout
public import QED.ChainProof.SetECtProjValue
import QED.ChainProof.SetELinkFlow

/-!
# Removing the leading powers of all fermion counterterms leaves spanning rows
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

def kept : Finset (Fin n) := Finset.univ.filter fun i => κ (O.ord i.succ) ≠ .fermionCt
def energyRow (i : Fin n) : Fin L → ℤ := row d (.inl (O.line i))

include h in
theorem spans (ℓ : Fin L → Vec)
    (hy : ∀ i ∈ kept O, rowv (energyRow d O i) ℓ = 0) : ℓ = 0 := by
  let k := rowMom (row d) (external h) 0 0 ℓ
  have hc (v) : QED.TwoLoop.Routing.inflow k v = 0 := by
    have hv := isConserved_rowMom (h.balance d) h.boundary 0 0 ℓ v
    simpa [externalMomentum,k] using hv
  have hz (f : FermionLine C) (hf : κ f.1.1 ≠ .fermionCt) : k (.inl f) = 0 := by
    obtain ⟨i,rfl⟩ := O.hline.2 f
    rw [O.hhead] at hf
    simpa [k,rowMom,rowv,energyRow,Int.cast_smul_eq_zsmul] using
      hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
  funext i
  simpa [k,rowMom,photon_row] using
    setE_momenta_zero_of_retained_fermions_zero h.open_only k hc hz (.inr (d i))

include h in
/-- One additional power, in the norm of the *entire* tuple. -/
theorem spatial_growth : ∃ B > (0:ℝ), ∀ ℓ : Fin L → Vec,
    1 + ‖ℓ‖ ≤ B * ∏ i ∈ kept O, (1 + ‖rowv (energyRow d O i) ℓ‖) := by
  let R : (Fin L → Vec) →ₗ[ℝ] (kept O → Vec) :=
    { toFun x i := rowv (energyRow d O i.1) x
      map_add' := by
        intro x y
        funext i
        simp [rowv,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext i
        simp only [rowv,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  have hR : LinearMap.ker R = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x hx => h.spans d O x (fun i hi => congrFun hx ⟨i,hi⟩)
  obtain ⟨T,hT⟩ := R.exists_leftInverse_of_injective hR
  let A := T.toContinuousLinearMap
  refine ⟨1 + ‖A‖,by positivity,fun x => ?_⟩
  have ha := A.le_opNorm (R x)
  rw [show A (R x) = x from LinearMap.congr_fun hT x] at ha
  let w := fun i => 1 + ‖rowv (energyRow d O i) x‖
  have hw (i) : 1 ≤ w i := le_add_of_nonneg_right (norm_nonneg _)
  have hp := Finset.one_le_prod₀ (s:=kept O) fun i _ => hw i
  have hr : ‖R x‖ ≤ ∏ i ∈ kept O, w i := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hp)).2
    intro i
    apply (show ‖R x i‖ ≤ w i.1 from le_add_of_nonneg_left zero_le_one).trans
    have ht := Finset.one_le_prod₀ (s:=(kept O).erase i.1) fun j _ => hw j
    rw [← Finset.prod_erase_mul (kept O) w i.2]
    exact le_mul_of_one_le_left (zero_le_one.trans (hw i.1)) ht
  change _ ≤ _ * ∏ i ∈ kept O, w i
  nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg A)]

end Standard

end
end QED.OpenCatalogue.Routing
end
