/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOne.ChainRows
public import QED.ChainProof.HCCovConj
public import QED.ChainProof.SetAPauliLinkGen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mirror identity for a verified catalogue at any insertion count

Adapted from QED/ChainProof/HCCovConj.lean. The sign, loop count and
irreducibility proofs are supplied by the catalogue at the required order.
-/

@[expose] public section
open Complex Matrix Filter Topology
open QED.WickModel (Params Contraction externalMomentum IsOnePI loopCount fermionSign)
open QED.ChainProof QED.ChainProof.Conj QED.ChainProof.Inv QED.Dirac QED.TwoLoop.Relabel
namespace QED.ChainPilot.Words

variable {N n : ℕ} {κ : Fin N → Wick.VertexKind} (T : Catalogue n)
variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : QED.Lepton.Flavors F)

include T

theorem facts {C : Contraction 1 1 κ} (hC : VPChain.IsVPChain n C) :
    IsOnePI C ∧ loopCount C = N - n - 2 := by
  obtain ⟨R,_,π,hκ,h⟩ := complete T hC
  rw [← h,loopCount_relabelK _ _ _ R.onePI.2.1]
  exact ⟨(isOnePI_relabelK_iff _ _ _).mpr R.onePI,R.loops⟩

theorem cc_value {C : Contraction 1 1 κ} (hC : QED.VPChain.IsVPChain n C)
    (p' p : Fin 4 → ℝ) (a b μ : Fin 4) :
    QED.Lepton.contractionValue₂ P Φ (ccC C) (fun _ => -p) (fun _ => -p') (fun _ => p' - p)
        (fun _ => a) (fun _ => b) (fun _ => μ) =
      -(ccSign a * ccSign b) *
        QED.Lepton.contractionValue₂ P Φ C (fun _ => p') (fun _ => p) (fun _ => p' - p)
          (fun _ => ccIdx b) (fun _ => ccIdx a) (fun _ => μ) := by
  have hC' := isVPChain_ccC hC
  have h1 := (facts T hC).1
  have h2 := (facts T hC').1
  have hL : loopCount (ccC C) = loopCount C := by
    rw [(facts T hC').2,
      (facts T hC).2]
  have hsum : ∑ v, externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p' - p) v = 0 := by
    rw [QED.TwoLoop.Relabel.sum_externalMomentum h1.1]
    simp
  have := contractionValue₂_ccC P Φ C h1.1.1 (ne_fermionCt_of_isVPChain hC) h1.2.1 h2.2.1 hL
    (fun _ => p') (fun _ => p) (fun _ => p' - p) hsum (fun _ => ccIdx b) (fun _ => ccIdx a)
    (fun _ => μ)
  simp only [ccIdx_ccIdx, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, pow_one,
    ccSign_ccIdx] at this
  rw [show (fun _ : Fin 1 => -p) = -fun _ : Fin 1 => p from rfl,
    show (fun _ : Fin 1 => -p') = -fun _ : Fin 1 => p' from rfl, this]
  ring

open scoped Classical in
/-- **Charge conjugation of the chain vertex** at fixed `ε`, for all momenta:
`V(-p, -p')_{ab} = -c(a) c(b) V(p', p)_{p(b) p(a)}`, i.e. `C V(p', p)ᵀ C = -V(-p, -p')`. -/
theorem cc_vertex (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    QED.VPChain.vertexChain n P Φ (-p) (-p') μ a b =
      -(ccSign a * ccSign b) * QED.VPChain.vertexChain n P Φ p' p μ (ccIdx b) (ccIdx a) := by
  simp only [QED.VPChain.vertexChain, Matrix.of_apply, QED.Lepton.onePIFamilyFunction₂]
  have hk : (fun _ : Fin 1 => -p - -p') = fun _ => p' - p := by
    funext _
    abel
  rw [hk]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun κ _ => ?_
  refine Finset.sum_nbij' ccC ccC ?_ ?_ (fun C _ => ccC_ccC C) (fun C _ => ccC_ccC C) ?_
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    have h := isVPChain_ccC hC.2
    exact ⟨(facts T h).1, h⟩
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    have h := isVPChain_ccC hC.2
    exact ⟨(facts T h).1, h⟩
  · intro C hC
    have hC2 := (Finset.mem_filter.mp hC).2.2
    have hD := isVPChain_ccC hC2
    have hsign : fermionSign (ccC C) = fermionSign C := by
      simp only [fermionSign, ccC_fst, Equiv.Perm.sign_inv]
    have hv := cc_value T P Φ (C := ccC C) hD p' p a b μ
    rw [ccC_ccC] at hv
    rw [hsign, hv]
    ring

theorem mirror (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    chargeConj * (QED.VPChain.vertexChain n P Φ p' p μ)ᵀ * chargeConj =
      chir * QED.VPChain.vertexChain n P Φ p p' μ * chir := by
  ext a b
  rw [QED.TwoLoop.LimitMirror.chargeConj_transpose_apply, chir_mul_mul_chir_apply]
  have h1 := cc_vertex T P Φ p' p μ a b
  have h2 := vertexChain_neg P Φ n p p' μ a b
  rw [h1] at h2
  linear_combination -h2


theorem mirror_limit : IsMirrorRel P.m (VPChain.IsVertexChainLimit n P Φ) := by
  intro p' p _ V W hV hW μ
  apply chargeConj_lim_eq_of_eventually
    (X := fun ε => VPChain.vertexChain n {P with ε} Φ p' p μ)
    (Y := fun ε => VPChain.vertexChain n {P with ε} Φ p p' μ)
    (hV μ) (hW μ)
  exact Eventually.of_forall fun ε => mirror T {P with ε} Φ p' p μ

end QED.ChainPilot.Words
end
