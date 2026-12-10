/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.FurryRevGraph
public import QED.Frozen.TwoLoop.PsiMomentum
public import QED.Frozen.TwoLoop.PhotonMomentum
import QED.ChainProof.GradedMirrorGraph

/-!
# Vertex momenta under closed-cycle reversal

External attachments and photon momenta are fixed. At an open-cycle fermion vertex
the incoming fermion momentum is fixed. At a closed-loop fermion counterterm vertex
it is negated, by conservation and the absence of a photon field at that vertex.
-/

public section

open QED.WickModel
open QED.TwoLoop.Routing
open QED.ChainProof.GradedMirror
  (psiMomentum₂_eq_sum inflow_of_fermionCt externalMomentum_of_fermionCt)

namespace QED.TotalProof

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
  {C : Contraction nf nA κ}

theorem not_onClosedLoop_of_from_external {t : Wick.FermionVertex κ} {i : Fin nf}
    (h : C.1.1 (.inl i) = .inr t) : ¬ onClosedLoop C (.inr t) := by
  rw [← h, onClosedLoop_apply_iff]
  exact not_onClosedLoop_inl C i

theorem not_onClosedLoop_of_to_external {t : Wick.FermionVertex κ} {i : Fin nf}
    (h : C.1.1 (.inr t) = .inl i) : ¬ onClosedLoop C (.inr t) := by
  rw [← onClosedLoop_apply_iff C (.inr t), h]
  exact not_onClosedLoop_inl C i

/-- External momenta are unchanged at every vertex. -/
theorem externalMomentum_revLoops (C : Contraction nf nA κ) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (v : Fin N) :
    externalMomentum (revLoops C) pOut pIn kIn v = externalMomentum C pOut pIn kIn v := by
  simp only [externalMomentum, revLoops_apply_eq_inl_iff, revLoops_apply_inl, revLoops_snd]
  rfl

theorem photonMomentum_revLoops (C : Contraction nf nA κ) (kIn : Fin nA → Fin 4 → ℝ)
    (k' : Line (revLoops C) → Fin 4 → ℝ) :
    photonMomentum₂ (revLoops C) kIn k' = photonMomentum₂ C kIn ((corrRevLoops C).pull k') := rfl

open scoped Classical in
theorem psiMomentum_revLoops_open (pIn : Fin nf → Fin 4 → ℝ)
    (k' : Line (revLoops C) → Fin 4 → ℝ) (t : Wick.FermionVertex κ)
    (ht : ¬ onClosedLoop C (.inr t)) :
    psiMomentum₂ (revLoops C) pIn k' t = psiMomentum₂ C pIn ((corrRevLoops C).pull k') t := by
  rw [psiMomentum₂_eq_sum, psiMomentum₂_eq_sum]
  simp only [revLoops_apply_eq_inl_iff]
  congr 1
  rw [← Equiv.sum_comp (fermEquivRevLoops C)]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (if (revFermLine f).1 = t then k' (.inl (revFermLine f)) else 0) = _
  by_cases hf : onClosedLoop C (.inr f.1)
  · have hft : f.1 ≠ t := fun e => ht (e ▸ hf)
    have htail : f.tail ≠ t := fun e => ht (e ▸ (onClosedLoop_tail_iff f).mpr hf)
    simp only [revFermLine_val_of_closed f hf, hft, htail, ite_false]
  · rw [revFermLine_val_of_open f hf, pull_revLoops_inl_open k' f hf]

open scoped Classical in
theorem psiMomentum_revLoops_closed_ct (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (k' : Line (revLoops C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevLoops C).pull k'))
    (t : Wick.FermionVertex κ) (hc : onClosedLoop C (.inr t)) (ht : κ t.1 = .fermionCt) :
    psiMomentum₂ (revLoops C) pIn k' t =
      -psiMomentum₂ C pIn ((corrRevLoops C).pull k') t := by
  let k := (corrRevLoops C).pull k'
  have hex₁ (i : Fin nf) : C.1.1 (.inr t) ≠ .inl i :=
    fun h => not_onClosedLoop_of_to_external h hc
  have hex₂ (i : Fin nf) : C.1.1 (.inl i) ≠ .inr t :=
    fun h => not_onClosedLoop_of_from_external h hc
  have hk' := hk t.1
  rw [inflow_of_fermionCt C k t ht, externalMomentum_of_fermionCt C pOut pIn kIn t ht] at hk'
  simp only [hex₁, hex₂, ite_false, Finset.sum_const_zero, sub_zero, add_zero, sub_eq_zero] at hk'
  rw [psiMomentum₂_eq_sum, psiMomentum₂_eq_sum]
  simp only [revLoops_apply_eq_inl_iff, hex₁, ite_false, Finset.sum_const_zero, add_zero]
  change (∑ f : FermionLine (revLoops C), if f.1 = t then k' (.inl f) else 0) =
    -(∑ f : FermionLine C, if f.1 = t then k (.inl f) else 0)
  rw [hk', ← Equiv.sum_comp (fermEquivRevLoops C), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (if (revFermLine f).1 = t then k' (.inl (revFermLine f)) else 0) = _
  by_cases hf : onClosedLoop C (.inr f.1)
  · rw [revFermLine_val_of_closed f hf]
    dsimp only [k]
    rw [pull_revLoops_inl_closed k' f hf]
    split_ifs <;> simp
  · have hft : f.1 ≠ t := fun e => hf (e.symm ▸ hc)
    have htail : f.tail ≠ t := fun e => hf ((onClosedLoop_tail_iff f).mp (e.symm ▸ hc))
    simp only [revFermLine_val_of_open f hf, hft, htail, ite_false, neg_zero]

end QED.TotalProof

end
