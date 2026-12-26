/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevMomentum.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.FourLoop.Roster.CycleRevGraph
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

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
  {C : Contraction nf nA κ}

theorem not_onSelected_of_from_external {t : Wick.FermionVertex κ} {i : Fin nf}
    (h : C.1.1 (.inl i) = .inr t) : ¬ onSelected C (.inr t) := by
  rw [← h, onSelected_apply_iff]
  exact not_onSelected_inl C i

theorem not_onSelected_of_to_external {t : Wick.FermionVertex κ} {i : Fin nf}
    (h : C.1.1 (.inr t) = .inl i) : ¬ onSelected C (.inr t) := by
  rw [← onSelected_apply_iff C (.inr t), h]
  exact not_onSelected_inl C i

/-- External momenta are unchanged at every vertex. -/
theorem externalMomentum_revOne (C : Contraction nf nA κ) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (v : Fin N) :
    externalMomentum (revOne C) pOut pIn kIn v = externalMomentum C pOut pIn kIn v := by
  simp only [externalMomentum, revOne_apply_eq_inl_iff, revOne_apply_inl, revOne_snd]
  rfl

theorem photonMomentum_revOne (C : Contraction nf nA κ) (kIn : Fin nA → Fin 4 → ℝ)
    (k' : Line (revOne C) → Fin 4 → ℝ) :
    photonMomentum₂ (revOne C) kIn k' = photonMomentum₂ C kIn ((corrRevOne C).pull k') := rfl

open scoped Classical in
theorem psiMomentum_revOne_open (pIn : Fin nf → Fin 4 → ℝ)
    (k' : Line (revOne C) → Fin 4 → ℝ) (t : Wick.FermionVertex κ)
    (ht : ¬ onSelected C (.inr t)) :
    psiMomentum₂ (revOne C) pIn k' t = psiMomentum₂ C pIn ((corrRevOne C).pull k') t := by
  rw [psiMomentum₂_eq_sum, psiMomentum₂_eq_sum]
  simp only [revOne_apply_eq_inl_iff]
  congr 1
  rw [← Equiv.sum_comp (fermEquivRevOne C)]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (if (revFermLine f).1 = t then k' (.inl (revFermLine f)) else 0) = _
  by_cases hf : onSelected C (.inr f.1)
  · have hft : f.1 ≠ t := fun e => ht (e ▸ hf)
    have htail : f.tail ≠ t := fun e => ht (e ▸ (onSelected_tail_iff f).mpr hf)
    simp only [revFermLine_val_of_closed f hf, hft, htail, ite_false]
  · rw [revFermLine_val_of_open f hf, pull_revOne_inl_open k' f hf]

open scoped Classical in
theorem psiMomentum_revOne_closed_ct (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (k' : Line (revOne C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevOne C).pull k'))
    (t : Wick.FermionVertex κ) (hc : onSelected C (.inr t)) (ht : κ t.1 = .fermionCt) :
    psiMomentum₂ (revOne C) pIn k' t =
      -psiMomentum₂ C pIn ((corrRevOne C).pull k') t := by
  let k := (corrRevOne C).pull k'
  have hex₁ (i : Fin nf) : C.1.1 (.inr t) ≠ .inl i :=
    fun h => not_onSelected_of_to_external h hc
  have hex₂ (i : Fin nf) : C.1.1 (.inl i) ≠ .inr t :=
    fun h => not_onSelected_of_from_external h hc
  have hk' := hk t.1
  rw [inflow_of_fermionCt C k t ht, externalMomentum_of_fermionCt C pOut pIn kIn t ht] at hk'
  simp only [hex₁, hex₂, ite_false, Finset.sum_const_zero, sub_zero, add_zero, sub_eq_zero] at hk'
  rw [psiMomentum₂_eq_sum, psiMomentum₂_eq_sum]
  simp only [revOne_apply_eq_inl_iff, hex₁, ite_false, Finset.sum_const_zero, add_zero]
  change (∑ f : FermionLine (revOne C), if f.1 = t then k' (.inl f) else 0) =
    -(∑ f : FermionLine C, if f.1 = t then k (.inl f) else 0)
  rw [hk', ← Equiv.sum_comp (fermEquivRevOne C), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (if (revFermLine f).1 = t then k' (.inl (revFermLine f)) else 0) = _
  by_cases hf : onSelected C (.inr f.1)
  · rw [revFermLine_val_of_closed f hf]
    dsimp only [k]
    rw [pull_revOne_inl_closed k' f hf]
    split_ifs <;> simp
  · have hft : f.1 ≠ t := fun e => hf (e.symm ▸ hc)
    have htail : f.tail ≠ t := fun e => hf ((onSelected_tail_iff f).mp (e.symm ▸ hc))
    simp only [revFermLine_val_of_open f hf, hft, htail, ite_false, neg_zero]

end QED.CyclePilot

end
