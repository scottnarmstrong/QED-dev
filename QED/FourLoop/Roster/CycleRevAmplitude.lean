/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevAmplitude.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.FourLoop.Roster.CycleRevMomentum
public import QED.Frozen.Graded.ContractionAmplitude
public import QED.Frozen.Graded.Preserves
import QED.ChainProof.GradedMirrorConj

/-!
# Graded amplitudes under closed-loop charge conjugation

Reindex the spinor sums only at closed-loop vertices. Each reversed fermion line
contributes the two signs at its ends, which cancel the signs from the vertex
factors. The remaining sign counts the photon slots on the reversed cycles.
-/

public section

open Complex QED.WickModel QED.TwoLoop.Routing
open QED.Dirac QED.ChainProof.Inv QED.ChainProof.Conj
open QED.ChainProof.GradedMirror (vertexFactor_ccG)

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}

open scoped Classical in
private noncomputable def spinRev (C : Contraction nf nA κ)
    (α β : Wick.FermionVertex κ → Fin 4) (t : Wick.FermionVertex κ) : Fin 4 :=
  if onSelected C (.inr t) then ccIdx (β t) else α t

private theorem spinRev_closed (α β : Wick.FermionVertex κ → Fin 4)
    {t : Wick.FermionVertex κ} (ht : onSelected C (.inr t)) :
    spinRev C α β t = ccIdx (β t) := by simp [spinRev, ht]

private theorem spinRev_open (α β : Wick.FermionVertex κ → Fin 4)
    {t : Wick.FermionVertex κ} (ht : ¬ onSelected C (.inr t)) :
    spinRev C α β t = α t := by simp [spinRev, ht]

private theorem sum_spinRev (C : Contraction nf nA κ)
    (G : (Wick.FermionVertex κ → Fin 4) → (Wick.FermionVertex κ → Fin 4) → ℂ) :
    ∑ α, ∑ β, G α β = ∑ α, ∑ β, G (spinRev C α β) (spinRev C β α) := by
  let e : (Wick.FermionVertex κ → Fin 4) × (Wick.FermionVertex κ → Fin 4) ≃ _ :=
    { toFun := fun x => (spinRev C x.1 x.2, spinRev C x.2 x.1)
      invFun := fun x => (spinRev C x.1 x.2, spinRev C x.2 x.1)
      left_inv := fun x => by
        ext t <;> by_cases ht : onSelected C (.inr t) <;> simp [spinRev, ht]
      right_inv := fun x => by
        ext t <;> by_cases ht : onSelected C (.inr t) <;> simp [spinRev, ht] }
  rw [← Fintype.sum_prod_type' (f := G), ← Fintype.sum_prod_type'
    (f := fun α β => G (spinRev C α β) (spinRev C β α))]
  exact (e.sum_comp (fun x => G x.1 x.2)).symm

open scoped Classical in
private noncomputable def closedIndexSign (C : Contraction nf nA κ)
    (α : Wick.FermionVertex κ → Fin 4) (t : Wick.FermionVertex κ) : ℂ :=
  if onSelected C (.inr t) then ccSign (α t) else 1

open scoped Classical in
private noncomputable def closedSlots (C : Contraction nf nA κ) (t : Fin N) : ℕ :=
  if h : κ t ≠ .photonCt then
    if onSelected C (.inr ⟨t, h⟩) then (κ t).photonSlots else 0
  else 0

open scoped Classical in
private noncomputable def closedVertexSign (C : Contraction nf nA κ)
    (α β : Wick.FermionVertex κ → Fin 4) (t : Fin N) : ℂ :=
  (-1) ^ closedSlots C t *
    if h : κ t ≠ .photonCt then closedIndexSign C α ⟨t, h⟩ * closedIndexSign C β ⟨t, h⟩ else 1

private theorem sum_closedSlots (C : Contraction nf nA κ) :
    ∑ t, closedSlots C t = selectedPhotons C := by
  classical
  let : Fintype {t : Fin N // κ t ≠ .photonCt} :=
    inferInstanceAs (Fintype (Wick.FermionVertex κ))
  unfold closedSlots selectedPhotons
  rw [← Finset.sum_filter_of_ne (p := fun t => κ t ≠ .photonCt) (fun t _ h => by
    by_contra hc
    exact h (dite_eq_right (fun hne => hne hc)))]
  rw [Finset.sum_subtype _ (p := fun t => κ t ≠ .photonCt) (fun t => by simp)]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    rw [dite_eq_left x.2]

private theorem prod_closedVertexSign (C : Contraction nf nA κ)
    (α β : Wick.FermionVertex κ → Fin 4) :
    ∏ t, closedVertexSign C α β t = (-1) ^ selectedPhotons C *
      ∏ t, closedIndexSign C α t * closedIndexSign C β t := by
  classical
  unfold closedVertexSign
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_closedSlots]
  congr 1
  rw [← Finset.prod_filter_of_ne (p := fun t => κ t ≠ .photonCt) (fun t _ h => by
    by_contra hc
    exact h (dite_eq_right (fun hne => hne hc)))]
  rw [Finset.prod_subtype _ (p := fun t => κ t ≠ .photonCt) (fun t => by simp)]
  exact Finset.prod_congr rfl fun x _ => dite_eq_left x.2

private theorem closedIndexSign_mul_self (α : Wick.FermionVertex κ → Fin 4)
    (t : Wick.FermionVertex κ) :
    closedIndexSign C α t * closedIndexSign C α t = 1 := by
  by_cases ht : onSelected C (.inr t) <;> simp [closedIndexSign, ht, ccSign_mul_self]

private theorem prod_closedLineSign (C : Contraction nf nA κ)
    (α β : Wick.FermionVertex κ → Fin 4) :
    ∏ f : FermionLine C, closedIndexSign C β f.1 * closedIndexSign C α f.tail =
      ∏ t, closedIndexSign C α t * closedIndexSign C β t := by
  classical
  let s (γ : Wick.FermionVertex κ → Fin 4) : Fin nf ⊕ Wick.FermionVertex κ → ℂ :=
    Sum.elim (fun _ => 1) (closedIndexSign C γ)
  have hprod :
      ∏ a, s β a * s α (C.1.1 a) = ∏ t, closedIndexSign C α t * closedIndexSign C β t := by
    rw [Finset.prod_mul_distrib, Equiv.prod_comp C.1.1 (s α),
      Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    simp [s, mul_comm]
  rw [← hprod, Fintype.prod_sum_type]
  have hExt : ∏ i : Fin nf, s β (.inl i) * s α (C.1.1 (.inl i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rcases h : C.1.1 (.inl i) with j | t
    · simp [s]
    · simp [s, closedIndexSign, not_onSelected_of_from_external h]
  rw [hExt, one_mul, ← Fintype.prod_subtype_mul_prod_subtype
    (fun t : Wick.FermionVertex κ => (C.1.1 (.inr t)).isRight)]
  have hExt' : ∏ t : {t : Wick.FermionVertex κ // ¬ (C.1.1 (.inr t)).isRight},
      s β (.inr t.1) * s α (C.1.1 (.inr t.1)) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    rcases h : C.1.1 (.inr t.1) with i | u
    · simp [s, closedIndexSign, not_onSelected_of_to_external h]
    · exact (t.2 (by rw [h]; rfl)).elim
  rw [hExt', mul_one]
  exact Finset.prod_congr rfl fun f _ => by rw [fermionLine_spec f]; rfl

private theorem prod_closedIndexSign_cancel (C : Contraction nf nA κ)
    (α β : Wick.FermionVertex κ → Fin 4) :
    (∏ t, closedIndexSign C α t * closedIndexSign C β t) *
      (∏ f : FermionLine C, closedIndexSign C β f.1 * closedIndexSign C α f.tail) = 1 := by
  rw [prod_closedLineSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => by
    rw [mul_mul_mul_comm, closedIndexSign_mul_self, closedIndexSign_mul_self, mul_one]

private theorem vertexFactor_revOne (C : Contraction nf nA κ) (e d₁ d₂ dm d₃ m : ℝ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k' : Line (revOne C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevOne C).pull k')) (t : Fin N) :
    Wick.vertexFactor e d₁ d₂ dm d₃ m (spinRev C α β) (spinRev C β α) lor
        (psiMomentum₂ (revOne C) pIn k') (photonMomentum₂ (revOne C) kIn k') t =
      closedVertexSign C α β t * Wick.vertexFactor e d₁ d₂ dm d₃ m α β lor
        (psiMomentum₂ C pIn ((corrRevOne C).pull k'))
        (photonMomentum₂ C kIn ((corrRevOne C).pull k')) t := by
  rw [photonMomentum_revOne]
  by_cases ht : κ t = .photonCt
  · rw [vf_photonCt _ _ _ _ _ _ _ _ _ _ _ ht, vf_photonCt _ _ _ _ _ _ _ _ _ _ _ ht]
    simp [closedVertexSign, closedSlots, ht]
  · by_cases hc : onSelected C (.inr ⟨t, ht⟩)
    · have hcc := vertexFactor_ccG e d₁ d₂ dm d₃ m α β lor
        (psiMomentum₂ C pIn ((corrRevOne C).pull k'))
        (psiMomentum₂ (revOne C) pIn k')
        (photonMomentum₂ C kIn ((corrRevOne C).pull k')) t
        (fun h hct => psiMomentum_revOne_closed_ct pOut pIn kIn k' hk ⟨t, h⟩ hc hct)
      have he :
          Wick.vertexFactor e d₁ d₂ dm d₃ m (spinRev C α β) (spinRev C β α) lor
              (psiMomentum₂ (revOne C) pIn k')
              (photonMomentum₂ C kIn ((corrRevOne C).pull k')) t =
            Wick.vertexFactor e d₁ d₂ dm d₃ m (fun x => ccIdx (β x)) (fun x => ccIdx (α x))
              lor (psiMomentum₂ (revOne C) pIn k')
              (photonMomentum₂ C kIn ((corrRevOne C).pull k')) t := by
        unfold Wick.vertexFactor
        split <;> simp only [spinRev_closed _ _ hc]
      rw [he, hcc]
      simp [closedVertexSign, closedSlots, closedIndexSign, vsgn, ht, hc]
    · unfold Wick.vertexFactor
      split <;> simp [closedVertexSign, closedSlots, closedIndexSign, ht, hc,
        spinRev_open _ _ hc, psiMomentum_revOne_open pIn k' _ hc]

private theorem fermionFactor_revOne {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (φ : Graded.Flavoring F κ) (hφ : Graded.Preserves Φ C φ)
    (α β : Wick.FermionVertex κ → Fin 4) (k' : Line (revOne C) → Fin 4 → ℝ)
    (f : FermionLine C) :
    (1 / I) * OneLoop.electronPropagator (Φ.mass (φ (revFermLine f).1)) P.ε
        (k' (.inl (revFermLine f))) (spinRev C β α (revFermLine f).1)
        (spinRev C α β (revFermLine f).tail) =
      (closedIndexSign C β f.1 * closedIndexSign C α f.tail) *
        ((1 / I) * OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε
          ((corrRevOne C).pull k' (.inl f)) (β f.1) (α f.tail)) := by
  by_cases hc : onSelected C (.inr f.1)
  · have ht := (onSelected_tail_iff f).mpr hc
    have hfl : φ f.tail = φ f.1 := by
      have h := hφ (.inr f.1)
      rwa [fermionLine_spec f] at h
    rw [revFermLine_val_of_closed f hc, revFermLine_tail_of_closed f hc,
      spinRev_closed _ _ ht, spinRev_closed _ _ hc, hfl, OneLoop.electronPropagator_ccIdx,
      pull_revOne_inl_closed k' f hc]
    simp only [closedIndexSign, hc, ht, ite_true]
    ring
  · have ht : ¬ onSelected C (.inr f.tail) := fun h => hc ((onSelected_tail_iff f).mp h)
    rw [revFermLine_val_of_open f hc, revFermLine_tail_of_open f hc,
      spinRev_open _ _ hc, spinRev_open _ _ ht, pull_revOne_inl_open k' f hc]
    simp [closedIndexSign, hc, ht]

open scoped Classical in
/-- The graded amplitude gains one minus sign per photon field on the selected cycle. -/
theorem contractionAmplitude_revOne {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (C : Contraction nf nA κ) (φ : Graded.Flavoring F κ)
    (hφ : Graded.Preserves Φ C φ) (g : Graded.Grading κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k' : Line (revOne C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevOne C).pull k'))
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Graded.contractionAmplitude P Φ D (revOne C) φ g pIn kIn k' αOut βIn μ =
      (-1) ^ selectedPhotons C *
        Graded.contractionAmplitude P Φ D C φ g pIn kIn ((corrRevOne C).pull k')
          αOut βIn μ := by
  unfold Graded.contractionAmplitude
  refine (sum_spinRev C _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lor _ => ?_
  have hα : (∀ i t, C.1.1 (.inl i) = .inr t → spinRev C α β t = αOut i) ↔
      (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) := by
    exact forall_congr' fun i => forall_congr' fun t => forall_congr' fun h => by
      rw [spinRev_open _ _ (not_onSelected_of_from_external h)]
  have hβ : (∀ t i, C.1.1 (.inr t) = .inl i → spinRev C β α t = βIn i) ↔
      (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) := by
    exact forall_congr' fun t => forall_congr' fun i => forall_congr' fun h => by
      rw [spinRev_open _ _ (not_onSelected_of_to_external h)]
  simp only [revOne_apply_inl, revOne_apply_eq_inl_iff, revOne_snd, hα, hβ]
  rw [← Equiv.prod_comp (fermEquivRevOne C)]
  simp only [fermEquivRevOne_apply, fermionFactor_revOne P Φ φ hφ α β k',
    vertexFactor_revOne C _ _ _ _ _ _ α β lor pOut pIn kIn k' hk]
  rw [Finset.prod_mul_distrib (f := closedVertexSign C α β), prod_closedVertexSign,
    Finset.prod_mul_distrib (f := fun f : FermionLine C =>
      closedIndexSign C β f.1 * closedIndexSign C α f.tail)]
  have hs := prod_closedIndexSign_cancel C α β
  have hG : ∏ f : PhotonLine (revOne C), (1 / I) *
      OneLoop.photonPropagator P.mγ P.Λ P.ε (k' (.inr f)) (lor f.1) (lor f.head) =
    ∏ f : PhotonLine C, (1 / I) *
      OneLoop.photonPropagator P.mγ P.Λ P.ε ((corrRevOne C).pull k' (.inr f))
        (lor f.1) (lor f.head) := rfl
  rw [hG]
  linear_combination
    (if (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ∧
        (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ∧
        (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) then (1 : ℂ) else 0) *
      ((-1 : ℂ) ^ selectedPhotons C) *
      (∏ t, (let lv : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩
        let fl : F := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
        let c : ℝ := P.e ^ (2 * (lv + 1))
        Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv)
          (c * D.d₃ lv) (Φ.mass fl) α β lor (psiMomentum₂ C pIn ((corrRevOne C).pull k'))
          (photonMomentum₂ C kIn ((corrRevOne C).pull k')) t)) *
      (∏ f : FermionLine C, (1 / I) *
        OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε
          ((corrRevOne C).pull k' (.inl f)) (β f.1) (α f.tail)) *
      (∏ f : PhotonLine C, (1 / I) *
        OneLoop.photonPropagator P.mγ P.Λ P.ε ((corrRevOne C).pull k' (.inr f))
          (lor f.1) (lor f.head)) * hs

end QED.CyclePilot

end
