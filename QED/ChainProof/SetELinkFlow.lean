/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.TwoLoop.Routing

/-!
# Conservation along the open fermion line

At each vertex the fermion contribution to the homogeneous inflow is the difference
between its fermion field momentum and that of the preceding point in the permutation.
This permits propagation of zero momenta along the entire open line.
-/

public section

namespace QED.ChainProof.SetELink

open QED.WickModel QED.TwoLoop.Routing

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private noncomputable def setE_fermionFlow (k : Line C → Fin 4 → ℝ) :
    Fin 1 ⊕ Wick.FermionVertex κ → Fin 4 → ℝ :=
  Sum.elim (fun _ => 0) (fun v =>
    if h : (C.1.1 (.inr v)).isRight then k (.inl ⟨v, h⟩) else 0)

private theorem setE_sigma_fermionLine (f : FermionLine C) :
    C.1.1 (.inr f.1) = .inr f.tail :=
  (Sum.inr_getRight _ _).symm

private theorem setE_fermionFlow_in (k : Line C → Fin 4 → ℝ) (v : Wick.FermionVertex κ) :
    (∑ f : FermionLine C, if f.1.1 = v.1 then k (.inl f) else 0) =
      setE_fermionFlow k (.inr v) := by
  classical
  rcases hs : C.1.1 (.inr v) with j | u
  · rw [show setE_fermionFlow k (.inr v) = 0 by simp [setE_fermionFlow, hs]]
    apply Finset.sum_eq_zero
    intro f _
    refine ite_eq_right fun hf => ?_
    have he : f.1 = v := Subtype.ext hf
    have hf' := f.2
    simp [he, hs] at hf'
  · let f₀ : FermionLine C := ⟨v, by simp [hs]⟩
    rw [Finset.sum_eq_single f₀ _ (by simp)]
    · simp [f₀, setE_fermionFlow, hs]
    · intro f _ hne
      exact ite_eq_right fun hf => hne (Subtype.ext (Subtype.ext hf))

private theorem setE_fermionFlow_at_line (k : Line C → Fin 4 → ℝ) (f : FermionLine C) :
    setE_fermionFlow k (.inr f.1) = k (.inl f) := by
  simp [setE_fermionFlow, f.2]

private theorem setE_fermionFlow_out (k : Line C → Fin 4 → ℝ) (v : Wick.FermionVertex κ) :
    (∑ f : FermionLine C, if f.tail.1 = v.1 then k (.inl f) else 0) =
      setE_fermionFlow k (C.1.1.symm (.inr v)) := by
  classical
  rcases hs : C.1.1.symm (.inr v) with j | u
  · rw [show setE_fermionFlow k (.inl j) = 0 from rfl]
    apply Finset.sum_eq_zero
    intro f _
    refine ite_eq_right fun hf => ?_
    have he : f.tail = v := Subtype.ext hf
    have h := congrArg C.1.1.symm (setE_sigma_fermionLine f)
    simp [he, hs] at h
  · have hu : C.1.1 (.inr u) = .inr v := by
      rw [← hs, Equiv.apply_symm_apply]
    let f₀ : FermionLine C := ⟨u, by simp [hu]⟩
    have hf₀ : f₀.tail = v := Sum.inr_injective ((setE_sigma_fermionLine f₀).symm.trans hu)
    rw [Finset.sum_eq_single f₀ _ (by simp), ite_eq_left (congrArg Subtype.val hf₀)]
    · exact (setE_fermionFlow_at_line k f₀).symm
    · intro f _ hne
      refine ite_eq_right fun hf => hne (Subtype.ext (Sum.inr_injective (C.1.1.injective ?_)))
      rw [setE_sigma_fermionLine f, show f₀.1 = u from rfl, hu, Subtype.ext hf]

/-- The part of the momentum inflow supplied by internal photons. -/
private noncomputable def setE_photonInflow (k : Line C → Fin 4 → ℝ) (v : Fin N) :
    Fin 4 → ℝ :=
  ∑ g : PhotonLine C, ((if g.head.1 = v then k (.inr g) else 0) -
    (if g.1.1 = v then k (.inr g) else 0))

private theorem setE_inflow_eq (k : Line C → Fin 4 → ℝ) (v : Wick.FermionVertex κ) :
    inflow k v.1 = setE_fermionFlow k (.inr v) -
      setE_fermionFlow k (C.1.1.symm (.inr v)) + setE_photonInflow k v.1 := by
  rw [inflow, Fintype.sum_sum_type]
  change (∑ f : FermionLine C, ((if f.1.1 = v.1 then k (.inl f) else 0) -
      (if f.tail.1 = v.1 then k (.inl f) else 0))) + setE_photonInflow k v.1 = _
  rw [Finset.sum_sub_distrib, setE_fermionFlow_in, setE_fermionFlow_out]

private theorem setE_fermionFlow_zero_of_step (hE : QED.ThreeLoop.IsOpenLineOnly C)
    (k : Line C → Fin 4 → ℝ) (hstep : ∀ x, setE_fermionFlow k x = 0 →
      setE_fermionFlow k (C.1.1 x) = 0) :
    ∀ f : FermionLine C, k (.inl f) = 0 := by
  intro f
  obtain ⟨v, hv, hc⟩ := hE f.1.1
  have he : v = f.1 := Subtype.ext hv
  obtain ⟨n, -, hn⟩ := hc.exists_pow_eq'
  have hpow (d : ℕ) : setE_fermionFlow k ((C.1.1 ^ d) (.inl 0)) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ ih
  have h := hpow n
  rw [hn, he, setE_fermionFlow_at_line] at h
  exact h

/-- A homogeneous momentum assignment on an open-line graph is determined by its photon
momenta. -/
theorem setE_fermion_momenta_zero_of_photons_zero (hE : QED.ThreeLoop.IsOpenLineOnly C)
    (k : Line C → Fin 4 → ℝ) (hk : ∀ v, inflow k v = 0)
    (hph : ∀ g : PhotonLine C, k (.inr g) = 0) :
    ∀ f : FermionLine C, k (.inl f) = 0 := by
  apply setE_fermionFlow_zero_of_step hE
  intro x hx
  rcases he : C.1.1 x with j | v
  · rfl
  · have hp : setE_photonInflow k v.1 = 0 := by simp [setE_photonInflow, hph]
    have h := hk v.1
    rw [setE_inflow_eq, hp, add_zero, ← he, Equiv.symm_apply_apply, hx, sub_zero] at h
    simpa only [he] using h

open QED.TwoLoop.LoopBound (apply_inr_photonLine apply_inr_head photonKey_lt_head)

private theorem setE_no_photonCt (hE : QED.ThreeLoop.IsOpenLineOnly C) (t : Fin N) :
    κ t ≠ .photonCt := by
  obtain ⟨v, hv, -⟩ := hE t
  exact hv ▸ v.2

private theorem setE_photon_slot_injective (hE : QED.ThreeLoop.IsOpenLineOnly C) :
    Function.Injective (fun a : Wick.PhotonSlot κ => a.1) := by
  rintro ⟨t, a⟩ ⟨t', b⟩ h
  change t = t' at h
  subst t'
  have ht : (κ t).photonSlots ≤ 1 := by
    cases he : κ t with
    | photonCt => exact (setE_no_photonCt hE t he).elim
    | gauge | gaugeCt | fermionCt => simp [Wick.VertexKind.photonSlots]
  have hi := a.isLt
  have hj := b.isLt
  have hab : a = b := Fin.ext (by omega)
  rw [hab]

private theorem setE_photonInflow_at_tail (hE : QED.ThreeLoop.IsOpenLineOnly C)
    (k : Line C → Fin 4 → ℝ) (g : PhotonLine C) :
    setE_photonInflow k g.1.1 = -k (.inr g) := by
  classical
  have hslot := setE_photon_slot_injective hE
  have hhead (g' : PhotonLine C) : g'.head.1 ≠ g.1.1 := by
    intro he
    have hs : g'.head = g.1 := hslot he
    have hrt : g'.1 = g.head := Sum.inr_injective (by
      rw [← apply_inr_head g', hs, apply_inr_photonLine])
    have hlt := photonKey_lt_head g'
    rw [hs, hrt] at hlt
    exact (not_lt_of_ge (photonKey_lt_head g).le) hlt
  rw [setE_photonInflow, Finset.sum_sub_distrib,
    Finset.sum_eq_zero (fun g' _ => ite_eq_right (hhead g')), zero_sub,
    Finset.sum_eq_single g _ (by simp)]
  · simp
  · intro g' _ hne
    exact ite_eq_right fun he => hne (Subtype.ext (hslot he))

/-- The internal fermion propagators whose incoming field is at a photon-bearing vertex
also determine all the homogeneous momenta. The other fermion propagators share their
momentum with the preceding propagator in an uninterrupted run of fermion counterterms. -/
theorem setE_momenta_zero_of_retained_fermions_zero (hE : QED.ThreeLoop.IsOpenLineOnly C)
    (k : Line C → Fin 4 → ℝ) (hk : ∀ v, inflow k v = 0)
    (hF : ∀ f : FermionLine C, κ f.1.1 ≠ .fermionCt → k (.inl f) = 0) : ∀ l, k l = 0 := by
  have hf : ∀ f : FermionLine C, k (.inl f) = 0 := by
    apply setE_fermionFlow_zero_of_step hE
    intro x hx
    rcases he : C.1.1 x with j | v
    · rfl
    by_cases hct : κ v.1 = .fermionCt
    · have hnot (a : Wick.PhotonSlot κ) : a.1 ≠ v.1 := by
        intro h
        have ha : 0 < (κ a.1).photonSlots := Nat.zero_lt_of_lt a.2.isLt
        rw [h, hct] at ha
        simp [Wick.VertexKind.photonSlots] at ha
      have hp : setE_photonInflow k v.1 = 0 := by
        simp [setE_photonInflow, hnot]
      have h := hk v.1
      rw [setE_inflow_eq, hp, add_zero, ← he, Equiv.symm_apply_apply, hx, sub_zero] at h
      simpa only [he] using h
    · by_cases hr : (C.1.1 (.inr v)).isRight
      · exact (setE_fermionFlow_at_line k ⟨v, hr⟩).trans (hF ⟨v, hr⟩ hct)
      · simp [setE_fermionFlow, hr]
  have hzero (x : Fin 1 ⊕ Wick.FermionVertex κ) : setE_fermionFlow k x = 0 := by
    rcases x with j | v
    · rfl
    · by_cases hr : (C.1.1 (.inr v)).isRight
      · exact (setE_fermionFlow_at_line k ⟨v, hr⟩).trans (hf ⟨v, hr⟩)
      · simp [setE_fermionFlow, hr]
  rintro (f | g)
  · exact hf f
  · obtain ⟨v, hv, -⟩ := hE g.1.1
    have h := hk v.1
    rw [setE_inflow_eq, hzero, hzero, sub_zero, zero_add, hv,
      setE_photonInflow_at_tail hE] at h
    exact neg_eq_zero.mp h

end QED.ChainProof.SetELink

end
