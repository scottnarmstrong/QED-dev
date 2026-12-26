/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevPerm.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.TotalProof.FurryDef
public import QED.Frozen.WickModel.FermionSign

/-!
# Reversal of closed fermion cycles

Reverse the fermion pairing on a single closed cycle carrying an odd number of photons.
The photon pairing and all open cycles are kept. The reversal preserves the cycle
equivalence relation and the permutation sign.
-/

public section

open Equiv.Perm
open QED.WickModel (Contraction fermionSign)

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}

open scoped Classical in
/-- A count *on one cycle*, ignoring two-point fermion counterterms. -/
@[expose] noncomputable def cyclePhotons (C : Contraction nf nA κ)
    (v : Wick.FermionVertex κ) : ℕ :=
  ∑ t ∈ Finset.univ.filter
      (fun t : Wick.FermionVertex κ => C.1.1.SameCycle (.inr v) (.inr t)),
    (κ t.1).photonSlots

/-- A vertex can serve as an anchor if it lies on a closed odd-photon cycle. -/
@[expose] def anchors (C : Contraction nf nA κ) : Set (Wick.FermionVertex κ) :=
  {v | (∀ i : Fin nf, ¬ C.1.1.SameCycle (.inl i) (.inr v)) ∧ Odd (cyclePhotons C v)}

/-- The selection is made on labelled contractions, before any orbit quotient.
Choice depends only on the set of anchors. That set is invariant under reversal. -/
@[expose] def onSelected (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) : Prop :=
  ∃ h : (anchors C).Nonempty, C.1.1.SameCycle (.inr (Classical.choose h)) x

open scoped Classical in
/-- Photon slots on the selected cycle. -/
@[expose] noncomputable def selectedPhotons (C : Contraction nf nA κ) : ℕ :=
  ∑ t ∈ Finset.univ.filter
      (fun t : Wick.FermionVertex κ => onSelected C (.inr t)),
    (κ t.1).photonSlots

/-- This includes contractions with multiple odd loops, even if the total is even. -/
@[expose] def HasOddCycle (C : Contraction nf nA κ) : Prop := (anchors C).Nonempty

theorem odd_selected {C : Contraction nf nA κ} (h : HasOddCycle C) :
    Odd (selectedPhotons C) := by
  classical
  change (anchors C).Nonempty at h
  have he : selectedPhotons C = cyclePhotons C (Classical.choose h) := by
    unfold selectedPhotons cyclePhotons
    exact Finset.sum_congr (Finset.filter_congr fun _ _ =>
      ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩) fun _ _ => rfl
  rw [he]
  exact (Classical.choose_spec h).2

@[simp] theorem not_onSelected_inl (C : Contraction nf nA κ) (i : Fin nf) :
    ¬ onSelected C (.inl i) := by
  rintro ⟨h,hx⟩
  exact (Classical.choose_spec h).1 i hx.symm

theorem onSelected_apply_iff (C : Contraction nf nA κ) (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onSelected C (C.1.1 x) ↔ onSelected C x := by
  simp only [onSelected, sameCycle_apply_right]

theorem onSelected_symm_apply_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onSelected C (C.1.1.symm x) ↔ onSelected C x := by
  simp only [onSelected, sameCycle_symm_apply_right]

open scoped Classical in
/-- Reverse only the selected odd fermion loop, acting trivially if none exists. -/
@[expose] noncomputable def revOne (C : Contraction nf nA κ) : Contraction nf nA κ :=
  ⟨(⟨fun x => if onSelected C x then C.1.1.symm x else C.1.1 x,
      fun x => if onSelected C x then C.1.1 x else C.1.1.symm x,
      by
        intro x
        by_cases hx : onSelected C x <;>
          simp [hx, onSelected_apply_iff, onSelected_symm_apply_iff],
      by
        intro x
        by_cases hx : onSelected C x <;>
          simp [hx, onSelected_apply_iff, onSelected_symm_apply_iff]⟩,
    C.1.2), C.2⟩

@[simp] theorem revOne_snd (C : Contraction nf nA κ) : (revOne C).1.2 = C.1.2 := rfl

theorem revOne_apply_of_closed (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : onSelected C x) :
    (revOne C).1.1 x = C.1.1.symm x := by
  simp [revOne, hx]

theorem revOne_apply_of_open (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : ¬ onSelected C x) :
    (revOne C).1.1 x = C.1.1 x := by
  simp [revOne, hx]

theorem revOne_symm_apply_of_closed (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : onSelected C x) :
    (revOne C).1.1.symm x = C.1.1 x := by
  simp [revOne, hx]

theorem revOne_symm_apply_of_open (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : ¬ onSelected C x) :
    (revOne C).1.1.symm x = C.1.1.symm x := by
  simp [revOne, hx]

@[simp] theorem revOne_apply_inl (C : Contraction nf nA κ) (i : Fin nf) :
    (revOne C).1.1 (.inl i) = C.1.1 (.inl i) :=
  revOne_apply_of_open C (not_onSelected_inl C i)

@[simp] theorem revOne_symm_apply_inl (C : Contraction nf nA κ) (i : Fin nf) :
    (revOne C).1.1.symm (.inl i) = C.1.1.symm (.inl i) :=
  revOne_symm_apply_of_open C (not_onSelected_inl C i)

@[simp] theorem revOne_apply_eq_inl_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) (i : Fin nf) :
    (revOne C).1.1 x = .inl i ↔ C.1.1 x = .inl i := by
  rw [← Equiv.eq_symm_apply, revOne_symm_apply_inl, Equiv.eq_symm_apply]

private theorem sameCycle_of_step {X : Type*} [Finite X] (σ τ : Equiv.Perm X)
    (h : ∀ x, τ.SameCycle x (σ x)) {x y : X} (hxy : σ.SameCycle x y) :
    τ.SameCycle x y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih => simpa only [pow_succ', mul_apply] using ih.trans (h ((σ ^ k) x))

/-- The reversal preserves the partition into cycles, including fixed points. -/
theorem sameCycle_revOne_iff (C : Contraction nf nA κ)
    (x y : Fin nf ⊕ Wick.FermionVertex κ) :
    (revOne C).1.1.SameCycle x y ↔ C.1.1.SameCycle x y := by
  classical
  constructor
  · apply sameCycle_of_step
    intro z
    by_cases hz : onSelected C z
    · rw [revOne_apply_of_closed C hz, sameCycle_symm_apply_right]
    · rw [revOne_apply_of_open C hz, sameCycle_apply_right]
  · apply sameCycle_of_step
    intro z
    by_cases hz : onSelected C z
    · rw [← revOne_symm_apply_of_closed C hz, sameCycle_symm_apply_right]
    · rw [← revOne_apply_of_open C hz, sameCycle_apply_right]

@[simp] theorem cyclePhotons_revOne (C : Contraction nf nA κ)
    (v : Wick.FermionVertex κ) :
    cyclePhotons (revOne C) v = cyclePhotons C v := by
  classical
  unfold cyclePhotons
  exact Finset.sum_congr (Finset.filter_congr fun _ _ =>
    sameCycle_revOne_iff _ _ _) fun _ _ => rfl

@[simp] theorem anchors_revOne (C : Contraction nf nA κ) :
    anchors (revOne C) = anchors C := by
  ext v
  simp only [anchors, Set.mem_ofPred_eq, sameCycle_revOne_iff, cyclePhotons_revOne]

@[simp] theorem onSelected_revOne_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onSelected (revOne C) x ↔ onSelected C x := by
  simp only [onSelected, anchors_revOne, sameCycle_revOne_iff]

@[simp] theorem revOne_revOne (C : Contraction nf nA κ) : revOne (revOne C) = C := by
  apply Subtype.ext
  refine Prod.ext (Equiv.ext fun x => ?_) rfl
  change (revOne (revOne C)).1.1 x = C.1.1 x
  by_cases hx : onSelected C x
  · rw [revOne_apply_of_closed _ ((onSelected_revOne_iff C x).mpr hx),
      revOne_symm_apply_of_closed C hx]
  · rw [revOne_apply_of_open _ (fun h => hx ((onSelected_revOne_iff C x).mp h)),
      revOne_apply_of_open C hx]

@[simp] theorem hasOddCycle_revOne_iff (C : Contraction nf nA κ) :
    HasOddCycle (revOne C) ↔ HasOddCycle C := by
  simp only [HasOddCycle, anchors_revOne]

@[simp] theorem fermionSign_revOne (C : Contraction nf nA κ) :
    fermionSign (revOne C) = fermionSign C := by
  classical
  let σ := C.1.1
  let L : Equiv.Perm (Fin nf ⊕ Wick.FermionVertex κ) :=
    ofSubtype (σ.subtypePerm (onSelected_apply_iff C))
  have hL (x) (hx : onSelected C x) : L⁻¹ x = σ.symm x := by
    change (ofSubtype (σ.subtypePerm (onSelected_apply_iff C)))⁻¹ x = _
    rw [← map_inv, ofSubtype_apply_of_mem _ hx]
    rfl
  have hL' (x) (hx : ¬ onSelected C x) : L⁻¹ x = x := by
    change (ofSubtype (σ.subtypePerm (onSelected_apply_iff C)))⁻¹ x = _
    rw [← map_inv, ofSubtype_apply_of_not_mem _ hx]
  have hperm : (revOne C).1.1 = σ * (L⁻¹ * L⁻¹) := by
    apply Equiv.ext
    intro x
    simp only [mul_apply]
    by_cases hx : onSelected C x
    · rw [revOne_apply_of_closed C hx, hL x hx,
        hL _ ((onSelected_symm_apply_iff C x).mpr hx), Equiv.apply_symm_apply]
    · rw [revOne_apply_of_open C hx, hL' x hx, hL' x hx]
  have hs : sign (L⁻¹ * L⁻¹) = 1 := by
    calc
      sign (L⁻¹ * L⁻¹) = sign L * sign L⁻¹ := by rw [Equiv.Perm.sign_mul, sign_inv]
      _ = 1 := by rw [← Equiv.Perm.sign_mul, mul_inv_cancel, Equiv.Perm.sign_one]
  simp only [fermionSign, hperm, Equiv.Perm.sign_mul σ, hs, mul_one, σ]

end QED.CyclePilot

end
