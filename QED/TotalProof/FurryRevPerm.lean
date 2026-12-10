/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.FurryDef
public import QED.Frozen.WickModel.FermionSign

/-!
# Reversal of closed fermion cycles

Reverse the fermion pairing on cycles that miss every external fermion field.
The photon pairing and all open cycles are kept. The reversal preserves the cycle
equivalence relation and the permutation sign.
-/

public section

open Equiv.Perm
open QED.WickModel (Contraction fermionSign)

namespace QED.TotalProof

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- A fermion field is on a closed loop if its cycle misses every external field. -/
@[expose] def onClosedLoop (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) : Prop :=
  ∀ i : Fin nf, ¬ C.1.1.SameCycle (.inl i) x

@[simp] theorem not_onClosedLoop_inl (C : Contraction nf nA κ) (i : Fin nf) :
    ¬ onClosedLoop C (.inl i) :=
  fun h => h i (SameCycle.refl _ _)

theorem onClosedLoop_apply_iff (C : Contraction nf nA κ) (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onClosedLoop C (C.1.1 x) ↔ onClosedLoop C x := by
  simp only [onClosedLoop, sameCycle_apply_right]

theorem onClosedLoop_symm_apply_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onClosedLoop C (C.1.1.symm x) ↔ onClosedLoop C x := by
  simp only [onClosedLoop, sameCycle_symm_apply_right]

open scoped Classical in
/-- Reverse every closed fermion loop. -/
@[expose] noncomputable def revLoops (C : Contraction nf nA κ) : Contraction nf nA κ :=
  ⟨(⟨fun x => if onClosedLoop C x then C.1.1.symm x else C.1.1 x,
      fun x => if onClosedLoop C x then C.1.1 x else C.1.1.symm x,
      by
        intro x
        by_cases hx : onClosedLoop C x <;>
          simp [hx, onClosedLoop_apply_iff, onClosedLoop_symm_apply_iff],
      by
        intro x
        by_cases hx : onClosedLoop C x <;>
          simp [hx, onClosedLoop_apply_iff, onClosedLoop_symm_apply_iff]⟩,
    C.1.2), C.2⟩

@[simp] theorem revLoops_snd (C : Contraction nf nA κ) : (revLoops C).1.2 = C.1.2 := rfl

theorem revLoops_apply_of_closed (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : onClosedLoop C x) :
    (revLoops C).1.1 x = C.1.1.symm x := by
  simp [revLoops, hx]

theorem revLoops_apply_of_open (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : ¬ onClosedLoop C x) :
    (revLoops C).1.1 x = C.1.1 x := by
  simp [revLoops, hx]

theorem revLoops_symm_apply_of_closed (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : onClosedLoop C x) :
    (revLoops C).1.1.symm x = C.1.1 x := by
  simp [revLoops, hx]

theorem revLoops_symm_apply_of_open (C : Contraction nf nA κ)
    {x : Fin nf ⊕ Wick.FermionVertex κ} (hx : ¬ onClosedLoop C x) :
    (revLoops C).1.1.symm x = C.1.1.symm x := by
  simp [revLoops, hx]

@[simp] theorem revLoops_apply_inl (C : Contraction nf nA κ) (i : Fin nf) :
    (revLoops C).1.1 (.inl i) = C.1.1 (.inl i) :=
  revLoops_apply_of_open C (not_onClosedLoop_inl C i)

@[simp] theorem revLoops_symm_apply_inl (C : Contraction nf nA κ) (i : Fin nf) :
    (revLoops C).1.1.symm (.inl i) = C.1.1.symm (.inl i) :=
  revLoops_symm_apply_of_open C (not_onClosedLoop_inl C i)

@[simp] theorem revLoops_apply_eq_inl_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) (i : Fin nf) :
    (revLoops C).1.1 x = .inl i ↔ C.1.1 x = .inl i := by
  rw [← Equiv.eq_symm_apply, revLoops_symm_apply_inl, Equiv.eq_symm_apply]

private theorem sameCycle_of_step {X : Type*} [Finite X] (σ τ : Equiv.Perm X)
    (h : ∀ x, τ.SameCycle x (σ x)) {x y : X} (hxy : σ.SameCycle x y) :
    τ.SameCycle x y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih => simpa only [pow_succ', mul_apply] using ih.trans (h ((σ ^ k) x))

/-- The reversal preserves the partition into cycles, including fixed points. -/
theorem sameCycle_revLoops_iff (C : Contraction nf nA κ)
    (x y : Fin nf ⊕ Wick.FermionVertex κ) :
    (revLoops C).1.1.SameCycle x y ↔ C.1.1.SameCycle x y := by
  classical
  constructor
  · apply sameCycle_of_step
    intro z
    by_cases hz : onClosedLoop C z
    · rw [revLoops_apply_of_closed C hz, sameCycle_symm_apply_right]
    · rw [revLoops_apply_of_open C hz, sameCycle_apply_right]
  · apply sameCycle_of_step
    intro z
    by_cases hz : onClosedLoop C z
    · rw [← revLoops_symm_apply_of_closed C hz, sameCycle_symm_apply_right]
    · rw [← revLoops_apply_of_open C hz, sameCycle_apply_right]

@[simp] theorem onClosedLoop_revLoops_iff (C : Contraction nf nA κ)
    (x : Fin nf ⊕ Wick.FermionVertex κ) :
    onClosedLoop (revLoops C) x ↔ onClosedLoop C x := by
  simp only [onClosedLoop, sameCycle_revLoops_iff]

@[simp] theorem revLoops_revLoops (C : Contraction nf nA κ) : revLoops (revLoops C) = C := by
  apply Subtype.ext
  refine Prod.ext (Equiv.ext fun x => ?_) rfl
  change (revLoops (revLoops C)).1.1 x = C.1.1 x
  by_cases hx : onClosedLoop C x
  · rw [revLoops_apply_of_closed _ ((onClosedLoop_revLoops_iff C x).mpr hx),
      revLoops_symm_apply_of_closed C hx]
  · rw [revLoops_apply_of_open _ (fun h => hx ((onClosedLoop_revLoops_iff C x).mp h)),
      revLoops_apply_of_open C hx]

@[simp] theorem loopPhotonCount_revLoops (C : Contraction 1 1 κ) :
    loopPhotonCount (revLoops C) = loopPhotonCount C := by
  classical
  unfold loopPhotonCount
  congr 1
  exact Finset.filter_congr fun _ _ => not_congr (sameCycle_revLoops_iff _ _ _)

@[simp] theorem isFurry_revLoops_iff (C : Contraction 1 1 κ) :
    IsFurry (revLoops C) ↔ IsFurry C := by
  simp only [IsFurry, loopPhotonCount_revLoops]

/-- For one external fermion pair, the closed cycles are precisely those off the external cycle. -/
theorem onClosedLoop_one_iff {C : Contraction 1 nA κ} (x : Fin 1 ⊕ Wick.FermionVertex κ) :
    onClosedLoop C x ↔ ¬ C.1.1.SameCycle (.inl 0) x :=
  ⟨fun h => h 0, fun h i => Subsingleton.elim (0 : Fin 1) i ▸ h⟩

@[simp] theorem fermionSign_revLoops (C : Contraction nf nA κ) :
    fermionSign (revLoops C) = fermionSign C := by
  classical
  let σ := C.1.1
  let L : Equiv.Perm (Fin nf ⊕ Wick.FermionVertex κ) :=
    ofSubtype (σ.subtypePerm (onClosedLoop_apply_iff C))
  have hL (x) (hx : onClosedLoop C x) : L⁻¹ x = σ.symm x := by
    change (ofSubtype (σ.subtypePerm (onClosedLoop_apply_iff C)))⁻¹ x = _
    rw [← map_inv, ofSubtype_apply_of_mem _ hx]
    rfl
  have hL' (x) (hx : ¬ onClosedLoop C x) : L⁻¹ x = x := by
    change (ofSubtype (σ.subtypePerm (onClosedLoop_apply_iff C)))⁻¹ x = _
    rw [← map_inv, ofSubtype_apply_of_not_mem _ hx]
  have hperm : (revLoops C).1.1 = σ * (L⁻¹ * L⁻¹) := by
    apply Equiv.ext
    intro x
    simp only [mul_apply]
    by_cases hx : onClosedLoop C x
    · rw [revLoops_apply_of_closed C hx, hL x hx,
        hL _ ((onClosedLoop_symm_apply_iff C x).mpr hx), Equiv.apply_symm_apply]
    · rw [revLoops_apply_of_open C hx, hL' x hx, hL' x hx]
  have hs : sign (L⁻¹ * L⁻¹) = 1 := by
    calc
      sign (L⁻¹ * L⁻¹) = sign L * sign L⁻¹ := by rw [Equiv.Perm.sign_mul, sign_inv]
      _ = 1 := by rw [← Equiv.Perm.sign_mul, mul_inv_cancel, Equiv.Perm.sign_one]
  simp only [fermionSign, hperm, Equiv.Perm.sign_mul σ, hs, mul_one, σ]

end QED.TotalProof

end
