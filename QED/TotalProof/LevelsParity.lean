/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.TotalProof.FurryDef
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.VPChain.IsVPChain
import QED.ChainProof.SetCLinkDisjoint
import QED.ChainProof.SetCLinkClassMain
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Photon parity on the open line and the closed fermion loops -/

public section

namespace QED.TotalProof

open QED.WickModel (Contraction)
open QED.ChainProof.SetCLink
open scoped Classical

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The number of photon fields on the fermion cycle through the external field. -/
@[expose] noncomputable def openPhotonCount (C : Contraction 1 1 κ) : ℕ :=
  ∑ v ∈ Finset.univ.filter
      (fun v : Wick.FermionVertex κ => C.1.1.SameCycle (.inl 0) (.inr v)),
    (κ v.1).photonSlots

/-- A fixed-point-free photon pairing pairs all vertex and external photon fields. -/
theorem odd_card_photonSlot_levels (C : Contraction 1 1 κ) :
    Odd (Fintype.card (Wick.PhotonSlot κ)) := by
  let f : Function.End (Fin 1 ⊕ Wick.PhotonSlot κ) := fun x => C.1.2 x
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x
    exact (C.2 x).1
  have : IsEmpty (Function.fixedPoints f) := ⟨fun x => (C.2 x.1).2 x.2⟩
  have hm := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  rw [Fintype.card_sum, Fintype.card_fin] at hm
  simp only [Fintype.card_eq_zero] at hm
  change (1 + Fintype.card (Wick.PhotonSlot κ)) % 2 = 0 at hm
  rw [Nat.odd_iff]
  omega

/-- The open-line and loop counts together are odd, since photon counterterms carry two fields. -/
theorem odd_openPhotonCount_add_loopPhotonCount (C : Contraction 1 1 κ) :
    Odd (openPhotonCount C + loopPhotonCount C) := by
  let p := fun t : Fin N => κ t ≠ .photonCt
  let f := fun t : Fin N => (κ t).photonSlots
  have hsum : openPhotonCount C + loopPhotonCount C = ∑ t ∈ Finset.univ.filter p, f t := by
    unfold openPhotonCount loopPhotonCount
    rw [Finset.sum_filter_add_sum_filter_not]
    exact (Finset.sum_subtype _ (fun t => by simp [p]) f).symm
  have hrest : (∑ t ∈ Finset.univ.filter (fun t => ¬ p t), f t) =
      2 * (Finset.univ.filter (fun t => ¬ p t)).card := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat]
    intro t ht
    have hk : κ t = .photonCt := not_not.mp (Finset.mem_filter.mp ht).2
    simp [f, hk, Wick.VertexKind.photonSlots]
  have htotal := odd_card_photonSlot_levels C
  change Odd (Fintype.card (Σ t : Fin N, Fin (κ t).photonSlots)) at htotal
  rw [Fintype.card_sigma] at htotal
  simp only [Fintype.card_fin] at htotal
  change Odd (∑ t, f t) at htotal
  have hsplit : (∑ t, f t) = openPhotonCount C + loopPhotonCount C +
      2 * (Finset.univ.filter (fun t => ¬ p t)).card := by
    rw [hsum, ← hrest]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ p f).symm
  rw [hsplit, Nat.odd_iff] at htotal
  rw [Nat.odd_iff]
  omega

/-- A contraction is Furry exactly when its open line carries an even photon count. -/
theorem isFurry_iff_even_openPhotonCount (C : Contraction 1 1 κ) :
    IsFurry C ↔ Even (openPhotonCount C) := by
  have h := odd_openPhotonCount_add_loopPhotonCount C
  rw [Nat.odd_iff] at h
  rw [IsFurry, Nat.odd_iff, Nat.even_iff]
  omega

private theorem levels_sameCycle_next {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ.SameCycle x (σ x) := ⟨1, by simp⟩

private theorem levels_openPhotonCount_three (C : Contraction 1 1 κ)
    {a b c : Wick.FermionVertex κ}
    (ka : κ a.1 = .gauge) (kb : κ b.1 = .gauge) (kc : κ c.1 = .gauge)
    (h₀ : C.1.1 (.inl 0) = .inr a) (h₁ : C.1.1 (.inr a) = .inr b)
    (h₂ : C.1.1 (.inr b) = .inr c) (h₃ : C.1.1 (.inr c) = .inl 0) :
    openPhotonCount C = 3 := by
  have ha := levels_sameCycle_next C.1.1 (.inl 0)
  rw [h₀] at ha
  have hb := levels_sameCycle_next C.1.1 (.inr a)
  rw [h₁] at hb
  have hc := levels_sameCycle_next C.1.1 (.inr b)
  rw [h₂] at hc
  have hab : a ≠ b := by
    intro e
    subst b
    exact Sum.inl_ne_inr (C.1.1.injective (h₀.trans h₁.symm))
  have hbc : b ≠ c := by
    intro e
    exact Sum.inr_ne_inl (h₂.symm.trans (e ▸ h₃))
  have hac : a ≠ c := by
    intro e
    exact Sum.inr_ne_inl (h₁.symm.trans (e ▸ h₃))
  have hfilter : Finset.univ.filter
      (fun v : Wick.FermionVertex κ => C.1.1.SameCycle (.inl 0) (.inr v)) = {a, b, c} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨mem_openLine_of_sameCycle C h₀ h₁ h₂ h₃, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ha
    · exact ha.trans hb
    · exact (ha.trans hb).trans hc
  unfold openPhotonCount
  refine (Finset.sum_congr (s₂ := {a, b, c}) ?_ (fun _ _ => rfl)).trans ?_
  · ext v
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp hfilter v
  simp [hab, hac, hbc, ka, kb, kc, Wick.VertexKind.photonSlots]

private theorem levels_loopPhotonCount_zero (C : Contraction 1 1 κ)
    (h : ∀ v : Wick.FermionVertex κ, C.1.1.SameCycle (.inl 0) (.inr v)) :
    loopPhotonCount C = 0 := by
  simp [loopPhotonCount, h]

private theorem levels_all_on_cycle (C : Contraction 1 1 κ)
    (h : ThreeLoop.IsOpenLineOnly C) (v : Wick.FermionVertex κ) :
    C.1.1.SameCycle (.inl 0) (.inr v) := by
  obtain ⟨w, hw, hs⟩ := h v.1
  rwa [show w = v from Subtype.ext hw] at hs

/-- The five sets of the sixth-order cover have even closed-loop photon count. -/
theorem not_isFurry_of_sets {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ)
    (h : ThreeLoop.IsSetA C ∨ VPChain.IsVPChain 2 C ∨ ThreeLoop.IsSetC C g ∨
      ThreeLoop.IsSetD C ∨ ThreeLoop.IsOpenLineOnly C) :
    ¬ IsFurry C := by
  rcases h with ha | hb | hc | hd | he
  · obtain ⟨a, b, c, _, _, _, _, _, ka, kb, kc, h₀, h₁, h₂, h₃, _⟩ := ha
    rw [isFurry_iff_even_openPhotonCount, levels_openPhotonCount_three C ka kb kc h₀ h₁ h₂ h₃]
    decide
  · obtain ⟨a, b, c, _, _, _, ka, kb, kc, h₀, h₁, h₂, h₃, _⟩ := hb
    rw [isFurry_iff_even_openPhotonCount, levels_openPhotonCount_three C ka kb kc h₀ h₁ h₂ h₃]
    decide
  · obtain ⟨_, hct | hbub | hshare⟩ := hc
    · obtain ⟨t₀, k₀, hall⟩ := hct
      have hz := levels_loopPhotonCount_zero C (fun v => by
        rcases hall v.1 with h | ⟨w, hw, hs⟩
        · exact (v.2 (h ▸ k₀)).elim
        · rwa [show w = v from Subtype.ext hw] at hs)
      simp [IsFurry, hz]
    · obtain ⟨u, w, ku, kw, hn, su, sw, hall⟩ := hbub
      have hu := not_sameCycle_bubble (C := C) su sw
      have hw := not_sameCycle_bubble (C := C) sw su
      have hf : Finset.univ.filter
          (fun v : Wick.FermionVertex κ => ¬ C.1.1.SameCycle (.inl 0) (.inr v)) = {u, w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hv
          rcases hall v.1 with h | h | ⟨z, hz, hs⟩
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact (hv (Subtype.ext hz ▸ hs)).elim
        · rintro (rfl | rfl)
          · exact hu
          · exact hw
      unfold IsFurry loopPhotonCount
      suffices ¬ Odd 2 by
        convert this using 2
        refine (Finset.sum_congr (s₂ := {u, w}) ?_ (fun _ _ => rfl)).trans ?_
        · ext v
          simpa only [Finset.mem_filter] using Finset.ext_iff.mp hf v
        simp [hn, ku, kw, Wick.VertexKind.photonSlots]
      decide
    · simp [IsFurry, levels_loopPhotonCount_zero C (levels_all_on_cycle C hshare.1)]
  · obtain ⟨hk, a, b, c, _, _, _, _, _, _, _, _, h₀, h₁, h₂, h₃, _⟩ := hd
    rw [isFurry_iff_even_openPhotonCount,
      levels_openPhotonCount_three C (hk _) (hk _) (hk _) h₀ h₁ h₂ h₃]
    decide
  · simp [IsFurry, levels_loopPhotonCount_zero C (levels_all_on_cycle C he)]

end QED.TotalProof

end
