/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELinkFlow
public import QED.GradedProof.X0LoopCoeff
import QED.TwoLoop.LoopBoundTwoExact
import QED.TwoLoop.RoutingChange

/-!
# Loop coordinates for open-line contractions

The photon rows of the routing form a square invertible matrix. The fermion rows at vertices
with a photon field also span the loop space, supplying ultraviolet decay after the fermion
counterterm numerators have been absorbed.
-/

public section

namespace QED.ChainProof.SetELink

open QED.WickModel QED.TwoLoop.Routing
open QED.GradedProof.X0 (loopCoeff extPart lineMomentum₂_eq_loopCoeff)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem setE_ext_zero (v : Fin N) : externalMomentum C 0 0 0 v = 0 := by
  classical
  unfold externalMomentum
  simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero, sub_zero]

private theorem setE_routing_homogeneous (y : Fin (loopCount C) → ℝ) (l : Line C) :
    lineMomentum₂ C 0 0 0 (fun s _ => y s) l =
      fun _ => ∑ s : Fin (loopCount C), (loopCoeff C l s : ℝ) * y s := by
  rw [lineMomentum₂_eq_loopCoeff]
  have hzero : extPart C 0 0 0 l = 0 := by
    simp [extPart, setE_ext_zero]
  rw [hzero, add_zero]
  ext c
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem setE_routing_conserved (hV : VerticesConnected C) (y : Fin (loopCount C) → ℝ) :
    ∀ v, inflow (lineMomentum₂ C 0 0 0 (fun s _ => y s)) v = 0 := by
  have hsum : ∑ v, externalMomentum C 0 0 0 v = 0 := by simp [setE_ext_zero]
  intro v
  simpa only [setE_ext_zero, add_zero] using isConserved_lineMomentum₂ hV hsum (fun s _ => y s) v

private theorem setE_loop_coords_zero (y : Fin (loopCount C) → ℝ)
    (h : ∀ l, lineMomentum₂ C 0 0 0 (fun s _ => y s) l = 0) : y = 0 := by
  have he := QED.TwoLoop.Relabel.chordValues_lineMomentum₂ (C := C) rfl 0 0 0 (fun s _ => y s)
  have he0 := QED.TwoLoop.Relabel.chordValues_lineMomentum₂ (C := C) rfl 0 0 0 0
  have hzero : lineMomentum₂ C 0 0 0 (0 : Fin (loopCount C) → Fin 4 → ℝ) = 0 := by
    funext l
    have h' := setE_routing_homogeneous (C := C) 0 l
    change lineMomentum₂ C 0 0 0 (fun _ _ => 0) l = (fun _ => 0)
    simpa [Pi.zero_apply] using h'
  rw [hzero] at he0
  have hz : (fun (s : Fin (loopCount C)) (_ : Fin 4) => y s) = 0 := by
    rw [← he, ← he0]
    congr 1
    exact funext h
  exact funext fun s => congrFun (congrFun hz s) (0 : Fin 4)

/-- The photon rows of the canonical routing have trivial common kernel. -/
theorem setE_photon_rows_span (hE : QED.ThreeLoop.IsOpenLineOnly C) (hV : VerticesConnected C)
    (y : Fin (loopCount C) → ℝ)
    (hy : ∀ g : PhotonLine C, ∑ s : Fin (loopCount C), (loopCoeff C (.inr g) s : ℝ) * y s = 0) :
    y = 0 := by
  let k := lineMomentum₂ C 0 0 0 (fun s _ => y s)
  have hp (g : PhotonLine C) : k (.inr g) = 0 := by
    rw [show k (.inr g) = _ from setE_routing_homogeneous y (.inr g), hy g]
    rfl
  have hf := setE_fermion_momenta_zero_of_photons_zero hE k (setE_routing_conserved hV y) hp
  apply setE_loop_coords_zero y
  rintro (f | g)
  · exact hf f
  · exact hp g

/-- The fermion rows that are not absorbed by counterterms have trivial common kernel. -/
theorem setE_retained_rows_span (hE : QED.ThreeLoop.IsOpenLineOnly C) (hV : VerticesConnected C)
    (y : Fin (loopCount C) → ℝ)
    (hy : ∀ f : FermionLine C, κ f.1.1 ≠ .fermionCt →
      ∑ s : Fin (loopCount C), (loopCoeff C (.inl f) s : ℝ) * y s = 0) :
    y = 0 := by
  let k := lineMomentum₂ C 0 0 0 (fun s _ => y s)
  have hf (f : FermionLine C) (h : κ f.1.1 ≠ .fermionCt) : k (.inl f) = 0 := by
    rw [show k (.inl f) = _ from setE_routing_homogeneous y (.inl f), hy f h]
    rfl
  exact setE_loop_coords_zero y
    (setE_momenta_zero_of_retained_fermions_zero hE k (setE_routing_conserved hV y) hf)

/-- The number of internal photons equals the number of loops on an attached open line. -/
theorem setE_card_photons (hE : QED.ThreeLoop.IsOpenLineOnly C) (hA : ExternalsAttached C)
    (hV : VerticesConnected C) : Fintype.card (PhotonLine C) = loopCount C := by
  let v : Wick.FermionVertex κ := QED.TwoLoop.LoopBound.fermionExt hA 0
  have hN : 0 < N := Nat.zero_lt_of_lt v.1.isLt
  have hno (t : Fin N) : κ t ≠ .photonCt := by
    obtain ⟨u, hu, -⟩ := hE t
    exact hu ▸ u.2
  let e : Wick.FermionVertex κ ≃ Fin N :=
    { toFun := Subtype.val
      invFun := fun t => ⟨t, hno t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : Nat.card (Wick.FermionVertex κ) = N := by
    rw [Nat.card_congr e, Nat.card_fin]
  have hf := QED.TwoLoop.LoopBoundTwo.card_fermionLine_add_eq hA
  have hl := QED.TwoLoop.LoopBoundTwo.loopCount_add_eq hV hN
  rw [hc] at hf
  rw [show Nat.card (Line C) = Nat.card (FermionLine C) + Nat.card (PhotonLine C)
    from Nat.card_sum] at hl
  rw [← Nat.card_eq_fintype_card]
  omega

end QED.ChainProof.SetELink

end
