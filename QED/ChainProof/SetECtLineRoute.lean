/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.RoutingChange
public import QED.TwoLoop.RelabelInvariance
public import QED.TwoLoop.JointIntegralInvariance

/-!
# The value of an open-line contraction in a chosen integral routing

`contractionValue₂_eq_of_rows`: the value (T₁₀) is the energy-first integral of the amplitude at
the line momenta `rowMom` with integer coefficients of the loop momenta and of `p`, `p'`, if these
are conserved at every vertex and the coefficients of the loop momenta on the chords have
determinant `±1`. Both conditions are decidable statements about integers.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Routing QED.TwoLoop.Relabel

namespace QED.ChainProof.SetECtLine

variable {N L : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The momentum `∑ s, row f s ℓ_s + ext f 0 p + ext f 1 p'` of the line `f`. -/
def rowMom {X : Type*} (row : X → Fin L → ℤ) (ext : X → Fin 2 → ℤ) (p p' : Fin 4 → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (f : X) : Fin 4 → ℝ :=
  ∑ s, row f s • ℓ s + (ext f 0 • p + ext f 1 • p')

/-- The integer inflow at the vertex `v`. -/
def inflowZ (C : Contraction 1 1 κ) (c : Line C → ℤ) (v : Fin N) : ℤ :=
  ∑ g, ((if g.ends.2 = v then c g else 0) - (if g.ends.1 = v then c g else 0))

/-- The coefficients of `p`, `p'` in the external momentum at `v`, for photon momentum
`p' - p`. -/
def extZ (C : Contraction 1 1 κ) (v : Fin N) : Fin 2 → ℤ :=
  ![(if ∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inr t) = .inl 0 then 1 else 0) -
      (if ∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl 0) = .inr a then 1 else 0),
    (if ∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl 0) = .inr a then 1 else 0) -
      (if ∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inl 0) = .inr t then 1 else 0)]

theorem externalMomentum_eq_extZ (p p' : Fin 4 → ℝ) (v : Fin N) :
    externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p' - p) v =
      extZ C v 0 • p + extZ C v 1 • p' := by
  unfold externalMomentum
  simp only [Fin.sum_univ_one, extZ, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> simp <;> abel

/-- Integer conservation gives conservation of `rowMom`. -/
theorem isConserved_rowMom {row : Line C → Fin L → ℤ} {ext : Line C → Fin 2 → ℤ}
    (hrow : ∀ v s, inflowZ C (fun f => row f s) v = 0)
    (hext : ∀ v r, inflowZ C (fun f => ext f r) v + extZ C v r = 0) (p p' : Fin 4 → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    IsConserved C (fun _ => p') (fun _ => p) (fun _ => p' - p) (rowMom row ext p p' ℓ) := by
  intro v
  have hz : ∀ (c : Line C → ℤ) (x : Fin 4 → ℝ),
      inflow (fun f => c f • x) v = inflowZ C c v • x := by
    intro c x
    simp only [inflow, inflowZ, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  have hadd : ∀ P P' : Line C → Fin 4 → ℝ,
      inflow (fun f => P f + P' f) v = inflow P v + inflow P' v := fun P P' =>
    congrFun ((inflowLin C).map_add P P') v
  have hsum : inflow (fun f => ∑ s, row f s • ℓ s) v = ∑ s, inflow (fun f => row f s • ℓ s) v := by
    have h := congrFun (map_sum (inflowLin C) (fun s f => row f s • ℓ s) Finset.univ) v
    simp only [Finset.sum_apply] at h
    refine Eq.trans ?_ h
    change _ = inflow (∑ s, fun f => row f s • ℓ s) v
    congr 1
    funext f
    simp only [Finset.sum_apply]
  have h0 := hext v 0
  have h1 := hext v 1
  unfold rowMom
  rw [hadd, hadd, hsum, hz, hz, externalMomentum_eq_extZ]
  simp only [hz, hrow, zero_smul, Finset.sum_const_zero, zero_add]
  rw [show inflowZ C (fun f => ext f 0) v • p + inflowZ C (fun f => ext f 1) v • p' +
      (extZ C v 0 • p + extZ C v 1 • p') = (inflowZ C (fun f => ext f 0) v + extZ C v 0) • p +
        (inflowZ C (fun f => ext f 1) v + extZ C v 1) • p' by simp only [add_smul]; abel, h0, h1]
  simp

/-- **The value in a chosen routing.** -/
theorem contractionValue₂_eq_of_rows (Q : Params) (hL : loopCount C = L)
    {row : Line C → Fin L → ℤ} {ext : Line C → Fin 2 → ℤ}
    (hrow : ∀ v s, inflowZ C (fun f => row f s) v = 0)
    (hext : ∀ v r, inflowZ C (fun f => ext f r) v + extZ C v r = 0)
    (hdet : ∀ e : Fin L → Line C, Function.Injective e → (∀ r, IsChord (e r)) →
      IsUnit (Matrix.of fun r s => row (e r) s).det)
    (p' p : Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionValue₂ Q C (fun _ => p') (fun _ => p) (fun _ => p' - p) αOut βIn μ =
      QED.TwoLoop.jointEnergyFirstIntegral L fun ℓ => (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ Q C (fun _ => p) (fun _ => p' - p) (rowMom row ext p p' ℓ)
          αOut βIn μ := by
  rw [contractionValue₂_eq_of_loopCount Q hL]
  let e : Fin L → Line C := fun r => ((chordEquiv (C := C)).symm (Fin.cast hL.symm r)).1
  have he : Function.Injective e := fun r r' h => by
    have := (chordEquiv (C := C)).symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  let M : Matrix (Fin L) (Fin L) ℤ := Matrix.of fun r s => row (e r) s
  let a : Fin L → Fin 4 → ℝ := fun r => ext (e r) 0 • p + ext (e r) 1 • p'
  have hM : IsUnit M.det := hdet e he fun r => ((chordEquiv (C := C)).symm _).2
  have hP : ∀ ℓ, rowMom row ext p p' ℓ = lineMomentum₂ C (fun _ => p') (fun _ => p)
      (fun _ => p' - p) (matAct M ℓ + a) := by
    intro ℓ
    have hval : matAct M ℓ + a = chordValues hL (rowMom row ext p p' ℓ) := rfl
    rw [hval]
    funext f
    exact eq_lineMomentum₂_of_isConserved (isConserved_rowMom hrow hext p p' ℓ)
      (fun g hg => (chordMomentum_chordValues hL _ hg).symm) f
  simp only [hP]
  exact (QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add L
    (fun ℓ => (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ * regulatedAmplitude₂ Q C (fun _ => p)
      (fun _ => p' - p) (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p' - p) ℓ)
        αOut βIn μ) M hM a).symm

end QED.ChainProof.SetECtLine

end
