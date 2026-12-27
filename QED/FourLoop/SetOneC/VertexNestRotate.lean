/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestInner
public import QED.TwoLoop.JointIntegralInvariance

/-!
# Tilted energies in other loop momenta

The energies of a connected graph can also be tilted when its loop momenta are changed by an
integer matrix of determinant `±1` and a shift. The power counting is not changed, because such a
matrix preserves volume.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.PowerCounting QED.TwoLoop QED.WickModel QED.Graded QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Bridge QED.ChainProof.SetALinkV
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop.Relabel
open scoped Classical

attribute [-instance] QED.FourLoop.decidablePartner

variable {L : ℕ}

theorem preserves_real {M : Matrix (Fin L) (Fin L) ℤ} (h : IsUnit M.det) :
    MeasurePreserving (matrixAct ℝ M) volume volume := by
  have hf : |LinearMap.det (matrixAct ℝ M)| = 1 := by
    rw [det_matrixAct_real, abs_intCast_det_eq_one h]
  have h0 : LinearMap.det (matrixAct ℝ M) ≠ 0 := fun e => by
    rw [e, abs_zero] at hf; exact zero_ne_one hf
  refine ⟨(matrixAct ℝ M).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0, abs_inv, hf, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem preserves_vec {M : Matrix (Fin L) (Fin L) ℤ} (h : IsUnit M.det) :
    MeasurePreserving (matrixAct Vec M) volume volume := by
  have hf : |LinearMap.det (matrixAct Vec M)| = 1 := by
    rw [det_matrixAct_pi 4, abs_pow, abs_intCast_det_eq_one h, one_pow]
  have h0 : LinearMap.det (matrixAct Vec M) ≠ 0 := fun e => by
    rw [e, abs_zero] at hf; exact zero_ne_one hf
  refine ⟨(matrixAct Vec M).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0, abs_inv, hf, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- The row of a line after the change of the loop momenta. -/
def changed (M : Matrix (Fin L) (Fin L) ℤ) (r : Fin L → ℤ) : Fin L → ℤ :=
  fun j => ∑ i, r i * M i j

theorem reading_changed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix (Fin L) (Fin L) ℤ) (r : Fin L → ℤ) (x : Fin L → E) :
    reading (changed M r) x = reading r (matrixAct E M x) := by
  simp only [reading, changed, matrixAct_apply, Int.cast_sum, Int.cast_mul, Finset.sum_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, Int.cast_smul_eq_zsmul ℝ (M i j)]

theorem momentum_changed (M : Matrix (Fin L) (Fin L) ℤ) (r : Fin L → ℤ) (q : Vec)
    (a ℓ : Loops L) : momentum r q (matAct M ℓ + a) =
      momentum (changed M r) (q + reading r a) ℓ := by
  have h := reading_changed M r ℓ
  simp only [reading] at h
  simp only [momentum, reading, h, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have e : (∑ s, (r s : ℝ) • matrixAct Vec M ℓ s) = ∑ s, (r s : ℝ) • matAct M ℓ s := rfl
  rw [e]
  abel

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ} {F : Type}
  [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
  {g : Grading κ}

/-- **Tilted energies after a change of the loop momenta.** -/
theorem rotation_changed (hL : loopCount C = L) (hc : External C)
    (hd : PowerCounting.Shared Φ D g C) (hv : PV Φ.mass Φ.coeff) (hε : 0 < P.ε)
    {M : Matrix (Fin L) (Fin L) ℤ} (hM : IsUnit M.det) (a : Loops L) (pOut pIn : Fin nf → Vec)
    (kIn : Fin na → Vec) (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Rotates s fun ℓ : Loops L => Graded.regulatedAmplitude P Φ D C g pIn kIn
      (lineMomentum₂ C pOut pIn kIn (matAct M ℓ + a)) αOut βIn μ := by
  subst hL
  set q : Line C → Vec := fun f => extPart C pOut pIn kIn f + reading (coefficients C f) a
  filter_upwards [Ioo_mem_nhdsGT (width_pos hε q)] with s hs
  have piece (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4) :
      Rotates s fun ℓ : Loops (loopCount C) => term P Φ D g α β lor
        (lineMomentum₂ C pOut pIn kIn (matAct M ℓ + a)) := by
    by_cases ha : Permitted α β C
    · obtain ⟨W⟩ := closed Φ hv (massCount (C := C) α β) (parity α β)
      refine (Rotates.sum Finset.univ (fun r (ℓ : Loops (loopCount C)) => W.weight r * ∏ i,
        (numerators P Φ D g α β lor C i (momentum (changed M (coefficients C i)) (q i) ℓ) *
          dProd P.ε (full P (particle Φ (W.den r)) i)
            (momentum (changed M (coefficients C i)) (q i) ℓ))) fun r _ => ?_).congr fun ℓ => ?_
      · have hp := paid_map Φ (W.pass r)
        obtain ⟨h₁, h₄⟩ := both hc (adequate P α β ha hp)
        refine lines _ q _ (degrees α β C) _ (polynomial P Φ D g α β lor) (proper P α β ha hp)
          ?_ ?_ hε hs.1 hs.2 _
        · refine ((preserves_real hM).integrable_comp_of_integrable h₁).congr
            (.of_forall fun x => ?_)
          simp only [Function.comp, factorBound, reading_changed]
          rfl
        · refine ((preserves_vec hM).integrable_comp_of_integrable h₄).congr
            (.of_forall fun x => ?_)
          simp only [Function.comp, factorBound, reading_changed]
          rfl
      · rw [term, value_real Φ W hε, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, pieces]
        simp only [momentum_eq, momentum_changed, q]
    · refine (Rotates.zero s).congr fun ℓ => ?_
      rw [term, skeleton, forbidden P Φ D g α β lor ha
        (fun f => lineMomentum₂ C pOut pIn kIn (matAct M ℓ + a) (.inl f)), zero_mul, zero_mul]
  have h := Rotates.sum Finset.univ _ fun α _ => Rotates.sum Finset.univ _ fun β _ =>
    Rotates.sum Finset.univ _ fun lor _ =>
      Rotates.scale (boundary P Φ D g α β lor pIn kIn αOut βIn μ C) (piece α β lor)
  exact h.congr fun ℓ => combine P Φ D g pIn kIn _ αOut βIn μ hd hε.ne'

end

end QED.FourLoop.DressedLoop.Nest

end
