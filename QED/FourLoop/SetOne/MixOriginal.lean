/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixResult

/-!
# Integrability of both stages for every selected contraction

Carry the routed proof back by an explicit right inverse and then
transport it to the entire labelled orbit.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}


theorem undo (M H : Matrix (Fin d) (Fin d) ℤ) (e : M * H = 1)
    (a : Fin d → Momentum) (f : (Fin d → Momentum) → ℂ)
    (h : jointEnergyFirstIntegrable d (fun ℓ => f ((fun i => ∑ j, M i j • ℓ j) + a))) :
    jointEnergyFirstIntegrable d f := by
  have hd : M.det * H.det = 1 := by rw [← Matrix.det_mul,e,Matrix.det_one]
  have hu : IsUnit H.det := ⟨⟨_,M.det,(mul_comm ..).trans hd,hd⟩,rfl⟩
  let b := fun i => -(∑ j, H i j • a j)
  have he (ℓ : Fin d → Momentum) :
      (fun i => ∑ j, M i j • (((fun i => ∑ j, H i j • ℓ j) + b) j)) + a = ℓ := by
    funext i
    change (∑ j, M i j • ((∑ k, H j k • ℓ k) + b j)) + a i = ℓ i
    simp only [b,← sub_eq_add_neg,← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,← Matrix.mul_apply,e,Matrix.one_apply,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,sub_add_cancel]
  have hi := jointEnergyFirstIntegrable_comp_matrix_add d _ H hu b h
  simp only [he] at hi
  exact hi

theorem Valid.original (h : Valid X gr) (ha : Aligned X) (hi : Invertible X)
    (p' p : Momentum) (t : Ends)
    (hj : jointEnergyFirstIntegrable (L A B) (raw P D A B p' p t)) :
    jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P (flavors P) D C gr (fun _ => p) (fun _ => p'-p)
          (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) := by
  rw [h.loops]
  obtain ⟨H,hH⟩ := hi
  apply undo (matrix X) H (Matrix.ext hH) (offset X p' p)
  have hn : (fermionSign C:ℂ) ≠ 0 := by rw [h.signs];simp
  have hv := Spectral.Path.jint_scale ((fermionSign C:ℂ)⁻¹) hj
  simp only [← h.integrand P D p' p t, inv_mul_cancel_left₀ hn,
    lineMomentum₂_of_routing _ (h.conserved ha p' p) (matrix X) _ (h.map p' p)] at hv
  exact hv

theorem all_selected (h : PositiveData P D) (hc : selects table C gr)
    {pOut pIn kIn : Fin 1 → Momentum} (hmom : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P (flavors P) D C gr pIn kIn
          (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  obtain ⟨E,he,ρ,hκ,rfl,rfl⟩ := hc
  refine jointEnergyFirstIntegrable_relabelK_graded (flavors P) P D ρ hκ E.irreducible E.row.grad
    (by simpa using hmom) _ _ _ ?_
  obtain ⟨Y,hy,ha,hi⟩ := routed _ E he
  let t : Ends := (αOut 0,βIn 0,μ 0)
  have hj := (reduce_raw h (ready h (pOut 0) (pIn 0) t) E.tag).joint
  have hh := hy.original ha hi (pOut 0) (pIn 0) t hj
  have hk : pOut 0 - pIn 0 = kIn 0 := by rw [hmom];abel
  have u {T : Type} (v : Fin 1 → T) : (fun _ : Fin 1 => v 0) = v := by
    funext i
    rw [Subsingleton.elim i 0]
  dsimp only [t] at hh
  simp only [hk,u] at hh
  exact hh

end QED.ChainPilot.Mixed
end
