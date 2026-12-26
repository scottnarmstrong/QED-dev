/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEnvelope

/-!
# Dividing the spare half power among all momentum coordinates
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}

theorem half (hl : 0 < L) (ℓ : Euclidean L) :
    Standard.pDecay ℓ * (nu ℓ ^ (1/2:ℝ))⁻¹ ≤ envelope ℓ := by
  have hh : ((nu ℓ ^ (extra L)) ^ 4) ^ L = nu ℓ ^ (1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast (nu_pos _).le, ← Real.rpow_mul_natCast (nu_pos _).le]
    congr 1
    unfold extra
    field_simp
    norm_num
  rw [← hh,envelope,Standard.pDecay]
  have h1 : (((nu ℓ ^ (extra L)) ^ 4) ^ L)⁻¹ =
      ∏ _ : Fin L, ((nu ℓ ^ (extra L)) ^ 4)⁻¹ := by simp
  rw [h1, ← Finset.prod_mul_distrib]
  have he := extra_pos hl
  have hn := nu_pos ℓ
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
  have h2 : ((1 + ‖ℓ i‖)^4)⁻¹ * ((nu ℓ ^ (extra L)) ^ 4)⁻¹ =
      ∏ _ : Fin 4, (1 + ‖ℓ i‖)⁻¹ * (nu ℓ ^ (extra L))⁻¹ := by simp [mul_pow]
  rw [h2]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun μ _ => ?_)
  rw [factor,Real.rpow_neg (by positivity),Real.rpow_add (by positivity),Real.rpow_one,mul_inv]
  have hμ := add_le_add_right (show |ℓ i μ| ≤ ‖ℓ i‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (ℓ i) μ) 1
  exact mul_le_mul (inv_anti₀ (by positivity) hμ)
    (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (hμ.trans (add_le_add_right (norm_le_pi_norm ℓ i) 1)) he.le)) (by positivity) (by positivity)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}


variable (O : OpenData C L) (Q : Params) (d : Fin L ≃ PhotonLine C)
variable (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

theorem photon_bound (h : Standard C) (ho : O.phot = d) (hl : 0 < L) :
    ∃ B > (0:ℝ), ∀ ℓ : Euclidean L,
      (sorted (projLines O Q (row d) side) e).maj (projDeg κ O ∘ e) ℓ *
        nu ℓ ^ (1/2:ℝ) ≤ B * envelope ℓ := by
  obtain ⟨B,hB,hb⟩ := h.spatial_growth d O
  refine ⟨B,hB,fun ℓ => ?_⟩
  have hh : (sorted (projLines O Q (row d) side) e).maj (projDeg κ O ∘ e) ℓ =
      (projLines O Q (row d) side).maj (projDeg κ O) ℓ :=
    e.prod_comp (fun i => (1 + ‖rowv ((projLines O Q (row d) side).row i) ℓ‖)^projDeg κ O i *
      ((1 + ‖rowv ((projLines O Q (row d) side).row i) ℓ‖)^2)⁻¹)
  rw [hh,Standard.factor_maj d O Q side ho]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (half hl ℓ) hB.le)
  rw [mul_assoc,mul_left_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Standard.pDecay; positivity)
  have he := zero_lt_one.trans_le (Standard.one_le_eDen d O ℓ)
  have hn := nu_pos ℓ
  field_simp
  rw [← Real.rpow_mul_natCast hn.le]
  norm_num
  rw [mul_comm _ B]
  exact hb ℓ
end Shell

end
end QED.OpenCatalogue.Routing
end
