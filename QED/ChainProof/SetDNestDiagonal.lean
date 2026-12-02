/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestWick

/-!
# The common exterior tensor for set (d)

The photon propagator is diagonal in the chosen coordinates. The three closed-loop indices
are therefore the three open-line indices in their corresponding photon order.
-/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.ChainProof.SetDLink QED.ChainProof.SetANest
open QED.OneLoop (photonPropagator electronPropagator)

private noncomputable def sdPhotonDiagonal (mγ Λ ε : ℝ) (k : Fin 4 → ℝ) (a : Fin 4) :=
  photonPropagator mγ Λ ε k a a

private theorem sd_photon_diagonal (mγ Λ ε : ℝ) (k : Fin 4 → ℝ) (a b : Fin 4) :
    photonPropagator mγ Λ ε k a b =
      if b = a then sdPhotonDiagonal mγ Λ ε k a else 0 := by
  split_ifs with h
  · rw [h]
    rfl
  · have hh : a ≠ b := Ne.symm h
    simp [photonPropagator, Minkowski.metric, hh]

/-- The Lorentz indices on all vertices in a diagonal photon term. -/
@[expose] def sdLor (i : Fin 6) (u : Fin 3 → Fin 4) (μ : Fin 4) : Fin 7 → Fin 4 :=
  ![u 0, u 1, u 2, μ, u (sdOrder i 0), u (sdOrder i 1), u (sdOrder i 2)]

private theorem sd_sum_ite_left (K : ℂ) (g : Fin 4 → ℂ) (a : Fin 4) :
    ∑ x, (if x = a then K else 0) * g x = K * g a := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sd_open_sum_diagonal (P : Params) (m : ℝ) (i : Fin 6)
    (k : Line (repSD i) → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (μ α β : Fin 4)
    (F : (Fin 7 → Fin 4) → ℂ) :
    (∑ l4, ∑ l6, ∑ l5,
      sdOpen P m i k ![u 0, u 1, u 2, μ, l4, l5, l6] α β *
      F ![u 0, u 1, u 2, μ, l4, l5, l6]) =
      sdOpen P m i k (sdLor i u μ) α β * F (sdLor i u μ) := by
  fin_cases i <;>
    simp [sdOpen, sdLor, Fin.prod_univ_three, sdOrder, partnersSD, Fin.castLE,
      sd_photon_diagonal, mul_assoc, ite_mul, mul_ite,
      Finset.sum_ite_eq']
  all_goals exact sd_sum_ite_left _ _ _

private theorem sd_sum_swap_outer (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ a, ∑ x, ∑ b, ∑ c, ∑ y, ∑ z, F a x b c y z) =
    ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a x b c y z := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- The Wick expression with the photon metric contractions evaluated. -/
theorem sd_regulatedAmplitude_diagonal (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (i : Fin 6) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line (repSD i) → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P Φ D (repSD i) 0 pIn kIn k αOut βIn μ =
      ∑ f, (Φ.coeff f : ℂ) * ((I * P.e) ^ 7 * (1 / I) ^ 9 *
        ∑ u₁, ∑ u₀, ∑ u₂,
          sdOpen P (Φ.mass Φ.openLine) i k (sdLor i ![u₀, u₁, u₂] (μ 0))
            (αOut 0) (βIn 0) *
          sdTrace (Φ.mass f) P.ε i k (sdLor i ![u₀, u₁, u₂] (μ 0))) := by
  rw [sd_regulatedAmplitude]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 2
  rw [sd_sum_swap_outer]
  exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
    Finset.sum_congr rfl fun u₂ _ => sd_open_sum_diagonal P _ i k ![u₀, u₁, u₂] _ _ _ _

/-- The open fermion chain multiplied by the three diagonal photon propagators. -/
@[expose] noncomputable def sdExterior (P : Params) (m : ℝ)
    (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) : ℂ :=
  (∏ j : Fin 3, photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ j) (u j) (u j)) *
    (Dirac.gamma (u 0) * electronPropagator m P.ε (p + q - ℓ 0) *
      Dirac.gamma (u 1) * electronPropagator m P.ε (p + sdAbsorbed q ℓ 2) *
      Dirac.gamma (u 2)) α β

/-- In the common routing, the exterior factor agrees for every ordering. -/
theorem sd_open_eq_exterior (P : Params) (m : ℝ) (i : Fin 6) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (μ α β : Fin 4) :
    sdOpen P m i (sdMom i p q ℓ) (sdLor i u μ) α β = sdExterior P m p q ℓ u α β := by
  fin_cases i <;>
    simp [sdOpen, sdExterior, sdMom, sdAbsorbed, sdLor, sdOrder, partnersSD,
      sdFermion, sdPhoton, fvSD, psSD, Line.label, Wick.photonKey, Fin.prod_univ_three]

end QED.ChainProof.SetDNest

end
