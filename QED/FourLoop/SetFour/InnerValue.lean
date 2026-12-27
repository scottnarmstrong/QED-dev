/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEpsFlow
public import QED.FourLoop.SetFour.LinkValue

/-!
# Group IV(d): from the projection of the limit to the form factor

* `value_of_law`: an amplitude with the symmetries of `Soft.Law` whose Pauli projection converges
  along the canonical pairs has, at every pair of momenta on the mass shell with a small momentum
  transfer, a limit with a Pauli form factor close to this value;
* `linkDiff_limitVertex`: the limit of the outer integral is differentiable at rest;
* `tendsto_projected_of`: the Pauli projection of an amplitude that equals `outerAmp` converges to
  the projection `linkProj` of `limitVertex`;
* `vertexValue_of_regLimit`: values at fixed regulators which converge in the order of the cutoffs
  give the vertex value.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetECtNumLink
open QED.FourLoop.SetThree
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)

namespace QED.FourLoop.InnerLight

variable {X : Params} {D : Ct} {Y : Amplitude}

/-- **The form factor from the projection along the canonical pairs.** -/
theorem value_of_law (h : Physical X) (L : Soft.Law Y X D) {w : ℂ}
    (H : Tendsto (Soft.projected Y X D) (𝓝[>] 0) (𝓝 w)) {η : ℝ} (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (Y X D p' p) V) ∧
      ∀ V, Approaches (Y X D p' p) V → test X p' p V fun z =>
        ‖z - 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * w‖ < η := by
  set N : ℂ := 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 with hNdef
  have hN : 0 < ‖N‖ := norm_pos_iff.2 (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _
    (ofReal_ne_zero.2 Real.pi_ne_zero))) (pow_ne_zero _ (ofReal_ne_zero.2 h.he)))
  obtain ⟨Q, hQ, hu⟩ := L.cov.uniform_of_tendsto X.e H (η / ‖N‖) (div_pos hη hN)
  refine ⟨Q, hQ, fun p' p hs => ?_⟩
  have ht : QED.ChainProof.IsPairQ X.m p' p :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  refine ⟨L.cov.exists' _ _ ht, fun V hV => ⟨(L.factors h.toRegulated ht hV).exists, ?_⟩⟩
  intro F hF
  have hf : F.2 = QED.OneLoop.formFactorProj₂ X.e X.m p' p V := by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair h.he h.hm.ne' hs.1 hs.2.1
      hs.2.2.2.2.1 hF]
  have hh := hu p' p ht hs.2.2.2.2.2 V hV
  rw [show observable X F = N * F.2 by rw [observable, hNdef, div_mul_eq_mul_div],
    ← mul_sub, norm_mul, hf, mul_comm]
  exact (lt_div_iff₀ hN).mp hh

/-- The limit of the outer integral is differentiable at rest, jointly in both external momenta. -/
theorem linkDiff_limitVertex (h : Physical X) {c : Fin 3 → ℝ} (hc : Shifts X.m X.mγ c) :
    LinkDiff X.m (limitVertex X c) := by
  obtain ⟨A, hA, hL⟩ := (smooth_outerAmp h hc).exists_linkDiff
  intro μ i j
  refine (hA μ i j).congr_of_eventuallyEq ?_
  filter_upwards [hL, eventually_outerAmp h hc] with x h1 h2
  exact tendsto_nhds_unique (h2 μ i j) (h1 μ i j)

/-- Shifts of the energies by a quarter of the photon mass. -/
theorem shifts_quarter (h : Physical X) : Shifts X.m X.mγ fun _ => X.mγ / 4 := by
  have h1 := h.hγ
  have h2 := h.ht
  refine ⟨fun _ => by positivity, fun _ => by linarith, ?_⟩
  simp only [Fin.sum_univ_three]
  linarith

/-- **The Pauli projection along the canonical pairs** of an amplitude that is the outer integral
at every prescription in `(0, 1]`. -/
theorem tendsto_projected_of (h : Physical X) (L : Soft.Law Y X D) {c : Fin 3 → ℝ}
    (hc : Shifts X.m X.mγ c)
    (H : ∀ ε, 0 < ε → ε ≤ 1 → ∀ p' p, Y X D p' p ε = outerAmp X ε p' p) :
    Tendsto (Soft.projected Y X D) (𝓝[>] 0)
      (𝓝 ((X.e : ℂ)⁻¹ * linkProj X.m (limitVertex X c))) := by
  refine tendsto_pauliAtCanonical_linkProj L.cov (linkDiff_limitVertex h hc) ?_
  filter_upwards [eventually_outerAmp h hc] with x hx _ μ i j
  refine (hx μ i j).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  rw [H ε hε.1 hε.2]

/-- **From fixed regulators to the limit.** At all admissible regulators with `mγ ≤ m` let the
amplitude have, close to zero momentum transfer, a Pauli form factor close to the number `v`, and let
`v` tend to `A` in the order of the cutoffs. Then the amplitude has the vertex value `A`. -/
theorem vertexValue_of_regLimit {P : Params} {Y : Amplitude} (he : P.e ≠ 0) (hm : 0 < P.m)
    {v : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {A : ℝ}
    (hY : ∀ X D, Physical X → lower X D → X.mγ ≤ X.m → ∀ η : ℝ, 0 < η →
      ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (Y X D p' p) V) ∧
        ∀ V, Approaches (Y X D p' p) V → test X p' p V fun z =>
          ‖z - (v X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)‖ < η)
    (hv : QED.ChainProof.RegLink.RegLimitPV A (v P.m)) :
    QED.ChainPilot.KS.VertexValue Y P A := by
  intro η hη
  have hc : Cutoffs P fun X => X.m = P.m ∧ X.mγ ≤ X.m ∧
      |v X.m X.mγ X.Λ X.M₁ X.M₂ - A| < η / 2 := by
    obtain ⟨R, hR⟩ := hv (η / 2) (half_pos hη)
    refine ⟨R, fun M₁ M₂ c₁ c₂ h1 h2 h3 h4 h5 h6 => ?_⟩
    obtain ⟨δ, hδ, L, hL⟩ := hR M₁ M₂ h3 h4 (QED.ChainProof.RegLink.ne_of_pv hm h1 h5 h6)
    refine ⟨min δ P.m, lt_min hδ hm, L, fun μ Λ h7 _ h8 h9 => ⟨rfl, ?_, ?_⟩⟩
    · exact (h8.trans_le (min_le_right _ _)).le
    · exact hL μ Λ h7 (h8.trans_le (min_le_left _ _)) h9
  refine (QED.ChainPilot.KS.physical he hm).zip hc fun X _ _ hX h => ?_
  refine ⟨hX.1.toRegulated.lower_exists, fun D hD => ?_⟩
  obtain ⟨Q, hQ, hq⟩ := hY X D hX.1 hD h.2.1 _ (half_pos hη)
  refine ⟨Q, hQ, fun p' p hs => ⟨(hq p' p hs).1, fun V hV => ?_⟩⟩
  refine ⟨((hq p' p hs).2 V hV).1, fun F hF => ?_⟩
  have h1 := ((hq p' p hs).2 V hV).2 F hF
  have h2 : ‖(v X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ) - (A : ℂ)‖ < η / 2 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact h.2.2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (observable X F)
    (v X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ) (A : ℂ)
  linarith

end QED.FourLoop.InnerLight

end
