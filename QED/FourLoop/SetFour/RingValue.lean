/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Statement.KsOuter
public import QED.FourLoop.Statement.OrderNineBlocks
public import QED.TotalProof.LblSetIVa

/-!
# The value of the light-by-light graphs with one polarized photon

`ringValue X` is the light-by-light integral at the regulator parameters `X`, with the regulated
one-loop vacuum polarization in one of the three photons and the Pauli–Villars sum over the mass of
the light-by-light loop. `ringValue_eq` identifies it with `setIVaValue`, and `ringValue_limit` is
the limit of all regulators, in the order of `Cutoffs`; the limit is `a1EightSetIVa`.
-/

@[expose] public section

open Filter Topology Set
open QED.ChainPilot QED.TwoLoop.UnitVPLink QED.TotalProof.Lbl
open QED.ThreeLoop (piHatTwo)
open QED.WickModel (Params)
open QED.OrderNine (Cutoffs)
open QED.ChainProof.RegDecouple (pvC₁ pvC₂ pvValue)

namespace QED.FourLoop.Ring

/-- The three regulated photon propagators, one of them with the regulated one-loop vacuum
polarization, as a function of the squares of the photon momenta. -/
noncomputable def ringWeight (X : Params) (s₀ s₁ s₂ : ℝ) : ℝ :=
  photonD X.mγ X.Λ s₀ * photonD X.mγ X.Λ s₁ * photonD X.mγ X.Λ s₂ *
    (KS.dressed X X s₀ + KS.dressed X X s₁ + KS.dressed X X s₂)

/-- The value with a light-by-light loop of mass `M`, computed in units of `M`. -/
noncomputable def ringFlavour (X : Params) (M : ℝ) : ℝ :=
  lblWith (fun s₀ s₁ s₂ => M ^ 6 * ringWeight X (M ^ 2 * s₀) (M ^ 2 * s₁) (M ^ 2 * s₂)) (X.m / M)

/-- The value with the Pauli–Villars sum over the mass of the light-by-light loop. -/
noncomputable def ringValue (X : Params) : ℝ :=
  ringFlavour X X.m + X.c₁ * ringFlavour X X.M₁ + X.c₂ * ringFlavour X X.M₂

private theorem specJ_eq {m M s : ℝ} (hm : 0 < m) (hM : 0 < M) (hs : 0 ≤ s) :
    QED.TwoLoop.UnitVPLink.specJ (M / m) (s / m ^ 2) = piHatTwo (s / M ^ 2) := by
  rw [← QED.ChainProof.HCValue.specJ_mul_sq hm.ne', mul_div_cancel₀ _ (by positivity)]
  have h := QED.ChainProof.HCValue.specJ_mul_sq hM.ne' M (s / M ^ 2)
  rw [mul_div_cancel₀ _ (by positivity), div_self hM.ne'] at h
  rw [h, QED.Chain.ChainB.specJ_one_eq_piHat (by linarith [div_nonneg hs (sq_nonneg M)])]
  rfl

/-- The flavour sum of the one-loop vacuum polarization in terms of the renormalized function. -/
theorem bubble_eq {X : Params} (hm : 0 < X.m) (h1 : 0 < X.M₁) (h2 : 0 < X.M₂) {s : ℝ}
    (hs : 0 ≤ s) :
    KS.bubble X X s = piHatTwo (s / X.m ^ 2) + pvC₁ X.m X.M₁ X.M₂ * piHatTwo (s / X.M₁ ^ 2) +
      pvC₂ X.m X.M₁ X.M₂ * piHatTwo (s / X.M₂ ^ 2) := by
  have e0 := specJ_eq hm hm hs
  rw [div_self hm.ne'] at e0
  have c1 : QED.TwoLoop.VPUnit.pvC1 (X.M₁ / X.m) (X.M₂ / X.m) = pvC₁ X.m X.M₁ X.M₂ := by
    unfold QED.TwoLoop.VPUnit.pvC1 pvC₁
    rw [div_pow, div_pow, ← sub_div, div_sub_one (by positivity), div_div_div_cancel_right₀
      (by positivity)]
  have c2 : QED.TwoLoop.VPUnit.pvC2 (X.M₁ / X.m) (X.M₂ / X.m) = pvC₂ X.m X.M₁ X.M₂ := by
    unfold QED.TwoLoop.VPUnit.pvC2 pvC₂
    rw [div_pow, div_pow, ← sub_div, div_sub_one (by positivity), div_div_div_cancel_right₀
      (by positivity), ← neg_sub (X.M₁ ^ 2) (X.M₂ ^ 2), ← neg_sub (X.m ^ 2) (X.M₁ ^ 2),
      neg_div_neg_eq]
  unfold KS.bubble QED.Chain.ChainB.jSum QED.Chain.ChainB.deltaM
  rw [e0, specJ_eq hm h1 hs, specJ_eq hm h2 hs, c1, c2]
  ring

private theorem photonD_eq {M : ℝ} (hM : 0 < M) (μ Λ s : ℝ) :
    M ^ 2 * photonD μ Λ (M ^ 2 * s) = photonE (μ / M) (Λ / M) s := by
  rw [QED.ChainProof.HCValue.photonD_mul_sq hM.ne', mul_div_cancel₀ _ (by positivity)]
  rfl

/-- One mass of the light-by-light loop: the value is the regularized integral with the flavour sum
of the vacuum polarization. -/
theorem ringFlavour_eq {X : Params} (hm : 0 < X.m) (h1 : 0 < X.M₁) (h2 : 0 < X.M₂) {M : ℝ}
    (hM : 0 < M) :
    ringFlavour X M = lblDressed (X.m / M) (X.mγ / M) (X.Λ / M) fun s =>
      piHatTwo (M ^ 2 / X.m ^ 2 * s) + pvC₁ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₁ ^ 2 * s) +
        pvC₂ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₂ ^ 2 * s) := by
  rw [lblDressed_eq_lblWith]
  unfold ringFlavour lblWith
  refine congrArg _ (MeasureTheory.setIntegral_congr_fun measurableSet_domain fun q hq => ?_)
  have key : ∀ s₀ s₁ s₂ : ℝ, 0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ →
      M ^ 6 * ringWeight X (M ^ 2 * s₀) (M ^ 2 * s₁) (M ^ 2 * s₂) =
        dressedPhoton (X.mγ / M) (X.Λ / M) (fun s => piHatTwo (M ^ 2 / X.m ^ 2 * s) +
          pvC₁ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₁ ^ 2 * s) +
          pvC₂ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₂ ^ 2 * s)) s₀ s₁ s₂ := by
    intro s₀ s₁ s₂ a0 a1 a2
    have d : ∀ s, 0 ≤ s → KS.dressed X X (M ^ 2 * s) = reg (X.mγ / M) (X.Λ / M) s *
        (piHatTwo (M ^ 2 / X.m ^ 2 * s) + pvC₁ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₁ ^ 2 * s) +
          pvC₂ X.m X.M₁ X.M₂ * piHatTwo (M ^ 2 / X.M₂ ^ 2 * s)) := fun s hs => by
      have r : reg (X.mγ / M) (X.Λ / M) s = s * photonE (X.mγ / M) (X.Λ / M) s := rfl
      unfold KS.dressed
      rw [bubble_eq hm h1 h2 (by positivity), r, ← photonD_eq hM]
      simp only [mul_div_right_comm]
      ring
    unfold ringWeight dressedPhoton
    rw [d _ a0, d _ a1, d _ a2, ← photonD_eq hM, ← photonD_eq hM, ← photonD_eq hM]
    ring
  unfold photonFactor
  beta_reduce
  rw [key _ _ _ (sq_nonneg _) (thirdSq_pos hq.1 hq.2.1 hq.2.2.1).le (sq_nonneg _)]

/-- Under the Pauli–Villars conditions the value is `setIVaValue`. -/
theorem ringValue_eq {X : Params} (hm : 0 < X.m) (h1 : X.m < X.M₁) (h2 : X.m < X.M₂)
    (hPV₁ : 1 + X.c₁ + X.c₂ = 0) (hPV₂ : X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0)
    (hγ : 0 < X.mγ) (hΛ : X.mγ ≤ X.Λ) :
    ringValue X = setIVaValue X.m X.mγ X.Λ X.M₁ X.M₂ := by
  have p1 := hm.trans h1
  have p2 := hm.trans h2
  have h := QED.ChainProof.RegDecouple.flavourSum_eq_pvValue hm h1 h2 hPV₁ hPV₂
    (fun μ Λ M => pvValue X.m (fun μ' Λ' N => setIVaFlavour X.m μ' Λ' M N) μ Λ X.M₁ X.M₂)
    X.mγ X.Λ
  rw [setIVaValue, ← h, ringValue]
  rw [ringFlavour_eq hm p1 p2 hm, ringFlavour_eq hm p1 p2 p1, ringFlavour_eq hm p1 p2 p2,
    pvValue_setIVaFlavour hm hγ hΛ hm p1 p2, pvValue_setIVaFlavour hm hγ hΛ p1 p1 p2,
    pvValue_setIVaFlavour hm hγ hΛ p2 p1 p2]

/-- **The limit of the regulators.** In the order of `Cutoffs`, first the photon regulators and
then the regulator fermions, the value at fixed regulators tends to `a1EightSetIVa`. -/
theorem ringValue_limit {P : Params} (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => |ringValue X - a1EightSetIVa| < η := by
  obtain ⟨RM, h⟩ := regLimitPV_a1EightSetIVa hm η hη
  refine ⟨RM, fun M₁ M₂ c₁ c₂ h1 h2 k1 k2 hPV₁ hPV₂ => ?_⟩
  obtain ⟨δ, hδ, Λ₀, hl⟩ := h M₁ M₂ k1 k2 (QED.ChainProof.RegLink.ne_of_pv hm h1 hPV₁ hPV₂)
  refine ⟨δ, hδ, max Λ₀ δ, fun mγ Λ hγ _ hγδ hΛ => ?_⟩
  have hle : mγ ≤ Λ := hγδ.le.trans ((le_max_right _ _).trans hΛ.le)
  beta_reduce
  rw [ringValue_eq (X := { P with M₁, M₂, c₁, c₂, mγ, Λ }) hm h1 h2 hPV₁ hPV₂ hγ hle]
  exact hl mγ Λ hγ hγδ ((le_max_left _ _).trans_lt hΛ)

end QED.FourLoop.Ring

end
