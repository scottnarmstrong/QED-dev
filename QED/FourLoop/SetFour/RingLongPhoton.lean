/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongMat
public import QED.FourLoop.SetFour.LinkSplit

/-!
# The regulated photon on the path of the full rotation

The difference of the two photon denominators decays like the fourth power of the momentum:
`Tilt.photon` has the exponent four, and `Tilt.photon_coord`, with one component of the momentum in
the numerator, has the exponent three. `Cell.photon_slash` is the same with the slash of the
momentum.
-/

@[expose] public section

open Complex MeasureTheory Filter
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.WickModel (Params)

variable {Ω : Type*} [TopologicalSpace Ω] {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e : Fin m → ℕ}
  {R : Route Ω} {j : Fin m} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} {M : ℝ} {G G' : Ω → CLoops → ℂ}

/-- The class depends only on the values on the path. -/
theorem Tilt.congr (H : Tilt R a e G) (hm : ∀ ω, Measurable (G' ω))
    (h1 : ∀ ω, 0 < R.ε ω → ∀ h τ v, ∀ z ∈ quarter h, G' ω =ᶠ[𝓝 (R.path ω z τ v)] G ω)
    (h2 : ∀ ω τ v, G' ω (R.path ω I τ v) = G ω (R.path ω I τ v)) : Tilt R a e G' where
  meas := hm
  diff ω hω h τ v z hz := (H.diff ω hω h τ v z hz).congr_of_eventuallyEq (h1 ω hω h τ v z hz)
  rect ω hω h v := (H.rect ω hω h v).imp fun _ hK => ⟨hK.1, fun z hz τ => by
    rw [(h1 ω hω h τ v z hz).eq_of_nhds]
    exact hK.2 z hz τ⟩
  flat := H.flat.imp fun _ hK => ⟨hK.1, fun ω τ v => by
    rw [h2]
    exact hK.2 ω τ v⟩
  cont τ v := by
    simp only [h2]
    exact H.cont τ v

theorem Safe.ne (hs : Safe R r q M) {ω : Ω} (hω : 0 < R.ε ω) {h : ℝ} {z : ℂ} (hz : z ∈ quarter h)
    (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    denC M (R.ε ω) (lc r (q ω) (R.path ω z τ v)) ≠ 0 := by
  obtain ⟨η, hη⟩ := hs
  rw [Route.path, lc_tl]
  exact (hη ω).den_ne hω hz.1 hz.2.1 _ _

theorem Safe.flat_ne (hs : Safe R r q M) (ω : Ω) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    denC M (R.ε ω) (lc r (q ω) (R.path ω I τ v)) ≠ 0 := by
  obtain ⟨η, hη⟩ := hs
  rw [Route.path, lc_tl]
  exact (hη ω).den_flat_ne _ _ _

theorem continuous_denC (M ε : ℝ) : Continuous (denC M ε) := by
  unfold denC dotC
  fun_prop

theorem photC_eq (X : Params) (ε : ℝ) (k : Fin 4 → ℂ) :
    photC X ε (dotC k k) = (denC X.mγ ε k)⁻¹ - (denC X.Λ ε k)⁻¹ := rfl

theorem photC_mul {X : Params} {ε : ℝ} {k : Fin 4 → ℂ} (h1 : denC X.mγ ε k ≠ 0)
    (h2 : denC X.Λ ε k ≠ 0) (N : ℂ) : N * photC X ε (dotC k k) =
      ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2) * (N * (denC X.mγ ε k)⁻¹ * (denC X.Λ ε k)⁻¹) := by
  have h : denC X.Λ ε k - denC X.mγ ε k = (X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2 := by
    unfold denC
    ring
  rw [photC_eq, ← h]
  field_simp

variable {X : Params}

/-- A regulated photon with a numerator. -/
theorem Tilt.photon_num (hq : Ray R a j r q) (h1 : Safe R r q X.mγ) (h2 : Safe R r q X.Λ)
    {N : (Fin 4 → ℂ) → ℂ} (hN : Continuous N) {d : ℕ}
    (H : Tilt R a (Pi.single j d) fun ω w =>
      N (lc r (q ω) w) * (denC X.mγ (R.ε ω) (lc r (q ω) w))⁻¹) :
    Tilt R a (Pi.single j (d + 2)) fun ω w =>
      N (lc r (q ω) w) * photC X (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) := by
  have hc (ω : Ω) : Continuous (lc r (q ω)) := (differentiable_lc r (q ω)).continuous
  have T := (H.mul (Tilt.inv hq h2)).const_mul ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2)
  rw [← Pi.single_add] at T
  refine T.congr (fun ω => ?_) (fun ω hω h τ v z hz => ?_) fun ω τ v =>
    photC_mul (h1.flat_ne ω τ v) (h2.flat_ne ω τ v) _
  · simp only [photC_eq]
    exact (hN.comp (hc ω)).measurable.mul
      ((((continuous_denC _ _).comp (hc ω)).measurable.inv).sub
        (((continuous_denC _ _).comp (hc ω)).measurable.inv))
  · filter_upwards [((continuous_denC _ _).comp (hc ω)).continuousAt.eventually_ne
        (h1.ne hω hz τ v), ((continuous_denC _ _).comp (hc ω)).continuousAt.eventually_ne
        (h2.ne hω hz τ v)] with w e1 e2
    exact photC_mul e1 e2 _

theorem Tilt.photon (hq : Ray R a j r q) (h1 : Safe R r q X.mγ) (h2 : Safe R r q X.Λ) :
    Tilt R a (Pi.single j 4) fun ω w =>
      photC X (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) := by
  simpa only [one_mul] using Tilt.photon_num (N := fun _ => 1) hq h1 h2 continuous_const (d := 2)
    (by simpa only [one_mul] using Tilt.inv hq h1)

theorem Tilt.photon_affine (hq : Ray R a j r q) (h1 : Safe R r q X.mγ) (h2 : Safe R r q X.Λ)
    (z : ℂ) (u : Fin 4 → ℂ) :
    Tilt R a (Pi.single j 3) fun ω w => (z + ∑ ν, u ν * lc r (q ω) w ν) *
      photC X (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) :=
  Tilt.photon_num (N := fun k => z + ∑ ν, u ν * k ν) hq h1 h2 (by fun_prop) (d := 1)
    (Tilt.affine hq h1 z u)

/-- The covariant components of a complex momentum. -/
noncomputable def lowerC (k : Fin 4 → ℂ) (μ : Fin 4) : ℂ := ∑ ν, (Minkowski.metric μ ν : ℂ) * k ν

theorem lowerC_cv (k : Fin 4 → ℝ) (μ : Fin 4) : lowerC (cv k) μ = (Minkowski.lower k μ : ℂ) := by
  simp [lowerC, cv, Minkowski.lower]

/-- A regulated photon times a component of its momentum. -/
theorem Tilt.photon_coord (hq : Ray R a j r q) (h1 : Safe R r q X.mγ) (h2 : Safe R r q X.Λ)
    (μ : Fin 4) :
    Tilt R a (Pi.single j 3) fun ω w => lowerC (lc r (q ω) w) μ *
      photC X (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) := by
  simpa only [zero_add, lowerC] using
    Tilt.photon_affine hq h1 h2 0 fun ν => (Minkowski.metric μ ν : ℂ)

/-- A regulated photon times the slash of its momentum. -/
theorem Cell.photon_slash (hq : Ray R a j r q) (h1 : Safe R r q X.mγ) (h2 : Safe R r q X.Λ) :
    Cell R a (Pi.single j 3) fun ω w =>
      photC X (R.ε ω) (dotC (lc r (q ω) w) (lc r (q ω) w)) • slashC (lc r (q ω) w) := fun s t => by
  simp only [Matrix.smul_apply, smul_eq_mul, slashC_apply, mul_comm (photC _ _ _)]
  exact Tilt.photon_affine hq h1 h2 _ _

end QED.FourLoop.Link

end
