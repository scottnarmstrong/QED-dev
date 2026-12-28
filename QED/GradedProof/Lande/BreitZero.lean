/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.Moment
public import QED.GradedProof.X2Seal

/-!
# The LSZ amplitude in the Breit frame as `q → 0`

* `tendsto_legLim_breit`: the photon legs tend to `δ` at `q = 0`;
* `tendsto_sandwich_breit`: sandwiches of a vertex continuous at the rest pair converge;
* `tendsto_lszFive_breit`: the order-`5` amplitude tends to `0`, for vertices which vanish between
  on-shell spinors at `q = 0` (the charge condition);
* `eq_of_isSpinFormFactorPair`: spin form-factor pairs are unique for `q² > 0`;
* `isLSZResponseMomentPart_of_pauli`: the moment is `e a / (2m)` if the amplitude tends to `0` and
  `F₂ → a`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

open QED.GradedProof.X2 (legLim zLim_photonLeg_spacelike lszFive)

section Legs

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- **The photon legs at `q → 0` in the Breit frame.** -/
theorem tendsto_legLim_breit (rep : F → F) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hmass : ∀ g, m₀ ≤ Φ.mass g) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : IsRenormalizedThrough P Φ D rep 2) {d : ℕ} (hd : d < 3) (m : ℝ) (ν μ : Fin 4) :
    Tendsto (fun q => legLim P Φ D rep m₀ d (breitOut m q - breitIn m q) ν μ) (𝓝 0)
      (𝓝 (if d = 0 ∧ ν = μ then 1 else 0)) := by
  obtain ⟨G, hG, hGc, hG0⟩ := X1E.zLim_photonLeg_self P Φ D rep m₀ hm₀ hmass hmγ hΛ hrep hPV₁
    hPV₂ hD hd ν μ
  have hk : Tendsto (fun q => breitOut m q - breitIn m q) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun q => breitOut m q - breitIn m q :=
      (continuous_breitOut (m := m)).sub (continuous_breitIn (m := m))
    have h0 := h.tendsto 0
    rwa [breitOut_zero, sub_self] at h0
  rw [← hG0]
  refine (hGc.tendsto.comp hk).congr' ?_
  filter_upwards [hk.eventually hG] with q hq
  obtain ⟨G', hG', -, hG'0⟩ := zLim_photonLeg_spacelike
    (q := breitOut m q - breitIn m q) (by rw [dot_breit_sub]; positivity) P Φ D rep m₀ hm₀ hmass
    hmγ hΛ hrep hPV₁ hPV₂ hD hd ν μ
  exact (tendsto_nhds_unique hq hG'.self_of_nhds).trans hG'0

end Legs

section Sandwich

variable {m : ℝ} (hm : 0 < m)
include hm

/-- **Sandwiches converge as `q → 0` in the Breit frame.** -/
theorem tendsto_sandwich_breit
    {V : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV : ContinuousAt V (breitIn m 0, breitIn m 0)) (s' s : Fin 2) (ν : Fin 4) :
    Tendsto (fun q => Dirac.bar (Dirac.spinor m (breitOut m q) s') ⬝ᵥ
        (V (breitOut m q, breitIn m q) ν *ᵥ Dirac.spinor m (breitIn m q) s)) (𝓝 0)
      (𝓝 (Dirac.bar (Dirac.spinor m (breitIn m 0) s') ⬝ᵥ
        (V (breitIn m 0, breitIn m 0) ν *ᵥ Dirac.spinor m (breitIn m 0) s))) := by
  have hw : Continuous fun q => Dirac.bar (Dirac.spinor m (breitOut m q) s') := by
    simp only [Dirac.bar]
    exact (continuous_spinor_breitOut hm s').star.matrix_vecMul continuous_const
  have hw' := hw.tendsto 0
  rw [breitOut_zero] at hw'
  have hu := (continuous_spinor_breitIn hm s).tendsto 0
  have hx : Tendsto (fun q => (breitOut m q, breitIn m q)) (𝓝 0)
      (𝓝 (breitIn m 0, breitIn m 0)) := by
    have h := ((continuous_breitOut (m := m)).prodMk (continuous_breitIn (m := m))).tendsto 0
    rwa [breitOut_zero] at h
  have hVν := (tendsto_pi_nhds.1 hV.tendsto ν).comp hx
  have hVu := ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hVν.prodMk_nhds hu)
  exact ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hw'.prodMk_nhds hVu)

end Sandwich

/-- **The order-`5` amplitude tends to `0` in the Breit frame.** -/
theorem tendsto_lszFive_breit (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (rep : F → F) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hmass : ∀ g, m₀ ≤ Φ.mass g) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : IsRenormalizedThrough P Φ D rep 2)
    {V₁ V₂ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV₁ : ContinuousAt V₁ (breitIn (Φ.mass Φ.openLine) 0, breitIn (Φ.mass Φ.openLine) 0))
    (hV₂ : ContinuousAt V₂ (breitIn (Φ.mass Φ.openLine) 0, breitIn (Φ.mass Φ.openLine) 0))
    (h0 : ∀ (s' s : Fin 2) (μ : Fin 4),
      Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) 0) s') ⬝ᵥ
        (V₂ (breitIn (Φ.mass Φ.openLine) 0, breitIn (Φ.mass Φ.openLine) 0) μ *ᵥ
          Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) 0) s) = 0)
    (s' s : Fin 2) (μ : Fin 4) :
    Tendsto (fun q => lszFive P Φ D rep m₀
        (V₁ (breitOut (Φ.mass Φ.openLine) q, breitIn (Φ.mass Φ.openLine) q))
        (V₂ (breitOut (Φ.mass Φ.openLine) q, breitIn (Φ.mass Φ.openLine) q))
        (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) s' s μ) (𝓝 0) (𝓝 0) := by
  have hm : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  have L := fun (d : ℕ) (hd : d < 3) (ν : Fin 4) => tendsto_legLim_breit P Φ D rep m₀ hm₀ hmass hmγ
    hΛ hrep hPV₁ hPV₂ hD hd (Φ.mass Φ.openLine) ν μ
  have t2 := tendsto_sandwich_breit hm hV₂ s' s μ
  have t1 := tendsto_finsetSum Finset.univ fun ν _ =>
    (L 1 (by norm_num) ν).mul (tendsto_sandwich_breit hm hV₁ s' s ν)
  have t0 := tendsto_finsetSum Finset.univ fun ν _ =>
    (L 2 (by norm_num) ν).mul (tendsto_sandwich_breit hm (V := fun _ ν =>
      (Matrix.of fun i j => (P.e : ℂ) * Dirac.gamma ν i j)) continuousAt_const s' s ν)
  have t := (t2.add t1).add t0
  simpa [lszFive, h0] using t

/-! ### Uniqueness of spin form-factor pairs, and the moment -/

/-- **Spin form-factor pairs are unique** at on-shell pairs with `q² > 0`. -/
theorem eq_of_isSpinFormFactorPair {e m : ℝ} (he : e ≠ 0) (hm : 0 < m) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2) (hp0' : 0 < p' 0)
    (hp0 : 0 < p 0) (hq : 0 < Minkowski.dot (p' - p) (p' - p))
    {M : Fin 2 → Fin 2 → Fin 4 → ℂ} {G G' : ℂ × ℂ} (hG : IsSpinFormFactorPair e m p' p M G)
    (hG' : IsSpinFormFactorPair e m p' p M G') : G = G' := by
  set V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun μ => (e : ℂ) • (G.1 • Dirac.gamma μ -
    (I / (m : ℂ) * G.2) • ∑ ν, ((Minkowski.lower (p' - p) ν : ℝ) : ℂ) • Dirac.lorentzGen μ ν)
    with hV
  have hVG : QED.OneLoop.IsFormFactorPair e m p' p V G := fun μ u w _ _ => by
    simp only [hV, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have key := X2.isSpinFormFactorPair_iff_shift (c := 0) (κ := 0) hm hp' hp hp0' hp0
    (M := M) (V := V) (fun s' s μ => by
      rw [hG s' s μ]
      simp only [hV, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring) hVG G'
  have h := key.1 hG'
  simp only [sub_zero, zero_mul, Prod.mk.eta] at h
  exact (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hp hq hVG).trans
    (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hp hq h).symm

/-- **The moment from the Pauli limit**: if near `q = 0⁺` the order-`K` amplitudes `M q` in the
Breit frame exist, their time component tends to `0`, and `F₂ → a`, the moment is `e a / (2m)`. -/
theorem isLSZResponseMomentPart_of_pauli {P : Params} {F : Type} [Fintype F] [DecidableEq F]
    {Φ : Lepton.Flavors F} {D : Counterterms F} {K : ℕ} {e a : ℝ} (he : e ≠ 0)
    (hm : 0 < Φ.mass Φ.openLine) {M : ℝ → Fin 2 → Fin 2 → Fin 4 → ℂ}
    (hM : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsLSZAmplitudePart P Φ D K (breitOut (Φ.mass Φ.openLine) q)
      (breitIn (Φ.mass Φ.openLine) q) (M q))
    (hM0 : Tendsto (fun q => M q 0 0 0) (𝓝[>] 0) (𝓝 0))
    (hF : ∀ η > 0, ∀ᶠ q in 𝓝[>] (0 : ℝ), ∃ G : ℂ × ℂ, IsSpinFormFactorPair e
      (Φ.mass Φ.openLine) (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) (M q)
        G ∧ ‖G.2 - a‖ < η) :
    IsLSZResponseMomentPart P Φ D K (e * a / (2 * Φ.mass Φ.openLine)) := by
  classical
  set m := Φ.mass Φ.openLine
  set G : ℝ → ℂ × ℂ := fun q => if h : ∃ G : ℂ × ℂ, IsSpinFormFactorPair e m (breitOut m q)
    (breitIn m q) (M q) G then h.choose else 0 with hGdef
  have hG : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) (M q) (G q) := by
    filter_upwards [hF 1 one_pos] with q ⟨G', hG', _⟩
    have h : ∃ G : ℂ × ℂ, IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) (M q) G :=
      ⟨G', hG'⟩
    simp only [hGdef, dite_eq_left h]
    exact h.choose_spec
  have hG2 : Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hF η hη, hG, self_mem_nhdsWithin] with q ⟨G', hG', hb⟩ hq (hq0 : 0 < q)
    rw [dist_eq_norm, eq_of_isSpinFormFactorPair he hm (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) (by rw [dot_breit_sub]; positivity) hq hG']
    exact hb
  have hG1 := tendsto_fst_zero hm he hG hM0 hG2
  exact isLSZResponseMomentPart_of_tendsto hm hM hG (by simpa using hG1.add hG2)

end QED.GradedProof.Lande

end
