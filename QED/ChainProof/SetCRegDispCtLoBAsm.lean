/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.VPHalfAtGenFubini
public import QED.TwoLoop.VPHalfAtAssemblyLimit

/-!
# One inserted vacuum polarization on an abstract vertex

Helper level for the mass part `QED.ChainProof.SetCRegDisp.CBLoBEq` of set (c). The assembly
`QED/TwoLoop/VPHalfAtGenAssembly.lean` inserts the one-loop vacuum polarization
`i Π̂_ε(k²) k² + ε S_ε(k²)` into the vertex with numerator `pauliChain`. Here the vertex is an
arbitrary family `V ε ℓ`; everything the argument needs from it is recorded in two hypotheses:

* `AsmGood P V C`: the pieces `V`, `k² V` and `(k²)ʲ V/(M_f² + x(1-x)k² - iε)` (`j = 1, 2`,
  each flavour mass `M_f`, `0 < x < 1`) are `Good` with one constant for `ε ∈ (0, 1]`;
* the limits of the energy-first integrals of `k² V` and of the `j = 2` spectral pieces.

Results:
* `asmH_eq`, `asmG_eq`: the integration by parts in `x` and the spectral form of the
  `x`-integrand;
* `exists_good_asmG`, `efi_asmH_eq`: uniform bounds and Fubini in `x`;
* **`tendsto_efi_asmH`**: the energy-first integral of `V (i Π̂_ε k² + ε S_ε)` tends to
  `(i c₁ L₀/6) L₁ - ∫₀¹ ∑_f c_f u(x) S(M_f, x) dx`;
* `intervalIntegrable_asmPhi`, `efInt_asmH`;
* **`exists_bound_asmL`**: `V Π̂_ε` (no `k²`) is integrable in both stages with an energy-first
  integral bounded as `ε → 0⁺`, so `ε ∫ V Π̂_ε → 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen

/-! ### Definitions -/

/-- `(k²)ʲ V_ε(k)`. -/
noncomputable def asmPow (V : ℝ → (Fin 4 → ℝ) → ℂ) (j : ℕ) (ε : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  ((Minkowski.dot ℓ ℓ : ℝ) : ℂ) ^ j * V ε ℓ

/-- `(k²)ʲ V_ε(k)/(M² + x(1-x)k² - iε)`. -/
noncomputable def asmSpec (V : ℝ → (Fin 4 → ℝ) → ℂ) (j : ℕ) (M x ε : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  asmPow V j ε ℓ * (fDen M ε x ℓ)⁻¹

/-- `V_ε(k) (i Π̂_ε(k²) k² + ε S_ε(k²))`. -/
noncomputable def asmH (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (ε : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  V ε ℓ * (I * vpLoopEps P ε (Minkowski.dot ℓ ℓ) * (Minkowski.dot ℓ ℓ : ℂ) +
    (ε : ℂ) * vpExtraEps P ε (Minkowski.dot ℓ ℓ))

/-- The `x`-integrand of `asmH`. -/
noncomputable def asmG (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (ε x : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  V ε ℓ * vpRatSum P ε (Minkowski.dot ℓ ℓ) x *
    (I * cOne P * wOne x * (Minkowski.dot ℓ ℓ : ℂ) + (ε : ℂ) * cTwo P * (x : ℂ))

/-- The pointwise limit of the `x`-integrand, from the limits `S M x` of the `j = 2` pieces. -/
noncomputable def asmPhi (P : Params) (S : ℝ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ f, (P.loopCoeff f : ℂ) * (uCoef P x * S (P.mass f) x)

/-- **The uniform bound hypothesis**: `V`, `k² V` and the spectral pieces `j = 1, 2` at every
flavour mass and every `x ∈ (0, 1)` are `Good` with one constant `C` for all `ε ∈ (0, 1]`. -/
def AsmGood (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ G : (Fin 3 → ℝ) → ℝ, (∀ v, 0 ≤ G v) ∧
    Good (asmPow V 0 ε) C G ∧ Good (asmPow V 1 ε) C G ∧
    ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1,
      Good (asmSpec V 1 (P.mass f) x ε) C G ∧ Good (asmSpec V 2 (P.mass f) x ε) C G

/-! ### The decomposition -/

/-- **The outer integrand split into its constant part and the `x`-integral.** -/
theorem asmH_eq (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) {ε : ℝ} (hε : 0 < ε)
    (ℓ : Fin 4 → ℝ) :
    asmH P V ε ℓ =
      (I * cOne P * (1 / 6) * logSum P ε) * asmPow V 1 ε ℓ +
        ((ε : ℂ) * cTwo P * logSum P ε) * asmPow V 0 ε ℓ -
        ∫ x in (0 : ℝ)..1, asmG P V ε x ℓ := by
  set s := Minkowski.dot ℓ ℓ
  set Q := V ε ℓ
  have i1 : IntervalIntegrable (fun x => vpRatSum P ε s x * wOne x) volume 0 1 :=
    ((continuous_vpRatSum P hε s).mul (by unfold wOne; fun_prop)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x => vpRatSum P ε s x * (x : ℂ)) volume 0 1 :=
    ((continuous_vpRatSum P hε s).mul (by fun_prop)).intervalIntegrable 0 1
  have hg : ∫ x in (0 : ℝ)..1, asmG P V ε x ℓ =
      Q * (I * cOne P * s) * (∫ x in (0 : ℝ)..1, vpRatSum P ε s x * wOne x) +
        Q * ((ε : ℂ) * cTwo P) * ∫ x in (0 : ℝ)..1, vpRatSum P ε s x * (x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1
    funext x
    simp only [asmG, Q, s]
    ring
  unfold asmH
  rw [vpLoopEps_eq_spectral P hε, vpExtraEps_eq_spectral P hε, hg]
  simp only [asmPow, cOne, cTwo, logSum, wOne, Q, s]
  ring

/-- **`asmG` in terms of one spectral insertion.** -/
theorem asmG_eq (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (ε x : ℝ) (ℓ : Fin 4 → ℝ) :
    asmG P V ε x ℓ = ∑ f, (P.loopCoeff f : ℂ) *
      (uCoef P x * asmSpec V 2 (P.mass f) x ε ℓ + vCoef P ε x * asmSpec V 1 (P.mass f) x ε ℓ) := by
  simp only [asmG, vpRatSum, asmSpec, asmPow, fDen, uCoef, vCoef, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  ring

/-! ### Uniform bounds -/

/-- **The pieces of `asmH` are `Good` uniformly**: one constant for all `ε ∈ (0, 1]` and
`x ∈ (0, 1)`. -/
theorem exists_good_asmG (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : AsmGood P V C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ G : (Fin 3 → ℝ) → ℝ, (∀ v, 0 ≤ G v) ∧
      Good (asmPow V 0 ε) C' G ∧ Good (asmPow V 1 ε) C' G ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, Good (asmG P V ε x) C' G := by
  set R : ℝ := P.e ^ 2 / (2 * π ^ 2) + P.e ^ 2 / (4 * π ^ 2)
  have hR : 0 ≤ R := by positivity
  set S : ℝ := ‖(P.loopCoeff 0 : ℂ)‖ + ‖(P.loopCoeff 1 : ℂ)‖ + ‖(P.loopCoeff 2 : ℂ)‖
  have hS : 0 ≤ S := by positivity
  have hSR : 1 ≤ 1 + S * R := by nlinarith
  refine ⟨(1 + S * R) * C, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨Gs, hGs, a0, a1, hsp⟩ := hA ε hε hε1
  refine ⟨fun v => (1 + S * R) * Gs v, fun v => by have := hGs v; positivity,
    a0.mono (le_mul_of_one_le_left hC hSR) (fun v => le_mul_of_one_le_left (hGs v) hSR),
    a1.mono (le_mul_of_one_le_left hC hSR) (fun v => le_mul_of_one_le_left (hGs v) hSR),
    fun x hx => ?_⟩
  have hin : ∀ f, Good (fun ℓ => uCoef P x * asmSpec V 2 (P.mass f) x ε ℓ +
      vCoef P ε x * asmSpec V 1 (P.mass f) x ε ℓ) (R * C) (fun v => R * Gs v) := by
    intro f
    obtain ⟨q1, q2⟩ := hsp f x hx
    have h := (q2.mul_le (norm_uCoef_le P hx)).add (q1.mul_le (norm_vCoef_le P hε hε1 hx))
    refine h.mono (le_of_eq ?_) (fun v => le_of_eq ?_)
    · simp only [R]; ring
    · simp only [R]; ring
  have h0' := (hin 0).mul_le (c := (P.loopCoeff 0 : ℂ)) le_rfl
  have h1' := (hin 1).mul_le (c := (P.loopCoeff 1 : ℂ)) le_rfl
  have h2' := (hin 2).mul_le (c := (P.loopCoeff 2 : ℂ)) le_rfl
  have h := (h0'.add h1').add h2'
  refine (h.congr fun ℓ => ?_).mono ?_ ?_
  · rw [asmG_eq, Fin.sum_univ_three]
  · have : S * (R * C) ≤ (1 + S * R) * C := by nlinarith
    simp only [S] at this ⊢
    linarith
  · intro v
    have hv := hGs v
    have : S * (R * Gs v) ≤ (1 + S * R) * Gs v := by nlinarith
    simp only [S] at this ⊢
    linarith

theorem measurable_asmG (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε))
    (ε : ℝ) :
    Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      asmG P V ε q.1.2 (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) := by
  have hℓ : Continuous fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) :=
    Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_snd continuous_fst.fst
  have hs : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      Minkowski.dot (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) :=
    (VertexLimit.continuous_dot_comp hℓ hℓ).measurable
  have hx : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.1.2 := measurable_fst.snd
  have hc : ∀ {r : ((Fin 3 → ℝ) × ℝ) × ℝ → ℝ}, Measurable r →
      Measurable fun q => ((r q : ℝ) : ℂ) := fun hr => Complex.measurable_ofReal.comp hr
  have hA : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      V ε (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) := (hV ε).comp hℓ.measurable
  have hB : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      vpRatSum P ε (Minkowski.dot (Fin.cons q.2 q.1.1 : Fin 4 → ℝ)
        (Fin.cons q.2 q.1.1 : Fin 4 → ℝ)) q.1.2 := by
    unfold vpRatSum vacuumPolarizationFeynmanMass
    refine Finset.measurable_sum _ fun f _ => ?_
    refine (measurable_const.mul (hc ((measurable_const.sub (hx.const_mul 2)).mul hs))).div
      ((hc (measurable_const.add ((hx.mul (measurable_const.sub hx)).mul hs))).sub
        measurable_const)
  have hC : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      I * cOne P * wOne q.1.2 * ((Minkowski.dot (Fin.cons q.2 q.1.1 : Fin 4 → ℝ)
        (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) : ℝ) : ℂ) + (ε : ℂ) * cTwo P * ((q.1.2 : ℝ) : ℂ) := by
    unfold wOne
    exact ((measurable_const.mul (hc (((hx.pow_const 2).div_const 2).sub
      ((hx.pow_const 3).div_const 3)))).mul (hc hs)).add (measurable_const.mul (hc hx))
  exact (hA.mul hB).mul hC

/-! ### Fubini in `x` -/

theorem ae_Ioc_good_asm {F : ℝ → Prop} (h : ∀ x ∈ Ioo (0 : ℝ) 1, F x) :
    ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), F x := by
  filter_upwards [ae_Ioc_mem_Ioo] with x hx using h x hx

/-- **The energy-first integral of `asmH` after Fubini in `x`.** -/
theorem efi_asmH_eq (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε))
    {ε : ℝ} (hε : 0 < ε) {C : ℝ} {G : (Fin 3 → ℝ) → ℝ}
    (h0 : Good (asmPow V 0 ε) C G) (h1 : Good (asmPow V 1 ε) C G)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, Good (asmG P V ε x) C G) :
    energyFirstIntegral (asmH P V ε) =
      (I * cOne P * (1 / 6) * logSum P ε) * energyFirstIntegral (asmPow V 1 ε) +
        ((ε : ℂ) * cTwo P * logSum P ε) * energyFirstIntegral (asmPow V 0 ε) -
        ∫ x in (0 : ℝ)..1, energyFirstIntegral (asmG P V ε x) := by
  obtain ⟨hI, hE⟩ := efi_integral_eq_of_good (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (asmG P V ε) (measurable_asmG P hV ε) (ae_Ioc_good_asm hg)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have e : asmH P V ε = fun ℓ =>
      ((I * cOne P * (1 / 6) * logSum P ε) * asmPow V 1 ε ℓ +
        ((ε : ℂ) * cTwo P * logSum P ε) * asmPow V 0 ε ℓ) -
        ∫ x in Ioc (0 : ℝ) 1, asmG P V ε x ℓ := by
    funext ℓ
    rw [asmH_eq P V hε ℓ, intervalIntegral.integral_of_le zero_le_one]
  rw [e, efi_sub ((h1.1.1.const_mul _).add (h0.1.1.const_mul _)) hI,
    efi_add (h1.1.1.const_mul _) (h0.1.1.const_mul _), efi_const_mul, efi_const_mul, hE]

/-! ### The limit -/

/-- **The pointwise limit of the `x`-integrand**, for `0 < x < 1`. -/
theorem tendsto_efi_asmG (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ} {C : ℝ}
    (hA : AsmGood P V C) {S : ℝ → ℝ → ℂ}
    (hS : ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto
      (fun ε => energyFirstIntegral (asmSpec V 2 (P.mass f) x ε)) (𝓝[>] 0)
      (𝓝 (S (P.mass f) x)))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => energyFirstIntegral (asmG P V ε x)) (𝓝[>] 0) (𝓝 (asmPhi P S x)) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := ev_pos_le_one
  have hq1 : ∀ f, Tendsto (fun ε => vCoef P ε x * energyFirstIntegral
      (asmSpec V 1 (P.mass f) x ε)) (𝓝[>] 0) (𝓝 0) := by
    intro f
    refine tendsto_mul_of_le_eps (K := P.e ^ 2 / (4 * π ^ 2)) (B := C * I5) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact norm_vCoef_le_eps P hε hx
    · filter_upwards [hev] with ε ⟨hε, hε1⟩
      obtain ⟨G, -, -, -, h⟩ := hA ε hε hε1
      exact (h f x hx).1.1.norm_efi_le
  have hlim : Tendsto (fun ε => ∑ f, (P.loopCoeff f : ℂ) *
      (uCoef P x * energyFirstIntegral (asmSpec V 2 (P.mass f) x ε) +
        vCoef P ε x * energyFirstIntegral (asmSpec V 1 (P.mass f) x ε)))
      (𝓝[>] 0) (𝓝 (∑ f, (P.loopCoeff f : ℂ) * (uCoef P x * S (P.mass f) x + 0))) :=
    tendsto_finsetSum _ fun f _ => tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hS f x hx)).add (hq1 f))
  simp only [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with ε ⟨hε, hε1⟩
  obtain ⟨G, -, -, -, h⟩ := hA ε hε hε1
  have i2 : ∀ f, EFInt (asmSpec V 2 (P.mass f) x ε) := fun f => (h f x hx).2.1.1
  have i1 : ∀ f, EFInt (asmSpec V 1 (P.mass f) x ε) := fun f => (h f x hx).1.1.1
  have hI : ∀ f, EFInt (fun ℓ => (P.loopCoeff f : ℂ) *
      (uCoef P x * asmSpec V 2 (P.mass f) x ε ℓ +
        vCoef P ε x * asmSpec V 1 (P.mass f) x ε ℓ)) := fun f =>
    (((i2 f).const_mul _).add ((i1 f).const_mul _)).const_mul _
  have e : asmG P V ε x = fun ℓ => ∑ f, (P.loopCoeff f : ℂ) *
      (uCoef P x * asmSpec V 2 (P.mass f) x ε ℓ +
        vCoef P ε x * asmSpec V 1 (P.mass f) x ε ℓ) :=
    funext fun ℓ => asmG_eq P V ε x ℓ
  rw [e, efi_sum _ fun f _ => hI f]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [efi_const_mul, efi_add ((i2 f).const_mul _) ((i1 f).const_mul _), efi_const_mul,
    efi_const_mul]

/-- **The `ε → 0⁺` limit of the energy-first integral of `asmH`.** -/
theorem tendsto_efi_asmH (P : Params) (hmass : ∀ f, P.mass f ≠ 0)
    {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε)) {C : ℝ} (hC : 0 ≤ C)
    (hA : AsmGood P V C) {L₁ : ℂ}
    (hL₁ : Tendsto (fun ε => energyFirstIntegral (asmPow V 1 ε)) (𝓝[>] 0) (𝓝 L₁))
    {S : ℝ → ℝ → ℂ}
    (hS : ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto
      (fun ε => energyFirstIntegral (asmSpec V 2 (P.mass f) x ε)) (𝓝[>] 0)
      (𝓝 (S (P.mass f) x))) :
    Tendsto (fun ε => energyFirstIntegral (asmH P V ε)) (𝓝[>] 0)
      (𝓝 ((I * cOne P * (1 / 6) * logSum P 0) * L₁ -
        ∫ x in (0 : ℝ)..1, asmPhi P S x)) := by
  obtain ⟨C', hC0, hC'⟩ := exists_good_asmG P V hC hA
  have hev := ev_pos_le_one
  have T2 : Tendsto (fun ε : ℝ => ((ε : ℂ) * cTwo P * logSum P ε) *
      energyFirstIntegral (asmPow V 0 ε)) (𝓝[>] 0) (𝓝 0) := by
    have hL := tendsto_logSum P hmass
    have hLb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖logSum P ε‖ ≤ ‖logSum P 0‖ + 1 := by
      have := hL.norm
      exact this.eventually (eventually_le_nhds (by linarith))
    refine tendsto_mul_of_le_eps (K := ‖cTwo P‖ * (‖logSum P 0‖ + 1)) (B := C' * I5) ?_ ?_
    · filter_upwards [hLb, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
      calc ε * ‖cTwo P‖ * ‖logSum P ε‖ ≤ ε * ‖cTwo P‖ * (‖logSum P 0‖ + 1) := by gcongr
        _ = ‖cTwo P‖ * (‖logSum P 0‖ + 1) * ε := by ring
    · filter_upwards [hev] with ε ⟨hε, hε1⟩
      obtain ⟨G, -, h0, -, -⟩ := hC' ε hε hε1
      exact h0.1.norm_efi_le
  have T3 : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..1, energyFirstIntegral (asmG P V ε x))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, asmPhi P S x)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_efi_of_good (fun ε => asmG P V ε) _ (C := C')
      (Eventually.of_forall fun ε => measurable_asmG P hV ε) ?_ ?_
    · filter_upwards [hev] with ε ⟨hε, hε1⟩
      obtain ⟨G, -, -, -, hg⟩ := hC' ε hε hε1
      exact ⟨G, ae_Ioc_good_asm hg⟩
    · exact ae_Ioc_good_asm fun x hx => tendsto_efi_asmG P hA hS hx
  have hlim := (((tendsto_logSum P hmass).const_mul (I * cOne P * (1 / 6))).mul hL₁).add T2
    |>.sub T3
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with ε ⟨hε, hε1⟩
  obtain ⟨G, -, h0, h1, hg⟩ := hC' ε hε hε1
  rw [efi_asmH_eq P hV hε h0 h1 hg]

/-- **The pointwise limit `asmPhi` is integrable on `(0, 1]`.** -/
theorem intervalIntegrable_asmPhi (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ}
    (hV : ∀ ε, Measurable (V ε)) {C : ℝ} (hC : 0 ≤ C) (hA : AsmGood P V C) {S : ℝ → ℝ → ℂ}
    (hS : ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto
      (fun ε => energyFirstIntegral (asmSpec V 2 (P.mass f) x ε)) (𝓝[>] 0)
      (𝓝 (S (P.mass f) x))) :
    IntervalIntegrable (asmPhi P S) volume 0 1 := by
  obtain ⟨C', hC0, hC'⟩ := exists_good_asmG P V hC hA
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine integrable_of_tendsto_efi_of_good (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (l := 𝓝[>] (0 : ℝ)) (fun ε => asmG P V ε) _ (C := C')
    (fun ε => measurable_asmG P hV ε) ?_ ?_
  · filter_upwards [ev_pos_le_one] with ε ⟨hε, hε1⟩
    obtain ⟨G, -, -, -, hg⟩ := hC' ε hε hε1
    exact ⟨G, ae_Ioc_good_asm hg⟩
  · exact ae_Ioc_good_asm fun x hx => tendsto_efi_asmG P hA hS hx

/-- Integrability of `asmH` in both stages at fixed `ε ∈ (0, 1]`. -/
theorem efInt_asmH (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε))
    {C : ℝ} (hC : 0 ≤ C) (hA : AsmGood P V C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    EFInt (asmH P V ε) := by
  obtain ⟨C', hC0, hC'⟩ := exists_good_asmG P V hC hA
  obtain ⟨G, -, h0, h1, hg⟩ := hC' ε hε hε1
  obtain ⟨hI, -⟩ := efi_integral_eq_of_good (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (asmG P V ε) (measurable_asmG P hV ε) (ae_Ioc_good_asm hg)
  have h := ((h1.1.1.const_mul (I * cOne P * (1 / 6) * logSum P ε)).add
    (h0.1.1.const_mul ((ε : ℂ) * cTwo P * logSum P ε))).add (hI.const_mul (-1))
  have e : (fun ℓ => ((I * cOne P * (1 / 6) * logSum P ε) * asmPow V 1 ε ℓ +
      ((ε : ℂ) * cTwo P * logSum P ε) * asmPow V 0 ε ℓ) +
      -1 * ∫ x in Ioc (0 : ℝ) 1, asmG P V ε x ℓ) = asmH P V ε := by
    funext ℓ
    rw [asmH_eq P V hε ℓ, intervalIntegral.integral_of_le zero_le_one]
    ring
  rw [← e]
  exact h

/-! ### The vertex times `Π̂_ε` -/

/-- The `x`-integrand of `V Π̂_ε` (without the constant `c₁`). -/
noncomputable def asmGL (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (ε x : ℝ) (ℓ : Fin 4 → ℝ) : ℂ :=
  V ε ℓ * vpRatSum P ε (Minkowski.dot ℓ ℓ) x * wOne x

theorem asmL_eq (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) {ε : ℝ} (hε : 0 < ε)
    (ℓ : Fin 4 → ℝ) :
    V ε ℓ * vpLoopEps P ε (Minkowski.dot ℓ ℓ) =
      cOne P * (1 / 6) * logSum P ε * asmPow V 0 ε ℓ -
        cOne P * ∫ x in (0 : ℝ)..1, asmGL P V ε x ℓ := by
  have hg : ∫ x in (0 : ℝ)..1, asmGL P V ε x ℓ =
      V ε ℓ * ∫ x in (0 : ℝ)..1, vpRatSum P ε (Minkowski.dot ℓ ℓ) x * wOne x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [asmGL]
    ring
  rw [vpLoopEps_eq_spectral P hε, hg]
  simp only [asmPow, cOne, logSum, wOne, pow_zero, one_mul]
  ring

theorem asmGL_eq (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) (ε x : ℝ) (ℓ : Fin 4 → ℝ) :
    asmGL P V ε x ℓ = ∑ f, (P.loopCoeff f : ℂ) *
      (((1 - 2 * x : ℝ) : ℂ) * wOne x * asmSpec V 1 (P.mass f) x ε ℓ) := by
  simp only [asmGL, vpRatSum, asmSpec, asmPow, fDen, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  ring

theorem norm_wOne_mul_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖((1 - 2 * x : ℝ) : ℂ) * wOne x‖ ≤ 1 := by
  have h1 : |1 - 2 * x| ≤ 1 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h2 : |x ^ 2 / 2 - x ^ 3 / 3| ≤ 1 := by
    have a1 := hx.1
    have a2 := hx.2
    have a3 : x ^ 2 ≤ 1 := by nlinarith
    have a4 : x ^ 3 ≤ 1 := by nlinarith
    have a5 : 0 ≤ x ^ 3 := by positivity
    have a6 : 0 ≤ x ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  simp only [wOne, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |1 - 2 * x| * |x ^ 2 / 2 - x ^ 3 / 3| ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

theorem good_asmGL (P : Params) (V : ℝ → (Fin 4 → ℝ) → ℂ) {C : ℝ} {G : (Fin 3 → ℝ) → ℝ}
    {ε x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : ∀ f, Good (asmSpec V 1 (P.mass f) x ε) C G) :
    Good (asmGL P V ε x)
      ((‖(P.loopCoeff 0 : ℂ)‖ + ‖(P.loopCoeff 1 : ℂ)‖ + ‖(P.loopCoeff 2 : ℂ)‖) * C)
      (fun v => (‖(P.loopCoeff 0 : ℂ)‖ + ‖(P.loopCoeff 1 : ℂ)‖ + ‖(P.loopCoeff 2 : ℂ)‖) *
        G v) := by
  have hin : ∀ f, Good (fun ℓ => ((1 - 2 * x : ℝ) : ℂ) * wOne x * asmSpec V 1 (P.mass f) x ε ℓ)
      (1 * C) (fun v => 1 * G v) := fun f => (h f).mul_le (norm_wOne_mul_le hx)
  have h0' := (hin 0).mul_le (c := (P.loopCoeff 0 : ℂ)) le_rfl
  have h1' := (hin 1).mul_le (c := (P.loopCoeff 1 : ℂ)) le_rfl
  have h2' := (hin 2).mul_le (c := (P.loopCoeff 2 : ℂ)) le_rfl
  refine (((h0'.add h1').add h2').congr fun ℓ => ?_).mono (le_of_eq ?_) (fun v => le_of_eq ?_)
  · rw [asmGL_eq, Fin.sum_univ_three]
  · ring
  · ring

theorem measurable_asmGL (P : Params) {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε))
    (ε : ℝ) :
    Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      asmGL P V ε q.1.2 (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) := by
  have hℓ : Continuous fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) :=
    Continuous.finCons (A := fun _ : Fin 4 => ℝ) continuous_snd continuous_fst.fst
  have hs : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      Minkowski.dot (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) :=
    (VertexLimit.continuous_dot_comp hℓ hℓ).measurable
  have hx : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => q.1.2 := measurable_fst.snd
  have hc : ∀ {r : ((Fin 3 → ℝ) × ℝ) × ℝ → ℝ}, Measurable r →
      Measurable fun q => ((r q : ℝ) : ℂ) := fun hr => Complex.measurable_ofReal.comp hr
  have hA : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      V ε (Fin.cons q.2 q.1.1 : Fin 4 → ℝ) := (hV ε).comp hℓ.measurable
  have hB : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ =>
      vpRatSum P ε (Minkowski.dot (Fin.cons q.2 q.1.1 : Fin 4 → ℝ)
        (Fin.cons q.2 q.1.1 : Fin 4 → ℝ)) q.1.2 := by
    unfold vpRatSum vacuumPolarizationFeynmanMass
    refine Finset.measurable_sum _ fun f _ => ?_
    refine (measurable_const.mul (hc ((measurable_const.sub (hx.const_mul 2)).mul hs))).div
      ((hc (measurable_const.add ((hx.mul (measurable_const.sub hx)).mul hs))).sub
        measurable_const)
  have hC : Measurable fun q : ((Fin 3 → ℝ) × ℝ) × ℝ => wOne q.1.2 := by
    unfold wOne
    exact hc (((hx.pow_const 2).div_const 2).sub ((hx.pow_const 3).div_const 3))
  exact (hA.mul hB).mul hC

/-- **`V Π̂_ε` is integrable in both stages, with a bounded energy-first integral**, eventually
as `ε → 0⁺`. -/
theorem exists_bound_asmL (P : Params) (hmass : ∀ f, P.mass f ≠ 0)
    {V : ℝ → (Fin 4 → ℝ) → ℂ} (hV : ∀ ε, Measurable (V ε)) {C : ℝ} (hA : AsmGood P V C) :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      EFInt (fun ℓ => V ε ℓ * vpLoopEps P ε (Minkowski.dot ℓ ℓ)) ∧
        ‖energyFirstIntegral (fun ℓ => V ε ℓ * vpLoopEps P ε (Minkowski.dot ℓ ℓ))‖ ≤ K := by
  set S : ℝ := ‖(P.loopCoeff 0 : ℂ)‖ + ‖(P.loopCoeff 1 : ℂ)‖ + ‖(P.loopCoeff 2 : ℂ)‖
  have hL := tendsto_logSum P hmass
  have hLb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖logSum P ε‖ ≤ ‖logSum P 0‖ + 1 := by
    have := hL.norm
    exact this.eventually (eventually_le_nhds (by linarith))
  refine ⟨‖cOne P‖ * (1 / 6) * (‖logSum P 0‖ + 1) * (C * I5) + ‖cOne P‖ * (S * C * I5), ?_⟩
  filter_upwards [hLb, ev_pos_le_one] with ε hLε ⟨hε, hε1⟩
  obtain ⟨G, -, h0, -, hsp⟩ := hA ε hε hε1
  have hg : ∀ x ∈ Ioo (0 : ℝ) 1, Good (asmGL P V ε x) (S * C) (fun v => S * G v) :=
    fun x hx => good_asmGL P V hx fun f => (hsp f x hx).1
  obtain ⟨hI, hE⟩ := efi_integral_eq_of_good (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (asmGL P V ε) (measurable_asmGL P hV ε) (ae_Ioc_good_asm hg)
  have e : (fun ℓ => V ε ℓ * vpLoopEps P ε (Minkowski.dot ℓ ℓ)) = fun ℓ =>
      (cOne P * (1 / 6) * logSum P ε) * asmPow V 0 ε ℓ +
        (-cOne P) * ∫ x in Ioc (0 : ℝ) 1, asmGL P V ε x ℓ := by
    funext ℓ
    rw [asmL_eq P V hε ℓ, intervalIntegral.integral_of_le zero_le_one]
    ring
  have hi1 := h0.1.1.const_mul (cOne P * (1 / 6) * logSum P ε)
  have hi2 := hI.const_mul (-cOne P)
  refine ⟨e ▸ hi1.add hi2, ?_⟩
  rw [e, efi_add hi1 hi2, efi_const_mul, efi_const_mul, hE]
  have b1 : ‖energyFirstIntegral (asmPow V 0 ε)‖ ≤ C * I5 := h0.1.norm_efi_le
  have b2 : ‖∫ x in Ioc (0 : ℝ) 1, energyFirstIntegral (asmGL P V ε x)‖ ≤ S * C * I5 := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ‖energyFirstIntegral (asmGL P V ε x)‖ ≤ S * C * I5 :=
      ae_Ioc_good_asm fun x hx => (hg x hx).1.norm_efi_le
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    simp [Measure.real]
  have hS : 0 ≤ S := by positivity
  have hI5 : 0 ≤ I5 := by
    unfold I5
    exact integral_nonneg fun v => by positivity
  calc ‖cOne P * (1 / 6) * logSum P ε * energyFirstIntegral (asmPow V 0 ε) +
        -cOne P * ∫ x in Ioc (0 : ℝ) 1, energyFirstIntegral (asmGL P V ε x)‖
      ≤ ‖cOne P * (1 / 6) * logSum P ε * energyFirstIntegral (asmPow V 0 ε)‖ +
          ‖-cOne P * ∫ x in Ioc (0 : ℝ) 1, energyFirstIntegral (asmGL P V ε x)‖ :=
        norm_add_le _ _
    _ ≤ ‖cOne P‖ * (1 / 6) * (‖logSum P 0‖ + 1) * (C * I5) + ‖cOne P‖ * (S * C * I5) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg]
        have h6 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
        rw [h6]
        gcongr

end QED.ChainProof.CtLoB

end
