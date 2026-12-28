/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.LeptonProof.HMFixed
public import QED.GradedProof.V5ZeroSharp

/-!
# The `q² → 0⁺` limit of the order-`e⁴` Pauli form factor at fixed regulators

At fixed regulators and counterterms the Pauli form factor of the order-`e⁵` vertex has a limit as
`q² → 0⁺`, and the limit is **real**:

* `conj_formFactorProj₂`: `F₂` of a `♯`-fixed vertex is real;
* `im_pauliZeroLimit`: the electron-only limit is real, by `V5Zero.Sharp.sharp_vertexLimit`;
* `exists_real_pauli_limit`: with heavy leptons, by the decomposition of (HM₂) into electron-only
  vertices with real weights.
-/

@[expose] public section

open Complex Finset Matrix Filter Topology
open QED.WickModel (Params)
open QED.TwoLoop.PauliZeroLimit QED.Chain.HeavyVP
open QED.Lepton QED.Lepton.Proof.HM

namespace QED.GradedProof.Lande

/-! ### Reality -/

open QED.GradedProof.SE2Real QED.Dirac in
theorem sharp_mass_sub_slash (m : ℝ) (p : Fin 4 → ℝ) :
    sharp ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slash p) =
      (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slash p := by
  have h : (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slash p =
      (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-1 : ℂ) • slash p := by module
  rw [h, sharp_add, sharp_smul, sharp_smul, sharp_one, sharp_slash]
  simp

open QED.GradedProof.SE2Real QED.Dirac in
theorem sharp_gammaLower (μ : Fin 4) : sharp (gammaLower μ) = gammaLower μ := by
  simp only [gammaLower, sharp_sum, sharp_smul, sharp_gamma, Complex.conj_ofReal]

open QED.GradedProof.SE2Real QED.Dirac QED.OneLoop in
/-- **`F₂` of a `♯`-fixed vertex is real.** -/
theorem conj_formFactorProj₂ (e m : ℝ) (p' p : Fin 4 → ℝ)
    {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hV : ∀ μ, sharp (V μ) = V μ) :
    starRingEnd ℂ (formFactorProj₂ e m p' p V) = formFactorProj₂ e m p' p V := by
  have h1 : starRingEnd ℂ (traceGammaProj m p' p V) = traceGammaProj m p' p V := by
    simp only [traceGammaProj, map_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [← trace_sharp]
    simp only [sharp_mul, sharp_mass_sub_slash, sharp_gammaLower, hV]
  have h2 : starRingEnd ℂ (traceVecProj m p' p (p' + p) V) = traceVecProj m p' p (p' + p) V := by
    simp only [traceVecProj, map_sum, map_mul, Complex.conj_ofReal]
    refine sum_congr rfl fun μ _ => ?_
    rw [← trace_sharp]
    simp only [sharp_mul, sharp_mass_sub_slash, hV]
  simp only [formFactorProj₂, map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat,
    Complex.conj_ofReal, h1, h2]

/-- **The electron-only limit is real.** -/
theorem im_pauliZeroLimit {X : Params} (hX : T1Adm X) (e : ℝ) : (pauliZeroLimit X e).im = 0 := by
  have hΛ := hX.hmγ.trans hX.hmΛ
  have hl := tendsto_pauliZeroLimit X hX.hm hX.hmγ hΛ hX.hM₁.le hX.hM₂.le hX.pv₁ hX.pv₂ e
  have hl' := (Complex.continuous_im.tendsto _).comp hl
  refine tendsto_nhds_unique hl' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q)
  have hm := hX.hm
  have hV := QED.TwoLoop.PauliZero.isVertexOrderFiveLimit_pauliAt X hm hX.hmγ hΛ hX.hM₁.le
    hX.hM₂.le hX.pv₁ hX.pv₂ hQ.le
  have hd := QED.TwoLoop.PauliZero.dot_boostMomentum_sub_restMomentum hm hQ.le
  have hs := V5Zero.Sharp.sharp_vertexLimit X hm le_rfl hX.hmγ hΛ hX.hM₁.le hX.hM₂.le hX.pv₁
    hX.pv₂ (QED.TwoLoop.PauliZero.dot_restMomentum (m := X.m))
    (QED.TwoLoop.PauliZero.dot_boostMomentum hm hQ.le)
    (QED.TwoLoop.PauliZero.restMomentum_pos hm)
    (QED.TwoLoop.PauliZero.boostMomentum_pos hm hQ.le) (hd.symm ▸ hQ.le) hV
  exact (Complex.conj_eq_iff_im.1 (conj_formFactorProj₂ e X.m _ _ hs)).symm

/-! ### With heavy leptons -/

variable {n : ℕ} {H : Fin n → HeavyLepton} {X : Fin n → ℝ}

/-- **The real limit of `F₂` at fixed regulators and counterterms.** -/
theorem exists_real_pauli_limit (P : Params) (hP : T1Adm P) (he : P.e ≠ 0) (hok : AuxOK H X P.m)
    (hgt : AuxGt H X P.m) :
    ∃ a : ℝ, ∀ η > 0, ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, QED.Minkowski.dot p' p' = -P.m ^ 2 →
      QED.Minkowski.dot p p = -P.m ^ 2 → 0 < p' 0 → 0 < p 0 →
      0 < QED.Minkowski.dot (p' - p) (p' - p) → QED.Minkowski.dot (p' - p) (p' - p) < q₀ →
      ∀ V, IsVertexOrderFiveLimit P (leptonFlavors P H) p' p V →
        ∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F ∧ ‖F.2 - a‖ < η := by
  set w : Fin n → Fin 3 → ℝ := fun ℓ j => auxWeight P (H ℓ) (X ℓ) j with hw
  set Q : Fin n → Fin 3 → Params := fun ℓ j => auxParams P (H ℓ) (X ℓ) j with hQdef
  have hQa : ∀ ℓ j, T1Adm (Q ℓ j) := fun ℓ j => hP.aux hok hgt ℓ j
  refine ⟨(pauliZeroLimit P P.e).re + ∑ ℓ, ∑ j, w ℓ j * (pauliZeroLimit (Q ℓ j) P.e).re,
    fun η hη => ?_⟩
  set W : ℝ := 1 + ∑ ℓ, ∑ j, |w ℓ j| with hW
  have hW0 : 0 < W := by positivity
  have hτ : 0 < η / W := by positivity
  obtain ⟨qP, hqP, hUP⟩ := uniform_pauli_t1 hP he hτ
  have hQU := fun ℓ j => uniform_pauli_t1 (hQa ℓ j) he hτ
  choose qQ hqQ hUQ using hQU
  obtain ⟨qQ', hqQ', hqQle⟩ := exists_pos_le_forall (fun x : Fin n × Fin 3 => qQ x.1 x.2)
    fun x => hqQ x.1 x.2
  refine ⟨min qP qQ', lt_min hqP hqQ', fun p' p hp' hp hp0' hp0 hq hqq V hV => ?_⟩
  obtain ⟨⟨VP, hVP⟩, hFPx⟩ := exists_isVertexOrderFiveLimit_t1 hP he hp' hp hp0' hp0 hq
  obtain ⟨FP, hFP⟩ := hFPx VP hVP
  have hQx : ∀ ℓ j, ∃ V, QED.TwoLoop.IsVertexOrderFiveLimit (Q ℓ j) p' p V ∧
      ∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F := fun ℓ j => by
    obtain ⟨⟨V, hV⟩, hF⟩ := exists_isVertexOrderFiveLimit_t1 (hQa ℓ j) he hp' hp hp0' hp0 hq
    exact ⟨V, hV, hF V hV⟩
  choose VQ hVQ FQ hFQ using hQx
  set Vtot : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := VP + ∑ ℓ, ∑ j, (w ℓ j : ℂ) • VQ ℓ j with hVtot
  have hlim : IsVertexOrderFiveLimit P (leptonFlavors P H) p' p Vtot := by
    intro μ a b
    have hT2 : Tendsto (fun ε => QED.TwoLoop.vertexOrderFive { P with ε := ε } p' p μ a b +
        ∑ ℓ, ∑ j, (w ℓ j : ℂ) *
          QED.TwoLoop.vertexOrderFive { Q ℓ j with ε := ε } p' p μ a b) (𝓝[>] 0)
        (𝓝 (Vtot μ a b)) := by
      have := (hVP μ a b).add (tendsto_finsetSum univ fun ℓ _ => tendsto_finsetSum univ
        fun j _ => (hVQ ℓ j μ a b).const_mul (w ℓ j : ℂ))
      convert this using 2
      simp [hVtot, Matrix.sum_apply, Finset.sum_apply]
    refine hT2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h := vertexOrderFive_leptonFlavors_eq { P with ε := ε } hε hP.pv₁ hP.pv₂ hok p' p μ
    have hl : leptonFlavors { P with ε := ε } H = leptonFlavors P H := rfl
    rw [hl] at h
    rw [h]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  obtain rfl : V = Vtot := by
    funext μ
    ext a b
    exact tendsto_nhds_unique (hV μ a b) (hlim μ a b)
  refine ⟨FP + ∑ ℓ, ∑ j, (w ℓ j : ℂ) • FQ ℓ j,
    isFormFactorPair_add hFP (isFormFactorPair_sum _ fun ℓ _ => isFormFactorPair_sum _
      fun j _ => isFormFactorPair_smul _ (hFQ ℓ j)), ?_⟩
  have bP := hUP p' p hp hp' hp0 hp0' hq (hqq.trans_le (min_le_left _ _)) VP hVP FP hFP
  have bQ := fun ℓ j => hUQ ℓ j p' p hp hp' hp0 hp0' hq
    (hqq.trans_le ((min_le_right _ _).trans (hqQle (ℓ, j)))) (VQ ℓ j) (hVQ ℓ j) (FQ ℓ j)
    (hFQ ℓ j)
  have hre : ∀ {Y : Params}, T1Adm Y → (((pauliZeroLimit Y P.e).re : ℝ) : ℂ) =
      pauliZeroLimit Y P.e := fun hY => by
    apply Complex.ext
    · simp
    · simp [im_pauliZeroLimit hY]
  have e1 : (FP + ∑ ℓ, ∑ j, (w ℓ j : ℂ) • FQ ℓ j).2 -
      (((pauliZeroLimit P P.e).re + ∑ ℓ, ∑ j, w ℓ j * (pauliZeroLimit (Q ℓ j) P.e).re : ℝ) : ℂ) =
      (FP.2 - pauliZeroLimit P P.e) +
        ∑ ℓ, ∑ j, (w ℓ j : ℂ) * ((FQ ℓ j).2 - pauliZeroLimit (Q ℓ j) P.e) := by
    push_cast
    rw [hre hP]
    simp only [hre (hQa _ _)]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_sub, sum_sub_distrib]
    ring
  rw [e1]
  have b2 : ‖∑ ℓ, ∑ j, (w ℓ j : ℂ) * ((FQ ℓ j).2 - pauliZeroLimit (Q ℓ j) P.e)‖ ≤
      (∑ ℓ, ∑ j, |w ℓ j|) * (η / W) := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bQ ℓ j).le (abs_nonneg _)
  calc _ ≤ _ := norm_add_le _ _
    _ < η / W + (∑ ℓ, ∑ j, |w ℓ j|) * (η / W) := add_lt_add_of_lt_of_le bP b2
    _ = W * (η / W) := by rw [hW]; ring
    _ = η := by field_simp

end QED.GradedProof.Lande

end
