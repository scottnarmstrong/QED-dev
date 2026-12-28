/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.FixedPauli
public import QED.GradedProof.Lande.Moment

/-!
# The magnetic moment of a vertex that is smooth at zero momentum transfer

Let `V(p', p)` be differentiable at `p' = p = (m, 0, 0, 0)` and vanish there between on-shell
spinors. If near `q = 0⁺` it has form factors in the Breit frame, and `F₂` is real there, then
`F₁ → 0` and `F₂` has a real limit (`exists_limit_of_smooth`).
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded QED.OneLoop

namespace QED.GradedProof.Lande

section

variable {m : ℝ} (hm : 0 < m)
include hm

theorem breitOut_zero_eq : breitOut m 0 = ![m, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [breitOut, Real.sqrt_sq hm.le]

theorem breitIn_zero_eq : breitIn m 0 = ![m, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [breitIn, Real.sqrt_sq hm.le]

theorem differentiable_energy : Differentiable ℝ fun q : ℝ => Real.sqrt (m ^ 2 + q ^ 2 / 4) :=
  fun q => DifferentiableAt.sqrt (by fun_prop) (by positivity)

theorem differentiable_breitOut : Differentiable ℝ (breitOut m) := by
  rw [differentiable_pi]
  have h := differentiable_energy hm
  intro i
  fin_cases i <;> simp only [breitOut] <;> first | exact h | simp

theorem differentiable_breitIn : Differentiable ℝ (breitIn m) := by
  rw [differentiable_pi]
  have h := differentiable_energy hm
  intro i
  fin_cases i <;> simp only [breitIn] <;> first | exact h | simp

/-- The time component in the Breit frame, `M⁰₊₊ = e (F₁ g(q) - (i/m) F₂ h(q))` with
`g(q) → 2m ≠ 0` and `h(q) → 0` as `q → 0⁺`. -/
theorem exists_breit_time (e : ℝ) : ∃ g h : ℝ → ℂ, (∃ g₀ ≠ 0, Tendsto g (𝓝[>] 0) (𝓝 g₀)) ∧
    Tendsto h (𝓝[>] 0) (𝓝 0) ∧ ∀ (q : ℝ) (M : Fin 2 → Fin 2 → Fin 4 → ℂ) (G : ℂ × ℂ),
      IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) M G →
      M 0 0 0 = e * (G.1 * g q - I / m * G.2 * h q) := by
  set w : ℝ → Fin 4 → ℂ := fun q => Dirac.bar (Dirac.spinor m (breitOut m q) 0) with hw
  set u : ℝ → Fin 4 → ℂ := fun q => Dirac.spinor m (breitIn m q) 0 with hu
  have hwc : Continuous w := by
    have h := continuous_spinor_breitOut hm 0
    simp only [hw, Dirac.bar]
    exact h.star.matrix_vecMul continuous_const
  have huc : Continuous u := continuous_spinor_breitIn hm 0
  set S : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun q =>
    ∑ ν, ((Minkowski.lower (breitOut m q - breitIn m q) ν : ℝ) : ℂ) • Dirac.lorentzGen 0 ν with hS
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun ν _ => Continuous.smul (continuous_ofReal.comp ?_)
      continuous_const
    have hd : Continuous fun q => breitOut m q - breitIn m q :=
      continuous_breitOut.sub continuous_breitIn
    unfold Minkowski.lower
    exact continuous_finsetSum _ fun ρ _ => continuous_const.mul ((continuous_apply ρ).comp hd)
  have hgc : Continuous fun q => w q ⬝ᵥ (Dirac.gamma 0 *ᵥ u q) :=
    hwc.dotProduct (continuous_const.matrix_mulVec huc)
  have hhc : Continuous fun q => w q ⬝ᵥ (S q *ᵥ u q) := hwc.dotProduct (hSc.matrix_mulVec huc)
  refine ⟨fun q => w q ⬝ᵥ (Dirac.gamma 0 *ᵥ u q), fun q => w q ⬝ᵥ (S q *ᵥ u q),
    ⟨_, ?_, (hgc.tendsto 0).mono_left nhdsWithin_le_nhds⟩, ?_, fun q M G hG => ?_⟩
  · have : w 0 ⬝ᵥ (Dirac.gamma 0 *ᵥ u 0) = 2 * (breitIn m 0 0 : ℂ) := by
      simp only [hw, hu, breitOut_zero]
      exact bar_spinor_gamma_zero_spinor hm (dot_breitIn 0) (breitIn_zero_pos hm 0)
    simp only [this]
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (breitIn_zero_pos hm 0).ne')
  · have h0 : w 0 ⬝ᵥ (S 0 *ᵥ u 0) = 0 := by
      have : S 0 = 0 := by simp [hS, breitOut_zero, Minkowski.lower]
      simp [this]
    simpa only [h0] using (hhc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · rw [hG 0 0 0, WickModel.Headline.dotProduct_formFactor_mulVec]

/-- The components of the Breit spinors are differentiable in `q`. -/
theorem differentiable_spinor {p : ℝ → Fin 4 → ℝ} (hp : Differentiable ℝ p) (h0 : ∀ q, 0 < p q 0)
    (s : Fin 2) : Differentiable ℝ fun q => Dirac.spinor m (p q) s := by
  have hc (i : Fin 4) : Differentiable ℝ fun q => p q i := differentiable_pi.1 hp i
  have hl (ν : Fin 4) : Differentiable ℝ fun q => Minkowski.lower (p q) ν := by
    unfold Minkowski.lower
    fun_prop
  have hs : Differentiable ℝ fun q => (((Real.sqrt (2 * m * (m + p q 0)))⁻¹ : ℝ) : ℂ) := by
    intro q
    have h1 : 0 < 2 * m * (m + p q 0) := by have := h0 q; positivity
    refine Complex.ofRealCLM.differentiableAt.comp q (DifferentiableAt.inv (DifferentiableAt.sqrt
      (((hc 0).differentiableAt.const_add m).const_mul (2 * m)) h1.ne') (Real.sqrt_pos.2 h1).ne')
  rw [differentiable_pi]
  intro i
  have hm' (j : Fin 4) : Differentiable ℝ fun q => Dirac.slash (p q) i j := by
    simp only [Dirac.slash, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Differentiable.fun_sum fun ν _ =>
      (Complex.ofRealCLM.differentiable.comp (hl ν)).mul_const _
  unfold Dirac.spinor
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.sub_apply]
  exact hs.mul (Differentiable.fun_sum fun j _ => ((hm' j).const_sub _).mul_const _)

/-- **The limits of the form factors of a smooth vertex.** `A q` is the vertex at the Breit pair of
momentum transfer `q`. It is differentiable at `q = 0`, and vanishes there between on-shell spinors
of spin up; for small `q > 0` it has form factors `G q`, and `F₂` is real. Then `F₁ → 0` and `F₂`
has a real limit. -/
theorem exists_limit_of_smooth {e : ℝ} (he : e ≠ 0) {A : ℝ → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ μ i j, DifferentiableAt ℝ (fun q => A q μ i j) 0)
    (h0 : ∀ μ, Dirac.bar (Dirac.spinor m (breitIn m 0) 0) ⬝ᵥ
      (A 0 μ *ᵥ Dirac.spinor m (breitIn m 0) 0) = 0)
    {G : ℝ → ℂ × ℂ}
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair e m (breitOut m q) (breitIn m q) (A q) (G q))
    (hr : ∀ᶠ q in 𝓝[>] (0 : ℝ), starRingEnd ℂ (G q).2 = (G q).2) :
    ∃ a : ℝ, Tendsto (fun q => (G q).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  set w : ℝ → Fin 4 → ℂ := fun q => Dirac.bar (Dirac.spinor m (breitOut m q) 0) with hw
  set u : ℝ → Fin 4 → ℂ := fun q => Dirac.spinor m (breitIn m q) 0 with hu
  have hud (i : Fin 4) : Differentiable ℝ fun q => u q i :=
    differentiable_pi.1 (differentiable_spinor hm (differentiable_breitIn hm)
      (breitIn_zero_pos hm) 0) i
  have hwd (i : Fin 4) : Differentiable ℝ fun q => w q i := by
    have h (j : Fin 4) : Differentiable ℝ fun q => Dirac.spinor m (breitOut m q) 0 j :=
      differentiable_pi.1 (differentiable_spinor hm (differentiable_breitOut hm)
        (breitOut_zero_pos hm) 0) j
    simp only [hw, Dirac.bar, vecMul, dotProduct, Pi.star_apply]
    exact Differentiable.fun_sum fun j _ =>
      (Complex.conjCLE.toContinuousLinearMap.differentiable.comp (h j)).mul_const _
  set W : Fin 4 → ℝ → ℂ := fun μ q => w q ⬝ᵥ (A q μ *ᵥ u q) with hW
  have hWd (μ : Fin 4) : DifferentiableAt ℝ (W μ) 0 := by
    simp only [hW, mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun i _ => (hwd i 0).mul
      (DifferentiableAt.fun_sum fun j _ => (hA μ i j).mul (hud j 0))
  have hW0 (μ : Fin 4) : W μ 0 = 0 := by
    simp only [hW, hw, hu, breitOut_zero]
    exact h0 μ
  -- the pair as a pair of the spin-indexed amplitude
  set M : ℝ → Fin 2 → Fin 2 → Fin 4 → ℂ := fun q s' s μ =>
    Dirac.bar (Dirac.spinor m (breitOut m q) s') ⬝ᵥ
      (A q μ *ᵥ Dirac.spinor m (breitIn m q) s) with hM
  have hGM : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) (M q) (G q) := by
    filter_upwards [hG] with q hq s' s μ
    exact hq μ _ _ (Dirac.slash_mulVec_spinor m _ (dot_breitIn q) s)
      (Dirac.bar_vecMul_slash m _ _ (Dirac.slash_mulVec_spinor m _ (dot_breitOut q) s'))
  -- the slope of the magnetic component
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hsum : Tendsto (fun q => (G q).1 + (G q).2) (𝓝[>] 0) (𝓝 ((I * e)⁻¹ * deriv (W 2) 0)) := by
    have h := (hWd 2).hasDerivAt.tendsto_slope_zero_right
    refine (h.const_mul ((I * e)⁻¹)).congr' ?_
    filter_upwards [hGM, self_mem_nhdsWithin] with q hq (hq0 : 0 < q)
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have h2 : W 2 q = I * e * q * ((G q).1 + (G q).2) := breit_magnetic hm hq
    rw [zero_add, hW0, sub_zero, h2, Complex.real_smul]
    push_cast
    field_simp
  set b : ℂ := (I * e)⁻¹ * deriv (W 2) 0
  -- the time component gives `F₁ → 0`
  obtain ⟨g, h, ⟨g₀, hg₀, hg⟩, hh, ht⟩ := exists_breit_time hm e
  have hW1 : Tendsto (W 0) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hW0] using
      (hWd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hd : Tendsto (fun q => g q + I / m * h q) (𝓝[>] 0) (𝓝 g₀) := by
    simpa using hg.add (hh.const_mul (I / (m : ℂ)))
  have h1 : Tendsto (fun q => (G q).1) (𝓝[>] 0) (𝓝 0) := by
    have key := ((hW1.div_const (e : ℂ)).add ((hsum.const_mul (I / (m : ℂ))).mul hh)).div hd hg₀
    rw [show ((0 : ℂ) / e + I / m * b * 0) / g₀ = 0 by simp] at key
    refine key.congr' ?_
    filter_upwards [hGM, hd.eventually_ne hg₀] with q hq hdq
    have h2 : W 0 q = e * ((G q).1 * g q - I / m * (G q).2 * h q) := ht q _ _ hq
    show (W 0 q / e + I / m * ((G q).1 + (G q).2) * h q) / (g q + I / m * h q) = _
    rw [div_eq_iff hdq, h2]
    field_simp
    ring
  have h2 : Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 b) := by
    simpa using hsum.sub h1
  -- the limit of `F₂` is real
  have hb : starRingEnd ℂ b = b := by
    refine tendsto_nhds_unique (((Complex.continuous_conj.tendsto b).comp h2).congr' ?_) h2
    filter_upwards [hr] with q hq
    exact hq
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.1 hb
  exact ⟨a, h1, ha ▸ h2⟩

end

end QED.GradedProof.Lande

end
