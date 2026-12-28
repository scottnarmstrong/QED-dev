/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.X1Glue
public import QED.Frozen.Graded.IsLSZAmplitudePart
public import QED.Frozen.Graded.IsSpinFormFactorPair
public import QED.OneLoop.MagneticResponse
public import QED.WickModel.LszLegs
public import QED.WickModel.Headline
public import QED.Algebra.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The order-`e^K` part of the response magnetic moment of the LSZ amplitude

* `IsLSZResponseMomentPart`: the definition (successor of (L₅) for the graded model).
* `eq_of_isLSZResponseMomentPart`: the moment is unique.
* `isLSZResponseMomentPart_of_tendsto_add`: if in the Breit frame the amplitude has form factors
  with `F₁ + F₂ → b` as `q → 0⁺`, then the moment is `e b / (2m)`.
* `tendsto_fst_zero`: if the time component of the amplitude tends to `0` in the Breit frame and
  `F₂` converges, then `F₁ → 0`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

variable {F : Type} [Fintype F] [DecidableEq F]

/-- **The order-`e^K` part of the magnetic moment, response definition, of the LSZ amplitude.**
For on-shell Breit-frame momenta `p = (E, -q/2, 0, 0)`, `p' = (E, q/2, 0, 0)` with `0 < q < δ`, the
order-`K` LSZ amplitude (G-L₁) exists, and its component `M²_{++}(p', p)`, spins up along `z`, is
`2 i m μ q + o(q)` as `q → 0⁺`. -/
def IsLSZResponseMomentPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ)
    (μ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ (q : ℝ) (p' p : Fin 4 → ℝ),
    Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2 → Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2 →
    0 < p' 0 → 0 < p 0 → 0 < q → q < δ → p' 1 = q / 2 → p 1 = -(q / 2) → p' 2 = 0 → p 2 = 0 →
    p' 3 = 0 → p 3 = 0 →
    ∃ M, IsLSZAmplitudePart P Φ D K p' p M ∧
      ‖M 0 0 2 - 2 * I * Φ.mass Φ.openLine * μ * q‖ ≤ η * q

/-! ### The Breit-frame momenta -/

/-- The outgoing Breit momentum `(√(m² + q²/4), q/2, 0, 0)`. -/
noncomputable def breitOut (m q : ℝ) : Fin 4 → ℝ := ![Real.sqrt (m ^ 2 + q ^ 2 / 4), q / 2, 0, 0]

/-- The incoming Breit momentum `(√(m² + q²/4), -q/2, 0, 0)`. -/
noncomputable def breitIn (m q : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt (m ^ 2 + q ^ 2 / 4), -(q / 2), 0, 0]

section Kin

variable {m : ℝ} (hm : 0 < m) (q : ℝ)
include hm

theorem breitOut_zero_pos : 0 < breitOut m q 0 := by
  show 0 < Real.sqrt _
  positivity

theorem breitIn_zero_pos : 0 < breitIn m q 0 := by
  show 0 < Real.sqrt _
  positivity

omit hm in
theorem dot_breitOut : Minkowski.dot (breitOut m q) (breitOut m q) = -m ^ 2 := by
  have h : Real.sqrt (m ^ 2 + q ^ 2 / 4) ^ 2 = m ^ 2 + q ^ 2 / 4 := Real.sq_sqrt (by positivity)
  rw [Minkowski.dot_eq]
  simp only [breitOut, Matrix.cons_val]
  nlinarith [h]

omit hm in
theorem dot_breitIn : Minkowski.dot (breitIn m q) (breitIn m q) = -m ^ 2 := by
  have h : Real.sqrt (m ^ 2 + q ^ 2 / 4) ^ 2 = m ^ 2 + q ^ 2 / 4 := Real.sq_sqrt (by positivity)
  rw [Minkowski.dot_eq]
  simp only [breitIn, Matrix.cons_val]
  nlinarith [h]

omit hm in
theorem dot_breit_sub :
    Minkowski.dot (breitOut m q - breitIn m q) (breitOut m q - breitIn m q) = q ^ 2 := by
  rw [Minkowski.dot_eq]
  simp only [breitOut, breitIn, Pi.sub_apply, Matrix.cons_val]
  ring

omit hm in
/-- The Breit momenta are the only ones allowed in the definition. -/
theorem eq_breit {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -m ^ 2)
    (hp : Minkowski.dot p p = -m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0) (h1' : p' 1 = q / 2)
    (h1 : p 1 = -(q / 2)) (h2' : p' 2 = 0) (h2 : p 2 = 0) (h3' : p' 3 = 0) (h3 : p 3 = 0) :
    p' = breitOut m q ∧ p = breitIn m q := by
  obtain ⟨hE', hE⟩ := Dirac.breit_energy hp' hp hp0' hp0 h1' h1 h2' h2 h3' h3
  constructor
  · funext i
    fin_cases i
    · exact hE'.trans hE
    · exact h1'
    · exact h2'
    · exact h3'
  · funext i
    fin_cases i
    · exact hE
    · exact h1
    · exact h2
    · exact h3

omit hm in
theorem continuous_breitOut : Continuous (breitOut m) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [breitOut] <;> fun_prop

omit hm in
theorem continuous_breitIn : Continuous (breitIn m) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [breitIn] <;> fun_prop

omit hm in
theorem breitOut_zero : breitOut m 0 = breitIn m 0 := by
  funext i
  fin_cases i <;> simp [breitOut, breitIn]

/-- The Breit spinors are continuous in `q`. -/
theorem continuous_spinor_breitIn (s : Fin 2) :
    Continuous fun q => Dirac.spinor m (breitIn m q) s := by
  have hs : Continuous fun q => Dirac.slash (breitIn m q) :=
    WickModel.LszLegs.continuous_slash.comp continuous_breitIn
  have h0 : Continuous fun q => breitIn m q 0 := (continuous_apply 0).comp continuous_breitIn
  unfold Dirac.spinor
  refine Continuous.smul (continuous_ofReal.comp ?_) ?_
  · refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun q => ?_
    have := breitIn_zero_pos hm q
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  · exact (continuous_const.sub hs).matrix_mulVec continuous_const

theorem continuous_spinor_breitOut (s : Fin 2) :
    Continuous fun q => Dirac.spinor m (breitOut m q) s := by
  have hs : Continuous fun q => Dirac.slash (breitOut m q) :=
    WickModel.LszLegs.continuous_slash.comp continuous_breitOut
  have h0 : Continuous fun q => breitOut m q 0 := (continuous_apply 0).comp continuous_breitOut
  unfold Dirac.spinor
  refine Continuous.smul (continuous_ofReal.comp ?_) ?_
  · refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun q => ?_
    have := breitOut_zero_pos hm q
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  · exact (continuous_const.sub hs).matrix_mulVec continuous_const

end Kin

/-! ### Uniqueness -/

/-- **The moment is unique** for a positive open-line mass. -/
theorem eq_of_isLSZResponseMomentPart {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
    {K : ℕ} (hm : 0 < Φ.mass Φ.openLine) {μ₁ μ₂ : ℝ} (h₁ : IsLSZResponseMomentPart P Φ D K μ₁)
    (h₂ : IsLSZResponseMomentPart P Φ D K μ₂) : μ₁ = μ₂ := by
  set m := Φ.mass Φ.openLine with hmdef
  by_contra hne
  have hd : 0 < |μ₁ - μ₂| := abs_pos.2 (sub_ne_zero.2 hne)
  have hη : 0 < m * |μ₁ - μ₂| / 2 := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hη
  set q : ℝ := min δ₁ δ₂ / 2 with hq
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hq0 : 0 < q := by positivity
  have hqlt : q < min δ₁ δ₂ := by rw [hq]; linarith
  have B := fun δ (hδ : q < δ) => And.intro hδ hq0
  obtain ⟨M₁, hM₁, b₁⟩ := H₁ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_left _ _)) rfl rfl
    rfl rfl rfl rfl
  obtain ⟨M₂, hM₂, b₂⟩ := H₂ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_right _ _)) rfl rfl
    rfl rfl rfl rfl
  obtain rfl := X1.eq_of_isLSZAmplitudePart hm.ne' (dot_breitOut q) (dot_breitIn q) hM₁ hM₂
  have h := (norm_sub_le (M₁ 0 0 2 - 2 * I * m * μ₂ * q) (M₁ 0 0 2 - 2 * I * m * μ₁ * q)).trans
    (add_le_add b₂ b₁)
  have e : M₁ 0 0 2 - 2 * I * m * μ₂ * q - (M₁ 0 0 2 - 2 * I * m * μ₁ * q) =
      I * ((2 * m * (μ₁ - μ₂) * q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_mul, abs_of_pos hm, abs_of_pos hq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have : 0 < m * |μ₁ - μ₂| * q := by positivity
  nlinarith

/-! ### From form factors to the moment -/

section FormFactors

variable {e m : ℝ} (hm : 0 < m)
include hm

/-- The magnetic component in the Breit frame, `M²₊₊ = i e q (F₁ + F₂)`. -/
theorem breit_magnetic {q : ℝ} {M : Fin 2 → Fin 2 → Fin 4 → ℂ} {G : ℂ × ℂ}
    (hG : IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) M G) :
    M 0 0 2 = I * e * q * (G.1 + G.2) := by
  have hg := Dirac.breit_bar_spinor_gamma_two_spinor hm (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) rfl rfl rfl rfl rfl rfl
  have hS := Dirac.breit_bar_spinor_lorentzGen_two_spinor hm (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) rfl rfl rfl rfl rfl rfl
  rw [hG 0 0 2]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    dotProduct_sub, hg, hS]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

/-- `ū γ⁰ u = 2 p⁰` at an on-shell momentum. -/
theorem bar_spinor_gamma_zero_spinor {p : Fin 4 → ℝ} (hp : Minkowski.dot p p = -m ^ 2)
    (hp0 : 0 < p 0) :
    Dirac.bar (Dirac.spinor m p 0) ⬝ᵥ (Dirac.gamma 0 *ᵥ Dirac.spinor m p 0) = 2 * p 0 := by
  have hu := Dirac.slash_mulVec_spinor m p hp 0
  have hw := Dirac.bar_vecMul_slash m p _ hu
  have hn := Dirac.bar_spinor_dotProduct_spinor m hm p hp hp0 0 0
  rw [ite_eq_left rfl] at hn
  have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℂ =>
    Dirac.bar (Dirac.spinor m p 0) ⬝ᵥ (X *ᵥ Dirac.spinor m p 0)) (Dirac.gamma_slash_anticomm 0 p)
  simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, hu, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, hn, smul_eq_mul, Matrix.mulVec_neg, Matrix.mulVec_smul,
    dotProduct_neg] at h
  rw [Matrix.dotProduct_mulVec _ (Dirac.slash p), hw, neg_dotProduct, smul_dotProduct,
    smul_eq_mul] at h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hm') ?_
  push_cast at h
  linear_combination h

/-- **`F₁ → 0` from the time component**: if in the Breit frame `M⁰₊₊ → 0` and `F₂` converges as
`q → 0⁺`, then `F₁ → 0`. -/
theorem tendsto_fst_zero (he : e ≠ 0) {M : ℝ → Fin 2 → Fin 2 → Fin 4 → ℂ} {G : ℝ → ℂ × ℂ} {a : ℂ}
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsSpinFormFactorPair e m (breitOut m q) (breitIn m q) (M q) (G q))
    (hM : Tendsto (fun q => M q 0 0 0) (𝓝[>] 0) (𝓝 0))
    (ha : Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun q => (G q).1) (𝓝[>] 0) (𝓝 0) := by
  set w : ℝ → Fin 4 → ℂ := fun q => Dirac.bar (Dirac.spinor m (breitOut m q) 0) with hw
  set u : ℝ → Fin 4 → ℂ := fun q => Dirac.spinor m (breitIn m q) 0 with hu
  have hwc : Continuous w := by
    have h := continuous_spinor_breitOut hm 0
    simp only [hw, Dirac.bar]
    exact h.star.matrix_vecMul continuous_const
  have huc : Continuous u := continuous_spinor_breitIn hm 0
  set g : ℝ → ℂ := fun q => w q ⬝ᵥ (Dirac.gamma 0 *ᵥ u q) with hg
  set S : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun q =>
    ∑ ν, ((Minkowski.lower (breitOut m q - breitIn m q) ν : ℝ) : ℂ) • Dirac.lorentzGen 0 ν with hS
  set h : ℝ → ℂ := fun q => w q ⬝ᵥ (S q *ᵥ u q) with hh
  have hgc : Continuous g := hwc.dotProduct (continuous_const.matrix_mulVec huc)
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun ν _ => Continuous.smul (continuous_ofReal.comp ?_)
      continuous_const
    have hd : Continuous fun q => breitOut m q - breitIn m q :=
      continuous_breitOut.sub continuous_breitIn
    unfold Minkowski.lower
    exact continuous_finsetSum _ fun ρ _ => continuous_const.mul ((continuous_apply ρ).comp hd)
  have hhc : Continuous h := hwc.dotProduct (hSc.matrix_mulVec huc)
  have hg0 : g 0 ≠ 0 := by
    have : g 0 = 2 * (breitIn m 0 0 : ℂ) := by
      simp only [hg, hw, hu, breitOut_zero]
      exact bar_spinor_gamma_zero_spinor hm (dot_breitIn 0) (breitIn_zero_pos hm 0)
    rw [this]
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (breitIn_zero_pos hm 0).ne')
  have hh0 : h 0 = 0 := by
    have : S 0 = 0 := by
      simp [hS, breitOut_zero, Minkowski.lower]
    simp [hh, this]
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have lg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hgc.tendsto 0).mono_left nhdsWithin_le_nhds
  have lh : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa only [hh0] using (hhc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have key : Tendsto (fun q => (M q 0 0 0 / e + I / m * (G q).2 * h q) / g q) (𝓝[>] 0)
      (𝓝 ((0 / e + I / m * a * 0) / g 0)) :=
    ((hM.div_const _).add ((ha.const_mul _).mul lh)).div lg hg0
  rw [show ((0 : ℂ) / e + I / m * a * 0) / g 0 = 0 by simp] at key
  refine key.congr' ?_
  filter_upwards [hG, lg.eventually_ne hg0] with q hq hgq
  have h1 := hq 0 0 0
  rw [WickModel.Headline.dotProduct_formFactor_mulVec] at h1
  rw [div_eq_iff hgq, h1]
  simp only [hg, hh, hS, hw, hu]
  field_simp
  ring

end FormFactors

/-- **The moment from the form factors**: if near `q = 0⁺` the order-`K` amplitudes in the Breit
frame exist with form factors `F₁`, `F₂` and `F₁ + F₂ → b`, the moment is `e b / (2m)`. -/
theorem isLSZResponseMomentPart_of_tendsto {P : Params} {Φ : Lepton.Flavors F}
    {D : Counterterms F} {K : ℕ} {e b : ℝ} (hm : 0 < Φ.mass Φ.openLine)
    {M : ℝ → Fin 2 → Fin 2 → Fin 4 → ℂ} {G : ℝ → ℂ × ℂ}
    (hM : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsLSZAmplitudePart P Φ D K (breitOut (Φ.mass Φ.openLine) q)
      (breitIn (Φ.mass Φ.openLine) q) (M q))
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsSpinFormFactorPair e (Φ.mass Φ.openLine)
      (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) (M q) (G q))
    (hb : Tendsto (fun q => (G q).1 + (G q).2) (𝓝[>] 0) (𝓝 (b : ℂ))) :
    IsLSZResponseMomentPart P Φ D K (e * b / (2 * Φ.mass Φ.openLine)) := by
  set m := Φ.mass Φ.openLine with hmdef
  intro η hη
  have hc : 0 < η / (|e| + 1) := by positivity
  have hb' := (Metric.tendsto_nhds.1 hb) _ hc
  obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 (hM.and (hG.and hb'))
  refine ⟨δ, hδ, fun q p' p hp' hp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_breit q hp' hp hp0' hp0 h1' h1 h2' h2 h3' h3
  obtain ⟨hMq, hGq, hbq⟩ := H ⟨hq, hqδ⟩
  refine ⟨M q, hMq, ?_⟩
  rw [breit_magnetic hm hGq]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 : I * e * q * ((G q).1 + (G q).2) - 2 * I * m * ((e * b / (2 * m) : ℝ) : ℂ) * q =
      I * e * q * ((G q).1 + (G q).2 - b) := by
    push_cast
    field_simp
  rw [e1, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq]
  rw [dist_eq_norm] at hbq
  calc |e| * q * ‖(G q).1 + (G q).2 - b‖ ≤ (|e| + 1) * q * (η / (|e| + 1)) := by
        gcongr
        linarith
    _ = η * q := by field_simp

end QED.GradedProof.Lande

end
