/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRealB
public import QED.FourLoop.SetFour.LoopSoftC
public import QED.FourLoop.SetFour.OpenCounter
public import QED.FourLoop.SetFour.OpenLineFacts
public import QED.FourLoop.SetFour.OpenPhotonSize
public import QED.FourLoop.SetFour.OpenWord
public import QED.FourLoop.SetOneD.ShiftMass

/-!
# Group IV(c): the parameter of the additional photon integrated out

At fixed regulators the coefficient is an integral over the parameter `s` of the additional photon
and the momenta `k₁`, `k₃`. Here the integral over `s` is done first:

* `integral_photonW`: the weight `photonW` gives the regulated photon `photonE`;
* `integral_chordLine`: the line with the photon at one place, as an integral over the photon
  momentum `l` with the regulated photon;
* `lineReg`: the renormalized line, `integral_radLine`: it is the integral of `radLine`;
* `waveReg_level`, `massReg_level`: its two counterterms are those of the electron at level `0`;
* `valueReg_eq_lineReg`: the value for one mass of the loop as an integral over `k₁` and `k₃` of the
  complex contraction. The integral is real by the reflection of the energies.

The electron mass is the unit.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set ComplexConjugate
open QED.TotalProof.Lbl
open QED.ChainPilot.Marked (Rule)
open QED.FourLoop.InnerLight (conjS conjS_mul conjS_smul conjS_one conjS_gammaE trace_conjS sign
  sign_mul_self tconj_sub)
open QED.FourLoop.LoopB (turnE turnE_add turnE_sub turnE_turnE sqE_turnE integral_turnE
  integral_turnE_prod conjS_propAt conjS_pauliE tconj_restE tconj_castE tensorSign
  tensorSign_mul_self conj_electronLine conj_softRing siteSign photons)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

variable {μ Λ : ℝ}

/-! ### The weight of the photon -/

theorem photonW_nonneg (hμ : 0 ≤ μ) (h : μ ≤ Λ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ photonW μ Λ s := by
  have h1 : μ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hμ h 2
  exact sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h1 hs)))

theorem photonW_le (μ Λ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    photonW μ Λ s ≤ Λ ^ 2 * (s * Real.exp (-μ ^ 2 * s)) := by
  have h1 : Real.exp (-(Λ ^ 2 * s)) = Real.exp (-μ ^ 2 * s) * Real.exp (-(Λ ^ 2 - μ ^ 2) * s) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(Λ ^ 2 - μ ^ 2) * s)
  have h3 := (Real.exp_pos (-μ ^ 2 * s)).le
  have h4 : 0 ≤ μ ^ 2 * s := by positivity
  have h5 : Real.exp (-(μ ^ 2 * s)) = Real.exp (-μ ^ 2 * s) := by ring_nf
  rw [photonW, h1, h5]
  nlinarith

/-- The weight against the size of the line at small and at large `s`. -/
theorem integrableOn_photonW_mul (hμ : 0 < μ) (h : μ ≤ Λ) {N : ℝ → ℝ} (hN : Measurable N)
    {C : ℝ} (hC : ∀ s, 0 < s → |N s| ≤ C * (1 + 1 / s + s ^ (-(3 / 2) : ℝ))) :
    IntegrableOn (fun s => photonW μ Λ s * N s) (Ioi 0) := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have i (q : ℝ) (hq : -1 < q) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hμ2
  have h3 := ((((i 1 (by norm_num)).add (i 0 (by norm_num))).add
    (i (-(1 / 2)) (by norm_num))).const_mul (Λ ^ 2 * |C|))
  refine Integrable.mono' h3 ((measurable_photonW μ Λ).mul hN).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs : 0 < s := hs
  have h4 := photonW_nonneg hμ.le h hs.le
  have h5 := photonW_le μ Λ hs.le
  have h6 : |N s| ≤ |C| * (1 + 1 / s + s ^ (-(3 / 2) : ℝ)) :=
    (hC s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h4]
  refine (mul_le_mul h5 h6 (abs_nonneg _) (by positivity)).trans_eq ?_
  have h7 : s * s ^ (-(3 / 2) : ℝ) = s ^ (-(1 / 2) : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne']; norm_num
  simp only [Pi.add_apply, Real.rpow_one, Real.rpow_zero, ← h7]
  field_simp

/-- **The integral over the parameter** gives the regulated photon. -/
theorem integral_photonW (hμ : 0 < μ) (h : μ ≤ Λ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi 0, photonW μ Λ s * Real.exp (-(s * t)) = photonE μ Λ t := by
  have hΛ := hμ.trans_le h
  have e (x : ℝ) (hx : 0 < x) : IntegrableOn (fun s => Real.exp (-(t + x ^ 2) * s)) (Ioi 0) ∧
      ∫ s in Ioi 0, Real.exp (-(t + x ^ 2) * s) = 1 / (t + x ^ 2) := by
    have h0 : -(t + x ^ 2) < 0 := by have : 0 < x ^ 2 := by positivity
                                     linarith
    refine ⟨integrableOn_exp_mul_Ioi h0 0, ?_⟩
    rw [integral_exp_mul_Ioi h0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  have h1 (s : ℝ) : photonW μ Λ s * Real.exp (-(s * t)) =
      Real.exp (-(t + μ ^ 2) * s) - Real.exp (-(t + Λ ^ 2) * s) := by
    rw [photonW, sub_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
  simp only [h1]
  rw [integral_sub (e μ hμ).1 (e Λ hΛ).1, (e μ hμ).2, (e Λ hΛ).2, photonE]

/-! ### The line with the photon at one place -/

/-- The exchange of the integrals over the parameter and the momentum of the photon. -/
theorem photon_exchange (hμ : 0 < μ) (h : μ ≤ Λ) {F : E4 → ℂ} (hF : Measurable F) {C : ℝ}
    (hi : ∀ s : ℝ, 0 < s → Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * F l) ∧
      ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) * F l‖ ≤ C * (1 + 1 / s + s ^ (-(3 / 2) : ℝ))) :
    Integrable (fun l : E4 => (photonE μ Λ (sqE l) : ℂ) * F l) ∧
      IntegrableOn (fun s => (photonW μ Λ s : ℂ) *
        ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * F l) (Ioi 0) ∧
      ∫ s in Ioi 0, (photonW μ Λ s : ℂ) * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * F l =
        ∫ l : E4, (photonE μ Λ (sqE l) : ℂ) * F l := by
  set G : ℝ × E4 → ℂ := fun x => (photonW μ Λ x.1 : ℂ) *
    ((Real.exp (-(x.1 * sqE x.2)) : ℂ) * F x.2) with hG
  have hm : Measurable G := by
    have h1 := measurable_photonW μ Λ
    have h2 := sqE_measurable
    simp only [hG]
    fun_prop
  have hn (s : ℝ) (hs : 0 < s) : ∫ l : E4, ‖G (s, l)‖ =
      photonW μ Λ s * ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) * F l‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun l => ?_)
    simp only [hG, norm_mul (photonW μ Λ s : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (photonW_nonneg hμ.le h hs.le)]
  have hN : Measurable fun s : ℝ => ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) * F l‖ := by
    have h2 := sqE_measurable
    have h3 : Measurable fun x : ℝ × E4 => ‖(Real.exp (-(x.1 * sqE x.2)) : ℂ) * F x.2‖ := by
      fun_prop
    exact (h3.stronglyMeasurable.integral_prod_right').measurable
  have hint : Integrable G ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hi s hs).1.const_mul (photonW μ Λ s : ℂ)
    · refine (integrableOn_photonW_mul hμ h hN (C := C) fun s hs => ?_).congr ?_
      · rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact (hi s hs).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (hn s hs).symm
  have e (l : E4) : ∫ s in Ioi 0, G (s, l) = (photonE μ Λ (sqE l) : ℂ) * F l := by
    rw [← integral_photonW hμ h (sqE_nonneg l), ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [hG]
    push_cast
    ring
  have e' (s : ℝ) : ∫ l : E4, G (s, l) =
      (photonW μ Λ s : ℂ) * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * F l :=
    integral_const_mul (photonW μ Λ s : ℂ) fun l => (Real.exp (-(s * sqE l)) : ℂ) * F l
  refine ⟨hint.integral_prod_right.congr (.of_forall e),
    hint.integral_prod_left.congr (.of_forall e'), ?_⟩
  simp only [← e, ← e']
  exact integral_integral_swap hint

/-- The line with the photon at the place `c` and the regulated photon propagator. -/
noncomputable def chordReg (μ Λ : ℝ) (c : Fin 4 × Fin 4) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : E4, (photonE μ Λ (sqE l) : ℂ) *
    ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ

private theorem chord_size {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) {c : Fin 4 × Fin 4}
    (hc : c ∈ chords) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∃ C : ℝ, ∀ s : ℝ, 0 < s →
      Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) ∧
      ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
          C * (1 + 1 / s + s ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨A, hA, hS⟩ := self_integral k₁ k₃
  obtain ⟨B, hB, hP⟩ := span_integral
  rw [chords_eq] at hc
  by_cases hs : c ∈ spans
  · refine ⟨B * lineSize k₁ k₃, fun s h => ?_⟩
    obtain ⟨i, b⟩ := hP s h k₁ k₃ h₁ h₃ c hs a u ρ
    refine ⟨i, b.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (lineSize_nonneg _ _)))⟩
    have : 0 ≤ s ^ (-(3 / 2) : ℝ) := by positivity
    linarith
  · refine ⟨A, fun s h => ?_⟩
    have hc' : c ∈ ({(1, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      tauto
    obtain ⟨i, b⟩ := hS s h c hc' a u ρ
    exact ⟨i, b.trans (mul_le_mul_of_nonneg_left (by linarith) hA)⟩

/-- **The line with the additional photon**, integrated over the parameter of the photon. -/
theorem integral_chordLine (hμ : 0 < μ) (h : μ ≤ Λ) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0)
    {c : Fin 4 × Fin 4} (hc : c ∈ chords) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable (fun l : E4 => (photonE μ Λ (sqE l) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) ∧
      IntegrableOn (fun s => (photonW μ Λ s : ℂ) * chordLine s c k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi 0, (photonW μ Λ s : ℂ) * chordLine s c k₁ k₃ a u ρ =
        chordReg μ Λ c k₁ k₃ a u ρ := by
  obtain ⟨C, hC⟩ := chord_size h₁ h₃ hc a u ρ
  obtain ⟨i1, i2, e⟩ := photon_exchange hμ h
    (Finset.measurable_fun_sum _ fun ν _ => measurable_word k₁ k₃ c ν a u ρ) hC
  have h2 (s : ℝ) : (photonW μ Λ s : ℂ) * chordLine s c k₁ k₃ a u ρ =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ((photonW μ Λ s : ℂ) * ∫ l : E4,
        (Real.exp (-(s * sqE l)) : ℂ) *
          ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) := by
    rw [chordLine]; ring
  refine ⟨i1, ?_, ?_⟩
  · simp only [h2]
    exact i2.const_mul _
  · simp only [h2]
    rw [integral_const_mul, e, chordReg]

/-! ### The renormalized line -/

/-- The wave-function counterterm of the regulated photon, in units of `α/π`. -/
noncomputable def waveReg (μ Λ : ℝ) : ℝ := ∫ s in Ioi 0, photonW μ Λ s * waveOne s

/-- The mass shift of the regulated photon, in units of `α/π`. -/
noncomputable def massReg (μ Λ : ℝ) : ℝ := ∫ s in Ioi 0, photonW μ Λ s * massOne s

theorem integrableOn_waveOne (hμ : 0 < μ) (h : μ ≤ Λ) :
    IntegrableOn (fun s => photonW μ Λ s * waveOne s) (Ioi 0) := by
  refine integrableOn_photonW_mul hμ h waveOne_measurable (C := 5 / 2) fun s hs => ?_
  have h1 := waveOne_add_le hs
  have h2 : 0 < 1 / s := by positivity
  have h3 : 0 ≤ s ^ (-(3 / 2) : ℝ) := by positivity
  have h4 : 1 / (4 * s) = 1 / 4 * (1 / s) := by field_simp
  rw [h4] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem integrableOn_massOne (hμ : 0 < μ) (h : μ ≤ Λ) :
    IntegrableOn (fun s => photonW μ Λ s * massOne s) (Ioi 0) := by
  obtain ⟨g, hg, e⟩ := massOne_eqOn
  obtain ⟨C, h0, h1⟩ := massOne_bound
  refine (integrableOn_photonW_mul hμ h hg (C := |C| + 1) fun s hs => ?_).congr_fun
    (fun s hs => by simp only [e hs]) measurableSet_Ioi
  rw [← e hs]
  have h2 : 0 < 1 / s := by positivity
  have h3 : 0 ≤ s ^ (-(3 / 2) : ℝ) := by positivity
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have hqq : √s * √s = s := Real.mul_self_sqrt hs.le
  have hCa := abs_nonneg C
  rcases le_total s 1 with hs1 | hs1
  · have h4 := h0 s ⟨hs, hs1⟩
    have hq1 : √s ≤ 1 := Real.sqrt_le_one.2 hs1
    have h5 : C / √s ≤ |C| * (1 / s) := by
      rw [mul_one_div]
      refine (div_le_div_of_nonneg_right (le_abs_self C) hq.le).trans
        (div_le_div_of_nonneg_left hCa hs ?_)
      nlinarith
    have h6 : 3 / (4 * s) = 3 / 4 * (1 / s) := by field_simp
    rw [h6] at h4
    have h7 := h4.trans h5
    rw [abs_le] at h7 ⊢
    have h8 : 0 ≤ |C| * s ^ (-(3 / 2) : ℝ) := by positivity
    constructor <;> nlinarith [h7.1, h7.2]
  · have h4 := h1 s hs1
    have hq1 : 1 ≤ √s := Real.one_le_sqrt.2 hs1
    have h5 : C / (s * √s) ≤ |C| := by
      refine (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (div_le_self hCa ?_)
      nlinarith
    have h8 : 0 ≤ |C| * s ^ (-(3 / 2) : ℝ) := by positivity
    have h9 : 0 ≤ |C| * (1 / s) := by positivity
    nlinarith

/-- The wave-function counterterm at level `0`. -/
theorem waveReg_level {X : WickModel.Params} {D : OrderNine.Ct} (h : ChainPilot.KS.Physical X)
    (hd : OrderNine.lower X D) : X.e ^ 2 * D.d₂ (.inl 0) 0 =
      X.e ^ 2 / (4 * Real.pi ^ 2) * waveReg (X.mγ / X.m) (X.Λ / X.m) := (waveOne_level h hd).2

/-- The mass counterterm minus the wave-function counterterm at level `0`. -/
theorem massReg_level {X : WickModel.Params} {D : OrderNine.Ct} (h : ChainPilot.KS.Physical X)
    (hd : OrderNine.lower X D) : X.e ^ 2 * QuenchedLoop.Rows.shiftZero D =
      X.e ^ 2 / (4 * Real.pi ^ 2) * massReg (X.mγ / X.m) (X.Λ / X.m) := by
  rw [QuenchedLoop.Rows.shiftZero_photon h hd, massReg]
  simp only [← QuenchedLoop.Rows.weight_eq]
  rfl

/-- **The renormalized open line** with the regulated photon. -/
noncomputable def lineReg (μ Λ : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∑ c ∈ chords, chordReg μ Λ c k₁ k₃ a u ρ + waveReg μ Λ * electronLine 1 k₁ k₃ a u ρ -
    massReg μ Λ * massLine k₁ k₃ a u ρ

/-- **The integral of `radLine` over the parameter of the photon.** -/
theorem integral_radLine (hμ : 0 < μ) (h : μ ≤ Λ) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    IntegrableOn (fun s => (photonW μ Λ s : ℂ) * radLine s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi 0, (photonW μ Λ s : ℂ) * radLine s k₁ k₃ a u ρ = lineReg μ Λ k₁ k₃ a u ρ := by
  have e (s : ℝ) : (photonW μ Λ s : ℂ) * radLine s k₁ k₃ a u ρ =
      ∑ c ∈ chords, (photonW μ Λ s : ℂ) * chordLine s c k₁ k₃ a u ρ +
        ((photonW μ Λ s * waveOne s : ℝ) : ℂ) * electronLine 1 k₁ k₃ a u ρ -
          ((photonW μ Λ s * massOne s : ℝ) : ℂ) * massLine k₁ k₃ a u ρ := by
    rw [radLine, ← Finset.mul_sum]
    push_cast
    ring
  have i1 : IntegrableOn (fun s => ∑ c ∈ chords, (photonW μ Λ s : ℂ) *
      chordLine s c k₁ k₃ a u ρ) (Ioi 0) :=
    integrable_finsetSum _ fun c hc => (integral_chordLine hμ h h₁ h₃ hc a u ρ).2.1
  have i2 : IntegrableOn (fun s => ((photonW μ Λ s * waveOne s : ℝ) : ℂ) *
      electronLine 1 k₁ k₃ a u ρ) (Ioi 0) := (integrableOn_waveOne hμ h).ofReal.mul_const _
  have i3 : IntegrableOn (fun s => ((photonW μ Λ s * massOne s : ℝ) : ℂ) *
      massLine k₁ k₃ a u ρ) (Ioi 0) := (integrableOn_massOne hμ h).ofReal.mul_const _
  have i4 : IntegrableOn (fun s => ∑ c ∈ chords, (photonW μ Λ s : ℂ) * chordLine s c k₁ k₃ a u ρ +
      ((photonW μ Λ s * waveOne s : ℝ) : ℂ) * electronLine 1 k₁ k₃ a u ρ) (Ioi 0) := i1.add i2
  simp only [e]
  refine ⟨i4.sub i3, ?_⟩
  rw [integral_sub i4 i3, integral_add i1 i2, integral_mul_const, integral_mul_const,
    integral_finsetSum _ fun c hc => (integral_chordLine hμ h h₁ h₃ hc a u ρ).2.1, lineReg,
    waveReg, massReg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  congr 2
  exact Finset.sum_congr rfl fun c hc => (integral_chordLine hμ h h₁ h₃ hc a u ρ).2.2

/-! ### The reflection of the energies -/

theorem conjS_lineProp (k : E4) : conjS (lineProp k) = lineProp (turnE k) := by
  rw [← propAt_rest, ← propAt_rest, conjS_propAt, tconj_sub, tconj_restE, tconj_castE]

theorem conjS_bare (κ : Fin 4 → E4) (r : Fin 4) :
    conjS (bare κ r) = bare (fun j => turnE (κ j)) r := by
  rw [bare, bare]
  split_ifs
  · exact conjS_one
  · exact conjS_lineProp _

theorem conjS_dressed (κ : Fin 4 → E4) (l : E4) (ν : Fin 4) {i j : Fin 4} (hij : i ≤ j)
    (r : Fin 4) : conjS (dressed κ l ν i j r) =
      ((if r = i then sign ν else 1) * (if r = j then sign ν else 1)) •
        dressed (fun j => turnE (κ j)) (turnE l) ν i j r := by
  rw [dressed, dressed]
  by_cases h : r < i ∨ j < r
  · have h1 : r ≠ i := by rintro rfl; rcases h with h | h <;> omega
    have h2 : r ≠ j := by rintro rfl; rcases h with h | h <;> omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, one_mul, one_smul,
      conjS_bare]
  · rw [ite_eq_right h, ite_eq_right h]
    split_ifs <;>
      simp only [conjS_mul, conjS_bare, conjS_gammaE, conjS_lineProp, turnE_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, one_mul, mul_one, one_smul]

theorem conj_lineWord (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (lineWord S a u ρ) = tensorSign a u ρ * lineWord (fun r => conjS (S r)) a u ρ := by
  rw [lineWord, ← trace_conjS]
  simp only [conjS_mul, conjS_gammaE, conjS_pauliE, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [lineWord, tensorSign, Fin.prod_univ_three]
  ring

theorem turnE_segment (k₁ k₃ : E4) :
    (fun j => turnE (segment k₁ k₃ j)) = segment (turnE k₁) (turnE k₃) := by
  have h : turnE 0 = 0 := by simpa using turnE_sub 0 0
  funext j
  fin_cases j <;> simp [segment, h]

theorem conj_dressedWord (k₁ k₃ l : E4) (ν : Fin 4) {c : Fin 4 × Fin 4} (hc : c.1 ≤ c.2)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) = tensorSign a u ρ *
      lineWord (dressed (segment (turnE k₁) (turnE k₃)) (turnE l) ν c.1 c.2) a u ρ := by
  rw [conj_lineWord]
  simp only [conjS_dressed _ _ _ hc, turnE_segment]
  rw [lineWord_smul, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ,
    Finset.prod_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _), sign_mul_self, one_mul]

theorem conj_massLine (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (massLine k₁ k₃ a u ρ) = tensorSign a u ρ * massLine (turnE k₁) (turnE k₃) a u ρ := by
  rw [massLine, massLine, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [conj_lineWord]
  congr 2
  funext r
  rw [conjS_mul, conjS_bare, turnE_segment]
  split_ifs
  · rw [conjS_bare, turnE_segment]
  · rw [conjS_one]

theorem conj_chordReg (μ Λ : ℝ) {c : Fin 4 × Fin 4} (hc : c.1 ≤ c.2) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : conj (chordReg μ Λ c k₁ k₃ a u ρ) =
      tensorSign a u ρ * chordReg μ Λ c (turnE k₁) (turnE k₃) a u ρ := by
  have h1 : conj (∫ l : E4, (photonE μ Λ (sqE l) : ℂ) *
      ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) = tensorSign a u ρ *
        ∫ l : E4, (photonE μ Λ (sqE l) : ℂ) *
          ∑ ν, lineWord (dressed (segment (turnE k₁) (turnE k₃)) l ν c.1 c.2) a u ρ := by
    rw [← integral_conj, ← integral_const_mul, ← integral_turnE (fun l => tensorSign a u ρ *
      ((photonE μ Λ (sqE l) : ℂ) *
        ∑ ν, lineWord (dressed (segment (turnE k₁) (turnE k₃)) l ν c.1 c.2) a u ρ))]
    refine integral_congr_ae (.of_forall fun l => ?_)
    simp only [map_mul, map_sum, conj_ofReal, conj_dressedWord _ _ _ _ hc, sqE_turnE,
      ← Finset.mul_sum]
    ring
  rw [chordReg, chordReg, map_mul, h1]
  simp only [map_inv₀, map_mul, map_pow, conj_ofReal, map_ofNat]
  ring

/-- **The renormalized line at the reflected momenta.** -/
theorem conj_lineReg (μ Λ : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (lineReg μ Λ k₁ k₃ a u ρ) =
      tensorSign a u ρ * lineReg μ Λ (turnE k₁) (turnE k₃) a u ρ := by
  have h1 : ∑ c ∈ chords, conj (chordReg μ Λ c k₁ k₃ a u ρ) =
      tensorSign a u ρ * ∑ c ∈ chords, chordReg μ Λ c (turnE k₁) (turnE k₃) a u ρ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc =>
      conj_chordReg μ Λ (Finset.mem_filter.1 hc).2.1 k₁ k₃ a u ρ
  have h2 := conj_electronLine 1 k₁ k₃ a u ρ
  rw [← tensorSign] at h2
  simp only [lineReg, map_sub, map_add, map_sum, map_mul, conj_ofReal, h1, h2, conj_massLine]
  ring

theorem currentC_loop : ∀ i, Finset.univ.val.map (Ring.currentC i 0).ringRule =
    {Rule.gauge none, .gauge (Ring.away 0), .gauge (Ring.away 1), .gauge (Ring.away 2)} := by
  decide +kernel

theorem sign_currentC (i : Fin 6) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ∏ j, siteSign u (Fin.append a a) ((Ring.currentC i 0).ringRule j) =
      (∏ j, sign (a j)) * sign u := by
  have h := congrArg (fun s => (s.map (siteSign u (Fin.append a a))).prod) (currentC_loop i)
  simp only [Multiset.map_map, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton] at h
  refine h.trans ?_
  change sign u * (sign (a 0) * (sign (a 1) * sign (a 2))) = _
  rw [Fin.prod_univ_three]
  ring

/-- **The closed loop at the reflected momenta.** -/
theorem conj_loopTensor (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (loopTensor k₁ k₃ a u ρ) = tensorSign a u ρ * loopTensor (turnE k₁) (turnE k₃) a u ρ := by
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have e1 := (LoopC.integral_softRing_currentC k₁ k₃ a u ρ).2
  have e2 := (LoopC.integral_softRing_currentC (turnE k₁) (turnE k₃) a u ρ).2
  have h := congrArg conj e1
  rw [← integral_conj] at h
  have h3 (L : E4) : conj (∑ i, LoopB.softRing (Ring.currentC i 0) ![k₁, k₃ - k₁, L]
      (Fin.append a a) u ρ) = tensorSign a u ρ * ∑ i, LoopB.softRing (Ring.currentC i 0)
        ![turnE k₁, turnE k₃ - turnE k₁, turnE L] (Fin.append a a) u ρ := by
    have hz : (fun j => turnE ((![k₁, k₃ - k₁, L] : Fin 3 → E4) j)) =
        ![turnE k₁, turnE k₃ - turnE k₁, turnE L] := by
      funext j; fin_cases j <;> simp [turnE_sub]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (conj_softRing (Ring.currentC i 0) _ (Fin.append a a) u ρ).trans ?_
    rw [sign_currentC, hz, tensorSign]
  simp only [h3] at h
  rw [integral_const_mul, integral_turnE (fun L => ∑ i, LoopB.softRing (Ring.currentC i 0)
    ![turnE k₁, turnE k₃ - turnE k₁, L] (Fin.append a a) u ρ), e2, map_mul, map_pow,
    conj_ofReal] at h
  refine mul_left_cancel₀ hπ ?_
  rw [← h]
  ring

/-! ### The value -/

/-- The renormalized line contracted with the loop of mass `M`. -/
noncomputable def contractReg (μ Λ M : ℝ) (k : E4 × E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
    lineReg μ Λ k.1 k.2 a u ρ * loopTensor (M⁻¹ • k.1) (M⁻¹ • k.2) a u ρ

theorem turnE_smul (c : ℝ) (k : E4) : turnE (c • k) = c • turnE k := by
  funext μ
  refine ofReal_injective ?_
  simp only [LoopB.turnE_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [LoopB.turnE_apply]
  ring

theorem conj_contractReg (μ Λ M : ℝ) (k : E4 × E4) :
    conj (contractReg μ Λ M k) = contractReg μ Λ M (turnE k.1, turnE k.2) := by
  simp only [contractReg, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  rw [conj_lineReg, conj_loopTensor, turnE_smul, turnE_smul]
  linear_combination (lineReg μ Λ (turnE k.1) (turnE k.2) a u ρ *
    loopTensor (M⁻¹ • turnE k.1) (M⁻¹ • turnE k.2) a u ρ) * tensorSign_mul_self a u ρ

/-- The complex integrand at fixed regulators. -/
noncomputable def complexReg (μ Λ M : ℝ) (x : ℝ × E4 × E4) : ℂ :=
  (photonW μ Λ x.1 : ℂ) * ((photons μ Λ x.2 : ℂ) * contraction M x.1 x.2.1 x.2.2)

theorem complexReg_re (μ Λ M : ℝ) (x : ℝ × E4 × E4) :
    (complexReg μ Λ M x).re = densityReg μ Λ M x := by
  rw [complexReg, re_ofReal_mul, re_ofReal_mul, densityReg, photons]
  ring

theorem integrableOn_complexReg {M : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) (hM : 1 ≤ M) :
    IntegrableOn (complexReg μ Λ M) region := by
  obtain ⟨C, -, hC⟩ := loopFacts.exists_loopAt_le (by norm_num) (by norm_num)
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hc (x : ℝ × E4 × E4) : contraction M x.1 x.2.1 x.2.2 = M * lineSum (loopAt M) x := by
    simp only [contraction, lineSum, loopAt, Finset.mul_sum, Complex.real_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    push_cast
    field_simp
  have e (x : ℝ × E4 × E4) : complexReg μ Λ M x =
      M * ((photonW μ Λ x.1 : ℂ) * ((photons μ Λ x.2 : ℂ) * lineSum (loopAt M) x)) := by
    rw [complexReg, hc]; ring
  rw [funext e]
  refine Integrable.const_mul ?_ _
  refine ((lineFacts.integrableOn_dominant (α := 1) (β := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (C * M ^ ((3 / 4 : ℝ) - 1))).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_
      (aesm_lineSum (measurable_loopAt M)))
    · exact (measurable_ofReal.comp ((measurable_photonW μ Λ).comp
        measurable_fst)).aestronglyMeasurable
    · exact (measurable_ofReal.comp ((LoopB.measurable_photons μ Λ).comp
        measurable_snd)).aestronglyMeasurable
  · filter_upwards [ae_region LoopB.ae_axes] with x ⟨hs, hk⟩
    have h1 := norm_lineSum_le (x := x) (hC M hM x.2)
    have h2 := (norm_nonneg _).trans h1
    have h3 : |photons μ Λ x.2| ≤ LoopB.masslessPhotons x.2 :=
      LoopB.photonBound_photons hμ h x.2 hk
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, dominant]
    calc _ ≤ 1 * (LoopB.masslessPhotons x.2 * _) :=
          mul_le_mul (photonW_mem hμ h hs) (mul_le_mul h3 h1 (norm_nonneg _)
            (masslessPhotons_nonneg _)) (by positivity) zero_le_one
      _ = _ := by ring

/-- **The value for a loop of mass `M`** at fixed regulators, as an integral over the momenta of the
photons between the line and the loop. -/
theorem valueReg_eq_lineReg {M : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hM : 1 ≤ M) :
    Integrable (fun k : E4 × E4 => (photons μ Λ k : ℂ) * contractReg μ Λ M k) ∧
      (valueReg μ Λ M : ℂ) = -(1 / (3072 * Real.pi ^ 4 * M)) *
        ∫ k : E4 × E4, (photons μ Λ k : ℂ) * contractReg μ Λ M k := by
  have hi := integrableOn_complexReg hμ.le h hM
  have hi' : Integrable (complexReg μ Λ M) ((volume.restrict (Ioi 0)).prod volume) := by
    rw [← volume_region]; exact hi
  have key : ∀ᵐ k : E4 × E4, ∫ s in Ioi 0, complexReg μ Λ M (s, k) =
      (photons μ Λ k : ℂ) * contractReg μ Λ M k := by
    filter_upwards [LoopB.ae_axes] with k hk
    have h₁ : k.1 ≠ 0 := fun h0 => hk.1 0 (by rw [h0]; rfl)
    have h₃ : k.2 ≠ 0 := fun h0 => hk.2.1 0 (by rw [h0]; rfl)
    have e (s : ℝ) : complexReg μ Λ M (s, k) = (photons μ Λ k : ℂ) *
        ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, (photonW μ Λ s : ℂ) *
          radLine s k.1 k.2 a u ρ * loopTensor (M⁻¹ • k.1) (M⁻¹ • k.2) a u ρ := by
      simp only [complexReg, contraction, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    have i (a : Fin 3 → Fin 4) (u ρ : Fin 4) :=
      (integral_radLine hμ h h₁ h₃ a u ρ).1.mul_const (loopTensor (M⁻¹ • k.1) (M⁻¹ • k.2) a u ρ)
    simp only [e]
    rw [integral_const_mul, contractReg, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun ρ _ => i a u ρ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun ρ _ => i a u ρ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun ρ _ => i a u ρ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_mul_const, (integral_radLine hμ h h₁ h₃ a u ρ).2]
  refine ⟨hi'.integral_prod_right.congr key, ?_⟩
  set J := ∫ k : E4 × E4, (photons μ Λ k : ℂ) * contractReg μ Λ M k with hJ
  have e1 : ∫ x in region, complexReg μ Λ M x = J := by
    rw [volume_region, integral_prod_symm _ hi']
    exact integral_congr_ae key
  have e2 : ∫ x in region, densityReg μ Λ M x = J.re := by
    rw [← e1]
    simp only [← complexReg_re]
    exact integral_re hi
  have e3 : conj J = J := by
    rw [hJ, ← integral_conj,
      ← integral_turnE_prod fun k => (photons μ Λ k : ℂ) * contractReg μ Λ M k]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [map_mul, conj_ofReal, conj_contractReg, photons, ← turnE_sub, sqE_turnE]
  rw [valueReg, e2]
  push_cast
  rw [conj_eq_iff_re.1 e3]

end QED.FourLoop.OpenPhoton

end
