/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTransverse
public import QED.FourLoop.SetOneD.ElectronMassOne
public import QED.FourLoop.SetOneD.CopyLog
public import QED.FourLoop.SetOneD.RowsTheorem
import QED.FourLoop.SetOneD.ShiftMass
import QED.ThreeLoopE.SetECtDensOneInt

/-!
# Group IV(b): the regulated tensor as an integral over the photon parameter

The regulated propagator of the inner photon is the integral of `regWeight μ Λ s * exp (-s q)` over
`s > 0`. The integral over the two loop momenta converges absolutely with this propagator, so the
two integrations can be exchanged; the mass counterterm is the integral of `massOne`.

* `tendsto_regWeight_integral`: the weight without regulators;
* `tendsto_massShiftE`: the difference of the mass shifts of two fermions;
* `regTensor_eq_integral`: the regulated tensor;
* `massShiftE_eq_shiftZero`: `massShiftE` in terms of the electron counterterms on shell.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)
open QED.FourLoop.QuenchedLoop.Electron (massLead massRest massRest_integrable_self)
open QED.FourLoop.QuenchedLoop.Copies (frullani)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The weight of the inner photon -/

/-- The weight of the photon parameter `s` for the regulators `μ` and `Λ`. -/
noncomputable def regWeight (μ Λ s : ℝ) : ℝ := Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s))

theorem regWeight_mem {μ Λ s : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) (hs : 0 < s) :
    0 ≤ regWeight μ Λ s ∧ regWeight μ Λ s ≤ 1 := by
  have h1 : Real.exp (-(Λ ^ 2 * s)) ≤ Real.exp (-(μ ^ 2 * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  have h2 : Real.exp (-(μ ^ 2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg μ])
  unfold regWeight
  exact ⟨by linarith, by linarith [Real.exp_pos (-(Λ ^ 2 * s))]⟩

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_regWeight_smul_le {μ Λ s : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) (hs : 0 < s) (v : E) :
    ‖regWeight μ Λ s • v‖ ≤ ‖v‖ := by
  obtain ⟨h0, h1⟩ := regWeight_mem hμ h hs
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem regWeight_integrable {μ Λ : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0)) : IntegrableOn (fun s => regWeight μ Λ s • f s) (Ioi 0) := by
  have hm : Measurable (regWeight μ Λ) := by unfold regWeight; fun_prop
  refine hf.norm.mono' (hm.aestronglyMeasurable.smul hf.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_regWeight_smul_le hμ h hs _

/-- Without regulators the weight is one. -/
theorem tendsto_regWeight_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ Λ : ι → ℝ} (hμ : Tendsto μ l (𝓝[>] 0)) (hΛ : Tendsto Λ l atTop) {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun r => ∫ s in Ioi (0 : ℝ), regWeight (μ r) (Λ r) s • f s) l
      (𝓝 (∫ s in Ioi (0 : ℝ), f s)) := by
  have hμ' := tendsto_nhdsWithin_iff.1 hμ
  have hev : ∀ᶠ r in l, 0 ≤ μ r ∧ μ r ≤ Λ r := by
    filter_upwards [hμ'.2, hμ'.1.eventually_le_const one_pos, hΛ.eventually_ge_atTop 1]
      with r h1 h2 h3
    exact ⟨le_of_lt h1, h2.trans h3⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖) ?_ ?_ hf.norm ?_
  · filter_upwards [hev] with r hr
    exact (regWeight_integrable hr.1 hr.2 hf).1
  · filter_upwards [hev] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_regWeight_smul_le hr.1 hr.2 hs _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have h1 : Tendsto (fun r => Real.exp (-(μ r ^ 2 * s))) l (𝓝 1) := by
      have := (((hμ'.1.pow 2).mul_const s).neg).rexp
      simpa using this
    have h2 : Tendsto (fun r => Real.exp (-(Λ r ^ 2 * s))) l (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_pow_atTop two_ne_zero).comp hΛ).atTop_mul_const hs)
    have := (h1.sub h2).smul_const (f s)
    simpa [regWeight] using this

end Weight

/-! ### The mass shift -/

/-- The mass shift is a logarithm and a convergent integral. -/
theorem massShiftE_eq {μ Λ : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ Λ) :
    massShiftE μ Λ = 3 / 4 * (Real.log (1 + Λ ^ 2) - Real.log (1 + μ ^ 2)) +
      ∫ s in Ioi (0 : ℝ), regWeight μ Λ s • massRest s := by
  have hf := frullani (a := 1 + μ ^ 2) (b := 1 + Λ ^ 2) (by positivity) (by positivity)
  rw [← Real.log_div (by positivity) (by positivity), ← hf.2.1, ← integral_const_mul,
    ← integral_add (hf.1.const_mul _) (regWeight_integrable hμ h massRest_integrable_self),
    massShiftE, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have e (x : ℝ) : Real.exp (-((1 + x ^ 2) * s)) = Real.exp (-(x ^ 2 * s)) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  simp only [e, massRest, massLead, regWeight, smul_eq_mul]
  field_simp
  ring

/-- The regulators in units of a mass. -/
theorem tendsto_scale {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r : ℝ × ℝ => r.1 / m) (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0) ∧
      Tendsto (fun r : ℝ × ℝ => r.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop := by
  refine ⟨Tendsto.comp (g := fun x : ℝ => x / m) ?_ tendsto_fst,
    (tendsto_id.atTop_div_const hm).comp tendsto_snd⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun x : ℝ => x / m) (𝓝 0) (𝓝 (0 / m)) := tendsto_id.div_const m
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_pos hx hm

/-- The regulators are eventually in order. -/
theorem eventually_regulators :
    ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < r.1 ∧ r.1 ≤ r.2 ∧ 0 < r.2 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r hr
  exact ⟨hr.1.1, hr.1.2.le.trans hr.2, one_pos.trans_le hr.2⟩

/-- **The mass shifts of two fermions** differ by the logarithm of the ratio of the masses. -/
theorem tendsto_massShiftE {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    Tendsto (fun r : ℝ × ℝ => massShiftE (r.1 / m) (r.2 / m) - massShiftE (r.1 / M) (r.2 / M))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (3 / 2 * Real.log (M / m))) := by
  have key {c : ℝ} (hc : 0 < c) : Tendsto (fun r : ℝ × ℝ =>
      massShiftE (r.1 / c) (r.2 / c) - 3 / 4 * Real.log (r.2 ^ 2)) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (-(3 / 2 * Real.log c) + ∫ s in Ioi (0 : ℝ), massRest s)) := by
    obtain ⟨t1, t2⟩ := tendsto_scale hc
    have h0 : Tendsto (fun r : ℝ × ℝ => Real.log ((r.2⁻¹) ^ 2 + (c⁻¹) ^ 2))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.log (0 ^ 2 + (c⁻¹) ^ 2))) :=
      (((tendsto_inv_atTop_zero.comp tendsto_snd).pow 2).add_const _).log (by positivity)
    have h1 : Tendsto (fun r : ℝ × ℝ => Real.log (1 + (r.1 / c) ^ 2)) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (Real.log (1 + 0 ^ 2))) :=
      (((t1.mono_right nhdsWithin_le_nhds).pow 2).const_add 1).log (by norm_num)
    have h2 := ((h0.sub h1).const_mul (3 / 4)).add
      (tendsto_regWeight_integral t1 t2 massRest_integrable_self)
    have e : 3 / 4 * (Real.log (0 ^ 2 + (c⁻¹) ^ 2) - Real.log (1 + 0 ^ 2)) =
        -(3 / 2 * Real.log c) := by
      simp [Real.log_pow, Real.log_inv]; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_regulators] with r ⟨hr1, hr, hr2⟩
    have e2 : 1 + (r.2 / c) ^ 2 = r.2 ^ 2 * ((r.2⁻¹) ^ 2 + (c⁻¹) ^ 2) := by field_simp
    rw [massShiftE_eq (by positivity) (by gcongr), e2,
      Real.log_mul (by positivity) (by positivity)]
    ring
  have h := (key hm).sub (key hM)
  rw [Real.log_div hM.ne' hm.ne']
  convert h using 2 <;> ring

/-! ### The regulated propagator -/

theorem measurable_sqE : Measurable sqE := by unfold sqE; fun_prop

private theorem exp_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => Real.exp (-(a * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-(a * s)) = 1 / a := by
  have h1 := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  have h2 := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [neg_mul] at h1 h2
  exact ⟨h1, by rw [h2]; simp⟩

/-- **The regulated propagator** as an integral over the parameter. -/
theorem photonE_eq_integral {μ Λ q : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hq : 0 ≤ q) :
    IntegrableOn (fun s => regWeight μ Λ s * Real.exp (-s * q)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), regWeight μ Λ s * Real.exp (-s * q) = photonE μ Λ q := by
  have hΛ := hμ.trans_le h
  have a1 := exp_integral (a := q + μ ^ 2) (by positivity)
  have a2 := exp_integral (a := q + Λ ^ 2) (by positivity)
  have e : (fun s => regWeight μ Λ s * Real.exp (-s * q)) = fun s =>
      Real.exp (-((q + μ ^ 2) * s)) - Real.exp (-((q + Λ ^ 2) * s)) := by
    funext s
    rw [regWeight, sub_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  refine ⟨Integrable.sub a1.1 a2.1, ?_⟩
  rw [integral_sub a1.1 a2.1, a1.2, a2.2, photonE]

/-- The density of the mass counterterm is integrable with regulators. -/
theorem integrable_massOne {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) :
    IntegrableOn (fun s => regWeight μ Λ s * massOne s) (Ioi 0) := by
  rcases h.eq_or_lt with rfl | h
  · simp [regWeight]
  · have h1 : IntegrableOn (fun s => (ThreeLoopE.ctReg μ Λ s : ℂ) * ThreeLoopE.ctS₁ 4 s) (Ioi 0) :=
      ThreeLoopE.ctOneInt_factors hμ h (ThreeLoopE.ctS₁ 4) (by simp)
    refine ((Complex.reCLM.integrable_comp h1).const_mul (-1 / 4)).congr (.of_forall fun s => ?_)
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, ThreeLoopE.ctReg, regWeight, massOne]
    ring

/-- The sum over the 60 graphs is integrable if each graph is. -/
theorem integrable_chordRing {φ : ℝ → ℝ} {k₁ k₃ : E4}
    (H : ∀ (i : Fin 6) (c : Fin 10) (d : Fin 8 → Fin 4) (u ρ : Fin 4), Integrable fun x : E4 × E4 =>
      (φ (sqE x.2) : ℂ) * softRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] d u ρ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun x : E4 × E4 => (φ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ := by
  simp only [chordRing, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ =>
    integrable_finsetSum _ fun ν _ => H i c _ u ρ

/-- **Exchange of the integrations** over the parameter and over the loop momenta. -/
theorem photon_fubini {μ Λ : ℝ} (hμ : 0 < μ) (h : μ < Λ) {f : E4 × E4 → ℂ}
    (hf : Integrable fun x : E4 × E4 => (photonE μ Λ (sqE x.2) : ℂ) * f x) :
    IntegrableOn (fun s => regWeight μ Λ s • ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * f x)
        (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), regWeight μ Λ s • ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * f x =
        ∫ x : E4 × E4, (photonE μ Λ (sqE x.2) : ℂ) * f x := by
  have hq (k : E4) : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos (k : E4) : 0 < photonE μ Λ (sqE k) := by
    have := hq k
    rw [photonE, sub_pos]
    gcongr
  have hms : Measurable fun x : E4 × E4 => sqE x.2 := measurable_sqE.comp measurable_snd
  have hfm : AEStronglyMeasurable f := by
    have hp : Measurable fun x : E4 × E4 => ((photonE μ Λ (sqE x.2))⁻¹ : ℂ) := by
      unfold photonE; fun_prop
    refine (hp.aestronglyMeasurable.mul hf.1).congr (.of_forall fun x => ?_)
    have : (photonE μ Λ (sqE x.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x.2).ne'
    simp only [Pi.mul_apply]
    field_simp
  let w (s : ℝ) (x : E4 × E4) : ℝ := regWeight μ Λ s * Real.exp (-s * sqE x.2)
  have hwm : Measurable (Function.uncurry w) := by
    have : Measurable fun p : ℝ × (E4 × E4) => sqE p.2.2 := hms.comp measurable_snd
    simp only [Function.uncurry_def, w, regWeight]
    fun_prop
  have hw0 {s : ℝ} (hs : 0 < s) (x : E4 × E4) : 0 ≤ w s x :=
    mul_nonneg (regWeight_mem hμ.le h.le hs).1 (Real.exp_nonneg _)
  have hw (x : E4 × E4) := photonE_eq_integral hμ h.le (hq x.2)
  have hF : Integrable (Function.uncurry fun (s : ℝ) (x : E4 × E4) => w s x • f x)
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff' (hwm.aestronglyMeasurable.smul hfm.comp_snd)).2 ⟨?_, ?_⟩
    · exact .of_forall fun x => (hw x).1.smul_const (f x)
    · refine hf.norm.congr (.of_forall fun x => ?_)
      have e : ∫ s in Ioi (0 : ℝ), ‖w s x • f x‖ = ∫ s in Ioi (0 : ℝ), w s x * ‖f x‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs => by
          simp only [norm_smul, Real.norm_of_nonneg (hw0 hs x)]
      refine Eq.trans ?_ e.symm
      rw [integral_mul_const, (hw x).2]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos x.2).le]
  have e1 (s : ℝ) : regWeight μ Λ s • ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * f x =
      ∫ x : E4 × E4, w s x • f x := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [w, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp only [e1]
  refine ⟨hF.integral_prod_left, (integral_integral_swap hF).trans ?_⟩
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e2 : ∫ s in Ioi (0 : ℝ), w s x • f x = photonE μ Λ (sqE x.2) • f x := by
    rw [integral_smul_const, (hw x).2]
  exact e2.trans (Complex.real_smul ..)

private theorem integral_split {g : ℝ → ℂ} {m : ℝ → ℝ} (c T : ℂ) (hg : IntegrableOn g (Ioi 0))
    (hm : IntegrableOn m (Ioi 0)) : ∫ s in Ioi (0 : ℝ), (c * g s - (m s : ℂ) * T) =
      c * (∫ s in Ioi (0 : ℝ), g s) - ((∫ s in Ioi (0 : ℝ), m s : ℝ) : ℂ) * T := by
  have h1 : IntegrableOn (fun s => c * g s) (Ioi 0) := hg.const_mul c
  have h2 : IntegrableOn (fun s => (m s : ℂ) * T) (Ioi 0) := hm.ofReal.mul_const T
  rw [integral_sub h1 h2, integral_const_mul, integral_mul_const, integral_complex_ofReal]

/-- **The regulated tensor** as an integral over `s`, if the integral over the loop momenta with the
regulated propagator converges absolutely. -/
theorem regTensor_eq_integral_of {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (d : ℝ) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (hI : Integrable fun x : E4 × E4 =>
      (photonE μ Λ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ) :
    regTensor μ Λ d k₁ k₃ a u ρ =
      (∫ s in Ioi (0 : ℝ), ((Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s)) : ℝ) : ℂ) *
        radTensor s k₁ k₃ a u ρ) + ((d - massShiftE μ Λ : ℝ) : ℂ) * massTensor k₁ k₃ a u ρ := by
  rcases h.eq_or_lt with rfl | hlt
  · simp [regTensor, photonE, massShiftE]
  obtain ⟨f1, f2⟩ := photon_fubini hμ hlt hI
  have m1 := integrable_massOne hμ h
  have hs : ∫ s in Ioi (0 : ℝ), regWeight μ Λ s * massOne s = -massShiftE μ Λ := by
    rw [massShiftE, neg_neg]
    rfl
  have e := integral_split ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ (massTensor k₁ k₃ a u ρ) f1 m1
  rw [f2, hs] at e
  have e' : ∫ s in Ioi (0 : ℝ), ((Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s)) : ℝ) : ℂ) *
      radTensor s k₁ k₃ a u ρ = ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
        (∫ x : E4 × E4, (photonE μ Λ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ) -
          ((-massShiftE μ Λ : ℝ) : ℂ) * massTensor k₁ k₃ a u ρ := by
    refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) e
    simp only [radTensor, chordTensor, regWeight, Complex.real_smul]
    generalize Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s)) = w
    push_cast
    ring
  rw [e', regTensor]
  push_cast
  ring

/-- **The regulated tensor** as an integral over `s`. -/
theorem regTensor_eq_integral {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (d : ℝ) (k₁ k₃ : E4)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : regTensor μ Λ d k₁ k₃ a u ρ =
      (∫ s in Ioi (0 : ℝ), ((Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s)) : ℝ) : ℂ) *
        radTensor s k₁ k₃ a u ρ) + ((d - massShiftE μ Λ : ℝ) : ℂ) * massTensor k₁ k₃ a u ρ :=
  regTensor_eq_integral_of hμ h d k₁ k₃ a u ρ
    (integrable_chordRing (fun i c d u ρ => integrable_chord (damped_photonE hμ h) i c k₁ k₃ d u ρ)
      a u ρ)

/-! ### The mass counterterm on shell -/

/-- **The relative mass shift of the electron** in terms of the counterterms renormalized on
shell. -/
theorem massShiftE_eq_shiftZero {X : WickModel.Params} {D : OrderNine.Ct}
    (h : ChainPilot.KS.Physical X) (hD : OrderNine.lower X D) :
    massShiftE (X.mγ / X.m) (X.Λ / X.m) = -(4 * Real.pi ^ 2 * QuenchedLoop.Rows.shiftZero D) := by
  have h1 := QuenchedLoop.Rows.shiftZero_photon h hD
  have he : X.e ^ 2 ≠ 0 := pow_ne_zero _ h.he
  have hπ : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have e : massShiftE (X.mγ / X.m) (X.Λ / X.m) =
      -∫ a in Ioi 0, Nested.photonWeight X a * massOne a := by
    simp only [massShiftE, Nested.photonWeight, div_pow, neg_mul]
  rw [e, neg_inj]
  refine mul_left_cancel₀ he ?_
  field_simp at h1 ⊢
  linear_combination -h1

end QED.FourLoop.LoopB

end
