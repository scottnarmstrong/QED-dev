/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.Num.StartMassLimit
import all QED.FourLoop.SetOneD.ElectronMassTwo
import all QED.FourLoop.SetOneD.ElectronMassTwoProof
import all QED.FourLoop.SetOneD.Num.StartShiftBound
import QED.ChainProof.SetECrossDeduce
import QED.ChainProof.SetELowY2
import QED.DimReg.DilValOne
import QED.DimReg.OneLoopQuadratic
import QED.FourLoop.SetOneD.CopyMass
import QED.FourLoop.SetOneD.ElectronRays
import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The subtraction of the inner loops against the two-loop mass constant

The function `rhoInt` of `InnerWeight.lean` satisfies `ShiftMatch`: together with the subtractions
of one photon and the constant `shiftTwoInt` it has the same limit behaviour for `d → 4` as the
two-loop mass constant. No closed form of `rhoInt` or `shiftTwoInt` is used.

In the dimension `d < 4` the difference is the integral of the two dominated tables of the mass
counterterm (`tables_value`), up to the factor `-1 / 64`. This integral converges to its value at
`d = 4`, which is `64 * shiftTwoInt` (`tables_limit`).

* `shiftMatch_rhoInt`: `ShiftMatch rhoInt`;
* `factorLimit_rhoInt`: the expansion of the last factor.
-/

public section

open MeasureTheory Set Real Filter Topology
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock
open QED.ChainProof.SetECrossMaj QED.ChainProof.SetEThree
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)
open QED.FourLoop.QuenchedLoop.Electron QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop.Num

open QED.FourLoop.QuenchedLoop.Num.Inner
open QED.FourLoop.QuenchedLoop.Copies (restShiftTwo_eq)

variable {d a b : ℝ}

/-! ### The tables near four dimensions -/

/-- The integral of a table over the electrons. -/
private noncomputable def tab (S : ThmR.Data) (q : ℕ) (d : ℂ) (a b : ℝ) : ℂ :=
  ∫ y in orth (Fin q), S.dens d (Fin.append ![a, b] y)

private theorem tab_near (S : ThmR.Data) {q : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (h36 : 1 / 36 ≤ δ) (h : ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 4 → ∀ α : Fin (2 + q) → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * pMaj δ α) (ha : 0 < a) (hb : 0 < b) :
    (∀ d : ℂ, ‖d - 4‖ ≤ 1 / 4 →
      IntegrableOn (fun y : Fin q → ℝ => S.dens d (Fin.append ![a, b] y)) (orth (Fin q)) ∧
      ‖tab S q d a b‖ ≤ (K * ∫ y in orth (Fin q), pMaj δ y) *
        (logMajor (1 / 36) a * logMajor (1 / 36) b)) ∧
    ContinuousAt (fun d : ℂ => tab S q d a b) 4 := by
  have hi : IntegrableOn (pMaj (n := q) δ) (orth (Fin q)) := by
    rw [show orth (Fin q) = {α | ∀ i, 0 < α i} from Set.ext fun _ => mem_orth]
    exact SetEPC.integrableOn_pMaj hδ
  have hb' (d : ℂ) (hd : ‖d - 4‖ ≤ 1 / 4) : ∀ᵐ y ∂volume.restrict (orth (Fin q)),
      ‖S.dens d (Fin.append ![a, b] y)‖ ≤ K * (pMaj₁ δ a * pMaj₁ δ b) * pMaj δ y := by
    refine (ae_restrict_iff' measurableSet_orth).2 (.of_forall fun y hy => ?_)
    refine (h d hd _ (append_pos ha hb hy)).trans (le_of_eq ?_)
    simp only [pMaj, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hm (d : ℂ) : Measurable fun y : Fin q → ℝ => S.dens d (Fin.append ![a, b] y) := by
    refine (measurable_dens S d).comp (measurable_pi_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact measurable_pi_apply j
  have hg := hi.const_mul (K * (pMaj₁ δ a * pMaj₁ δ b))
  refine ⟨fun d hd => ⟨hg.mono' (hm d).aestronglyMeasurable (hb' d hd),
    (norm_integral_le_of_norm_le hg (hb' d hd)).trans ?_⟩, ?_⟩
  · rw [integral_const_mul]
    have h0 : 0 ≤ ∫ y in orth (Fin q), pMaj δ y :=
      setIntegral_nonneg measurableSet_orth fun y hy => SetEPC.pMaj_nonneg (mem_orth.1 hy)
    have p0 {x : ℝ} (hx : 0 < x) : 0 ≤ pMaj₁ δ x := by
      unfold pMaj₁
      positivity
    rw [← pMaj₁_eq _ ha, ← pMaj₁_eq _ hb]
    calc K * (pMaj₁ δ a * pMaj₁ δ b) * ∫ y in orth (Fin q), pMaj δ y
        = K * (∫ y in orth (Fin q), pMaj δ y) * (pMaj₁ δ a * pMaj₁ δ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (pMaj₁_mono h36 ha) (pMaj₁_mono h36 hb)
          (p0 hb) ((p0 ha).trans (pMaj₁_mono h36 ha))) (mul_nonneg hK h0)
  · have hd : ∀ᶠ d : ℂ in 𝓝 4, ‖d - 4‖ ≤ 1 / 4 := by
      filter_upwards [Metric.closedBall_mem_nhds (4 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)]
        with d hd
      simpa [dist_eq_norm] using hd
    exact continuousAt_of_dominated (.of_forall fun d => (hm d).aestronglyMeasurable)
      (hd.mono hb') hg (.of_forall fun y => continuousAt_dens S _)

/-- The sum of the two tables in the dimension `d`. -/
private noncomputable def tabs (d : ℂ) (t : ℝ × ℝ) : ℂ :=
  tab ThmR.Y2a.data 3 d t.1 t.2 + tab ThmR.Y2b.data 2 d t.1 t.2

private theorem tab_measurable (S : ThmR.Data) (q : ℕ) (d : ℂ) :
    Measurable fun t : ℝ × ℝ => tab S q d t.1 t.2 := by
  have h : Measurable fun p : (ℝ × ℝ) × (Fin q → ℝ) =>
      S.dens d (Fin.append ![p.1.1, p.1.2] p.2) := by
    refine (measurable_dens S d).comp (Measurable.of_eval fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      fin_cases j
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- The tables near `d = 4`: a majorant uniform in `d`, and the limit. -/
private theorem tabs_near : ∃ g : ℝ × ℝ → ℝ, IntegrableOn g quadrant ∧ ∀ t ∈ quadrant,
    (∀ d : ℂ, ‖d - 4‖ ≤ 1 / 4 →
      IntegrableOn (fun y : Fin 3 → ℝ => ThmR.Y2a.data.dens d (Fin.append ![t.1, t.2] y))
        (orth (Fin 3)) ∧ ‖tabs d t‖ ≤ g t) ∧ ContinuousAt (fun d : ℂ => tabs d t) 4 := by
  obtain ⟨K, hK, h⟩ := ThmR.Y2a.dominated
  obtain ⟨L, hL, k⟩ := ThmR.Y2b.dominated
  have hi := logMajor_integrable (δ := 1 / 36) (by norm_num)
  have hg : IntegrableOn (fun t : ℝ × ℝ => logMajor (1 / 36) t.1 * logMajor (1 / 36) t.2)
      quadrant := by
    rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hi hi
  refine ⟨_, hg.const_mul (K * (∫ y in orth (Fin 3), pMaj (1 / 14) y) +
    L * ∫ y in orth (Fin 2), pMaj (1 / 36) y), fun t ht => ?_⟩
  obtain ⟨A, A'⟩ := tab_near ThmR.Y2a.data (q := 3) (by norm_num) hK (by norm_num) h ht.1 ht.2
  obtain ⟨B, B'⟩ := tab_near ThmR.Y2b.data (q := 2) (by norm_num) hL le_rfl k ht.1 ht.2
  refine ⟨fun d hd => ⟨(A d hd).1, ?_⟩, A'.add B'⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (A d hd).2 (B d hd).2)

private theorem near_dims (hd : d ∈ Dims) : ‖(d : ℂ) - 4‖ ≤ 1 / 4 := by
  rw [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hd.1, hd.2.1]

private theorem tabs_integrable {z : ℂ} (hz : ‖z - 4‖ ≤ 1 / 4) :
    IntegrableOn (tabs z) quadrant := by
  obtain ⟨g, hg, h⟩ := tabs_near
  refine hg.mono' ((tab_measurable _ 3 z).add (tab_measurable _ 2 z)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
  exact ((h t ht).1 z hz).2

/-- **The limit of the integral of the tables** is `64 * shiftTwoInt`. -/
private theorem tables_limit : Tendsto (fun d : ℝ => ∫ t in quadrant, tabs d t) toFour
    (𝓝 (64 * (shiftTwoInt : ℂ))) := by
  have hd : Tendsto (fun d : ℝ => (d : ℂ)) toFour (𝓝 4) := by
    have := (Complex.continuous_ofReal.tendsto 4).mono_left (nhdsWithin_le_nhds (s := Dims))
    rw [Complex.ofReal_ofNat] at this
    exact this
  have h4 : ∫ t in quadrant, tabs 4 t = 64 * (shiftTwoInt : ℂ) := by
    have i : IntegrableOn (tabs 4) quadrant := tabs_integrable (by norm_num)
    have hq : volume.restrict quadrant =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
      rw [quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have i' : Integrable (fun t => tabs 4 t.swap) (volume.restrict quadrant) := by
      rw [IntegrableOn, hq] at i
      rw [hq]
      exact i.swap
    have e' : ∫ t in quadrant, tabs 4 t.swap = ∫ t in quadrant, tabs 4 t := by
      rw [hq]
      exact integral_prod_swap (tabs 4)
    have e : (shiftTwoInt : ℂ) = ∫ t in quadrant, (tabs 4 t + tabs 4 t.swap) / 128 := by
      rw [shiftTwoInt, ← integral_complex_ofReal]
      refine setIntegral_congr_fun quadrant_measurable fun t ht => ?_
      rw [restShiftTwo_eq, massTwoStatement t.1 t.2 ht.1 ht.2]
      rfl
    rw [e, integral_div, integral_add i i', e']
    ring
  rw [← h4]
  obtain ⟨g, hg, h⟩ := tabs_near
  refine tendsto_integral_filter_of_dominated_convergence g (.of_forall fun d =>
    ((tab_measurable _ 3 d).add (tab_measurable _ 2 d)).aestronglyMeasurable) ?_ hg ?_
  · filter_upwards [toFour_dims] with d hd
    filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    exact ((h t ht).1 d (near_dims hd)).2
  · filter_upwards [ae_restrict_mem quadrant_measurable] with t ht
    exact (h t ht).2.tendsto.comp hd

/-! ### The value of the tables below four dimensions -/

/-- Two photon parameters as a pair. -/
private theorem integral_quadrant {f : ℝ × ℝ → ℂ} (h : IntegrableOn f quadrant) :
    IntegrableOn (fun x : Fin 2 → ℝ => f (x 0, x 1)) (orth (Fin 2)) ∧
      ∫ x in orth (Fin 2), f (x 0, x 1) = ∫ t in quadrant, f t := by
  have e : MeasurableEquiv.finTwoArrow ⁻¹' quadrant = orth (Fin 2) := by
    ext x
    simp [quadrant, mem_orth, Fin.forall_fin_two]
  have m := volume_preserving_finTwoArrow ℝ
  have h1 := (m.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding).2 h
  have h2 := m.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding f quadrant
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- The integral of a free photon line with the exponential. -/
private noncomputable def free (d : ℝ) : ℝ := Real.Gamma (2 - d / 2)

private theorem free_int (h4 : d < 4) :
    IntegrableOn (expSh d) (Ioi 0) ∧ ∫ x in Ioi 0, expSh d x = free d := by
  have i := Real.GammaIntegral_convergent (s := 2 - d / 2) (by linarith)
  have e := Real.Gamma_eq_integral (s := 2 - d / 2) (by linarith)
  have h : (fun x : ℝ => exp (-x) * x ^ (2 - d / 2 - 1)) = expSh d := by
    funext x
    rw [expSh, shFix, mul_comm]
    congr 2
    ring
  rw [h] at i e
  exact ⟨i, by rw [free, e]⟩

private theorem free_val (hd : d < 4) :
    HasVal (fun a : Fin 1 → ℝ => (expSh d (a 0) : ℂ)) (free d) := by
  obtain ⟨i, e⟩ := free_int hd
  have m := volume_preserving_funUnique (Fin 1) ℝ
  have hs : MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 = orth (Fin 1) := by
    ext x
    simp [mem_orth]
  have h1 := (m.integrableOn_comp_preimage
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).2
      (i.ofReal (𝕜 := ℂ))
  have h2 := m.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun x => (expSh d x : ℂ)) (Ioi 0)
  rw [hs] at h1 h2
  have h4 : ∫ x in Ioi 0, (expSh d x : ℂ) = free d := by rw [integral_complex_ofReal, e]
  have h3 := HasVal.of_integrableOn (g := fun a : Fin 1 → ℝ => (expSh d (a 0) : ℂ)) h1
  exact (h2.trans h4) ▸ h3

private theorem val_pair {f g : ℝ → ℂ} {v w : ℂ} (hf : HasVal (fun a : Fin 1 → ℝ => f (a 0)) v)
    (hg : HasVal (fun a : Fin 1 → ℝ => g (a 0)) w) :
    HasVal (fun a : Fin 2 → ℝ => f (a 0) * g (a 1)) (v * w) :=
  hf.mul_split (finSumFinEquiv (m := 1) (n := 1)) hg

/-- The integral of the weights of crossed and of nested photons. -/
private noncomputable def marks (d : ℝ) (t : ℝ × ℝ) : ℝ :=
  exp (-(t.1 + t.2)) * (∫ x in posT 3, crossedMark d t.1 t.2 x) +
    exp (-(t.1 + t.2)) * ringTotal d t.1 t.2

private theorem marks_integrable (hd : d ∈ Dims) : IntegrableOn (marks d) quadrant :=
  (crossed_photons (by linarith [hd.1]) hd.2.1).add
    (nested_photons (by linarith [hd.1]) hd.2.1)

/-- **The tables in the photon parameters**, below four dimensions. -/
private theorem tabs_eq (hd : d ∈ Dims) (ha : 0 < a) (hb : 0 < b) : tabs d (a, b) =
    -4 * ctS₂ d a b + (4 * (ctS₁' d a * ctS₁ d b) +
      ((8 * (d - 2) / d - 8 * d / (d - 2)) * (expSh d a * ctS₁ d b) +
        (-(64 * (d - 1) / d ^ 2)) * (expSh d a * expSh d b))) + 4 * marks d (a, b) := by
  have h2 : 2 < d := by linarith [hd.1]
  have h0 : 0 < d := by linarith
  obtain ⟨g, -, h⟩ := tabs_near
  have iA := ((h (a, b) ⟨ha, hb⟩).1 d (near_dims hd)).1
  have vA := valA_below h2 ha hb iA
  have vB := valB_below h2 ha hb
  rw [setIntegral_congr_fun measurableSet_orth fun x hx =>
    letterA_three (d := d) ha hb (by rwa [orth_eq] at hx), integral_complex_ofReal,
    integral_const_mul] at vA
  rw [letterB_three h2 hd.2.1 ha hb] at vB
  rw [tabs, tab, tab, vA, vB, ctS₂, ctS₁_eq h0 hb, ctS₁'_eq ha, marks, ← orth_eq 3, ringTotal]
  push_cast
  ring

/-- **The integral of the tables below four dimensions.** -/
private theorem tables_value (hd : d ∈ Dims) : ∫ t in quadrant, tabs d t =
    -4 * massTwoBare d + (4 * (massOneValue' d * massOneValue d) +
      ((8 * (d - 2) / d - 8 * d / (d - 2)) * (free d * massOneValue d) +
        (-(64 * (d - 1) / d ^ 2)) * (free d * free d))) +
      4 * ((∫ t in quadrant, marks d t : ℝ) : ℂ) := by
  have hi := irr_of_dims hd
  have h : 10 / 3 < d := by linarith [hd.1]
  have m := hasVal_ctS₁ hi h
  have s := hasVal_ctS₁' hi h
  have f := free_val hd.2.1
  obtain ⟨i, e⟩ := integral_quadrant (tabs_integrable (near_dims hd))
  obtain ⟨j, k⟩ := integral_quadrant (f := fun t => (marks d t : ℂ)) (marks_integrable hd).ofReal
  have t := HasVal.of_integrableOn j
  rw [k, integral_complex_ofReal] at t
  have sm := val_pair (f := ctS₁' d) (g := ctS₁ d) s m
  have fm := val_pair (f := fun x => (expSh d x : ℂ)) (g := ctS₁ d) f m
  have ff := val_pair (f := fun x => (expSh d x : ℂ)) (g := fun x => (expSh d x : ℂ)) f f
  have v := (((hasVal_ctS₂ hi h).const_mul (-4)).add ((sm.const_mul 4).add
    ((fm.const_mul (8 * (d - 2) / d - 8 * d / (d - 2) : ℂ)).add
      (ff.const_mul (-(64 * (d - 1) / d ^ 2) : ℂ))))).add (t.const_mul 4)
  rw [← e]
  refine (HasVal.of_integrableOn i).unique (v.congr fun x hx => ?_)
  have hx := mem_orth.1 hx
  rw [tabs_eq hd (hx 0) (hx 1)]

/-! ### The function `rhoInt` -/

private theorem free_pair (h4 : d < 4) :
    IntegrableOn (fun t : ℝ × ℝ => expSh d t.1 * expSh d t.2) quadrant ∧
      ∫ t in quadrant, expSh d t.1 * expSh d t.2 = free d * free d := by
  obtain ⟨i, e⟩ := free_int h4
  constructor
  · rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod i i
  · rw [quadrant, Measure.volume_eq_prod, setIntegral_prod_mul, e]

private theorem markTotal_photons (hd : d ∈ Dims) :
    ∫ t in quadrant, exp (-(t.1 + t.2)) * markTotal d t.1 t.2 = (∫ t in quadrant, marks d t) -
      64 * (d - 1) ^ 2 / (d ^ 2 * (d - 2) ^ 2) * (free d * free d) := by
  obtain ⟨i, e⟩ := free_pair hd.2.1
  rw [← e, ← integral_const_mul, ← integral_sub (marks_integrable hd) (i.const_mul _)]
  refine setIntegral_congr_fun quadrant_measurable fun t ht => ?_
  simp only [markTotal_eq (by linarith [hd.1]) hd.2.1 ht.1 ht.2, marks, expSh, shFix, neg_add,
    exp_add]
  ring

private theorem free_gamma (hd : d ∈ Dims) : (4 - d) * free d = 2 * loopGamma d := by
  have h := Real.Gamma_add_one (s := 2 - d / 2) (by linarith [hd.2.1])
  rw [loopGamma, show 3 - d / 2 = 2 - d / 2 + 1 by ring, h, free]
  ring

/-- **The integral of the tables is the difference of the two sides**, below four dimensions. -/
private theorem match_eq (hd : d ∈ Dims) :
    ((rhoInt d - shiftAt d * shiftRat d + shiftTwoInt : ℝ) : ℂ) -
      massTwoValue d / (loopGamma d : ℂ) ^ 2 =
        shiftTwoInt - (∫ t in quadrant, tabs d t) / (64 * (loopGamma d : ℂ) ^ 2) := by
  have hG : (loopGamma d : ℂ) ≠ 0 := by
    rw [loopGamma]
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [hd.2.1])).ne'
  have c {x : ℝ} (h : x ≠ 0) : (x : ℂ) ≠ 0 := by exact_mod_cast h
  have h0 : (d : ℂ) ≠ 0 := c (by linarith [hd.1])
  have h2 : (d - 2 : ℂ) ≠ 0 := by exact_mod_cast c (x := d - 2) (by linarith [hd.1])
  have h3 : (d - 3 : ℂ) ≠ 0 := by exact_mod_cast c (x := d - 3) (by linarith [hd.1])
  have h4 : (4 - d : ℂ) ≠ 0 := by exact_mod_cast c (x := 4 - d) (by linarith [hd.2.1])
  have m : massOneValue d =
      -4 * loopGamma d * (-(d - 1) / (2 * (4 - d) * (d - 3)) : ℂ) := by
    have e := massOne_eq hd
    rw [shiftAt_sub (by linarith [hd.1]) hd.2.1] at e
    push_cast at e
    rw [← e]
    field_simp
  have f : (free d : ℂ) = 2 * loopGamma d / (4 - d) := by
    rw [eq_div_iff h4, mul_comm]
    exact_mod_cast free_gamma hd
  rw [tables_value hd, rhoInt, markTotal_photons hd, massTwoValue, shiftAt, shiftRat]
  push_cast
  rw [f, m]
  field_simp
  ring

/-- **The subtraction terms match the two-loop mass constant.** -/
theorem shiftMatch_rhoInt : ShiftMatch rhoInt := by
  have hG : Tendsto (fun d : ℝ => (loopGamma d : ℂ)) toFour (𝓝 1) := by
    have h : ContinuousAt (fun d : ℝ => Real.Gamma (3 - d / 2)) 4 := by
      refine ContinuousAt.comp (g := Real.Gamma) (f := fun d : ℝ => 3 - d / 2)
        (Real.differentiableAt_Gamma fun m => ?_).continuousAt (by fun_prop)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Dims)))
    rw [show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one, Complex.ofReal_one] at h'
    exact h'
  have h := (tables_limit.div ((hG.pow 2).const_mul 64) (by norm_num)).const_sub (shiftTwoInt : ℂ)
  rw [one_pow, mul_one, mul_div_cancel_left₀ _ (by norm_num : (64 : ℂ) ≠ 0), sub_self] at h
  refine h.congr' ?_
  filter_upwards [toFour_dims] with d hd
  exact (match_eq hd).symm

/-- **The expansion of the last factor of the subtraction**, with the finite part
`shiftFinite`. -/
theorem factorLimit_rhoInt : FactorLimit rhoInt (9 / 8) (45 / 32) shiftFinite :=
  factorLimit_of_match shiftMatch_rhoInt

end QED.FourLoop.QuenchedLoop.Num

end
