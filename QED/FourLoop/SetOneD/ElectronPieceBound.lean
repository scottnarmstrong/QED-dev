/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronPieces
public import QED.FourLoop.SetOneD.ElectronRays
public import QED.FourLoop.SetOneD.ElectronExpand
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound of a piece from the majorant of its table

`pieceStatement`: measurability, continuity in `s` and the bound of `piece S s`, from a majorant of
the table `S`. The variable `y` enters the majorant as `1 / y` at most, and
`∫ u in 0..s, (s - u) / √u = 4 / 3 * s ^ (3 / 2)`.

`restStatement`: Taylor's formula for the piece of term 0.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Measurability -/

theorem evM_measurable {A : Type} [MeasurableSpace A] : ∀ (m : List ℕ) (x : ℕ → A → ℂ),
    (∀ i, Measurable (x i)) → Measurable fun a => evM m fun i => x i a
  | [], _, _ => measurable_const
  | _ :: m, x, hx => ((hx 0).pow_const _).mul (evM_measurable m (fun i => x (i + 1)) fun _ => hx _)

theorem list_sum_measurable {A B : Type} [MeasurableSpace A] (f : B → A → ℂ) : ∀ l : List B,
    (∀ b, Measurable (f b)) → Measurable fun a => (l.map fun b => f b a).sum
  | [], _ => by simp
  | b :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h b).add (list_sum_measurable f l h)

theorem list_prod_measurable {A B : Type} [MeasurableSpace A] (f : B → A → ℂ) : ∀ l : List B,
    (∀ b, Measurable (f b)) → Measurable fun a => (l.map fun b => f b a).prod
  | [], _ => by simp
  | b :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h b).mul (list_prod_measurable f l h)

theorem ev_measurable {A : Type} [MeasurableSpace A] (p : Poly) (x : ℕ → A → ℂ)
    (hx : ∀ i, Measurable (x i)) : Measurable fun a => ev p fun i => x i a :=
  list_sum_measurable (fun (m : List ℕ × ℤ) a => (m.2 : ℂ) * evM m.1 fun i => x i a) p
    fun m => (evM_measurable m.1 x hx).const_mul _

theorem dens_measurable (S : Data) (d : ℂ) :
    Measurable fun α : Fin 9 → ℝ => S.dens d α := by
  have hx (i : ℕ) : Measurable fun α : Fin 9 → ℝ => ThmR.ext α i := by
    unfold ThmR.ext
    split
    · fun_prop
    · exact measurable_const
  have he (p : Poly) : Measurable fun α : Fin 9 → ℝ => ev p (ThmR.ext α) :=
    ev_measurable p (fun i α => ThmR.ext α i) hx
  unfold Data.dens
  refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => by fun_prop) ?_
  refine list_sum_measurable (fun X (α : Fin 9 → ℝ) => S.tval X d (ThmR.ext α)) S.terms fun X => ?_
  unfold Data.tval
  refine Measurable.mul (Measurable.mul ?_ ((he _).pow_const _)) ?_
  · refine list_sum_measurable (fun (m : List ℤ × List (ℕ × ℕ)) (α : Fin 9 → ℝ) =>
      evC m.1 d * S.evA m.2 (ThmR.ext α)) X.num fun m => Measurable.const_mul ?_ _
    exact list_prod_measurable (fun (p : ℕ × ℕ) (α : Fin 9 → ℝ) =>
      (ev (S.at p.1).1 (ThmR.ext α) / ev (S.p (S.at p.1).2) (ThmR.ext α)) ^ p.2) m.2
        fun p => ((he _).div (he _)).pow_const _
  · exact (list_sum_measurable (fun (e : ℕ × ℕ) (α : Fin 9 → ℝ) =>
      ev (S.p e.1) (ThmR.ext α) / ev (S.p e.2) (ThmR.ext α)) X.ex fun e =>
        (he _).div (he _)).neg.cexp

theorem nine_measurable : Measurable fun q : ((ℝ × ℝ) × (Fin 6 → ℝ)) × ℝ => nine q.1 √q.2 := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i <;> simp [nine] <;> fun_prop

/-- The integrand of a piece is measurable in all variables. -/
theorem table_measurable (S : Data) :
    Measurable fun q : ((ℝ × ℝ) × (Fin 6 → ℝ)) × ℝ => (S.dens 4 (nine q.1 √q.2)).re :=
  Complex.measurable_re.comp ((dens_measurable S 4).comp nine_measurable)

theorem piece_measurable (S : Data) {s : ℝ} (hs : 0 < s) : Measurable (piece S s) := by
  unfold piece
  refine Measurable.div_const ?_ _
  simp only [intervalIntegral.integral_of_le hs.le]
  have h : StronglyMeasurable fun q : ((ℝ × ℝ) × (Fin 6 → ℝ)) × ℝ =>
      (s - q.2) * (S.dens 4 (nine q.1 √q.2)).re :=
    ((measurable_const.sub measurable_snd).mul (table_measurable S)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable

/-! ### The majorant -/

theorem pMaj_one {δ x : ℝ} (hx : 0 < x) : pMaj₁ δ x = logMajor δ x := by
  have h : min x x⁻¹ = Real.exp (-|Real.log x|) := by
    rcases le_total x 1 with h | h
    · rw [min_eq_left (h.trans ((one_le_inv₀ hx).mpr h)), abs_of_nonpos (Real.log_nonpos hx.le h),
        neg_neg, Real.exp_log hx]
    · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h), abs_of_nonneg (Real.log_nonneg h),
        Real.exp_neg, Real.exp_log hx]
  rw [pMaj₁, logMajor, h, ← Real.exp_mul, div_eq_inv_mul]
  congr 2
  ring

theorem pMaj_one_le {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x) : pMaj₁ δ x ≤ x⁻¹ := by
  rw [pMaj₁, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_pos.mpr hx).le (Real.exp_le_one_iff.mpr ?_)
  have := mul_nonneg hδ (abs_nonneg (Real.log x))
  linarith

theorem logMajor_nonneg {δ x : ℝ} (hx : 0 < x) : 0 ≤ logMajor δ x :=
  mul_nonneg (inv_pos.mpr hx).le (Real.rpow_nonneg (le_min hx.le (inv_pos.mpr hx).le) _)

variable {p : (ℝ × ℝ) × (Fin 6 → ℝ)}

theorem rayMajor_nonneg {δ : ℝ} (hp : p ∈ allParams 6) : 0 ≤ rayMajor 6 δ p :=
  mul_nonneg (mul_nonneg (logMajor_nonneg hp.1.1) (logMajor_nonneg hp.1.2))
    (Finset.prod_nonneg fun i _ => logMajor_nonneg (hp.2 i))

theorem nine_pos (hp : p ∈ allParams 6) {y : ℝ} (hy : 0 < y) (i : Fin 9) : 0 < nine p y i := by
  have h1 : 0 < p.1.1 := hp.1.1
  have h2 : 0 < p.1.2 := hp.1.2
  have h3 : ∀ i, 0 < p.2 i := hp.2
  fin_cases i <;> simp [nine, *]

theorem pMaj_nine {δ : ℝ} (hδ : 0 ≤ δ) (hp : p ∈ allParams 6) {y : ℝ} (hy : 0 < y) :
    pMaj δ (nine p y) ≤ rayMajor 6 δ p * y⁻¹ := by
  have e : pMaj δ (nine p y) = rayMajor 6 δ p * pMaj₁ δ y := by
    have h : pMaj δ (nine p y) = ∏ i, logMajor δ (nine p y i) :=
      Finset.prod_congr rfl fun i _ => pMaj_one (nine_pos hp hy i)
    rw [h, pMaj_one hy, rayMajor, Fin.prod_univ_six]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, nine, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pMaj_one_le hδ hy) (rayMajor_nonneg hp)

/-! ### The integral over the external momentum -/

section Bound

variable {S : Data} {K : ℝ}
  (hK : ∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj (1 / 34) α)

include hK

theorem table_le (h0 : 0 ≤ K) (hp : p ∈ allParams 6) {u : ℝ} (hu : 0 < u) :
    |(S.dens 4 (nine p √u)).re| ≤ K * rayMajor 6 (1 / 34) p * u ^ (-(1 / 2) : ℝ) := by
  have hy : 0 < √u := Real.sqrt_pos.mpr hu
  refine (Complex.abs_re_le_norm _).trans ((hK _ (nine_pos hp hy)).trans ?_)
  rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pMaj_nine (by norm_num) hp hy) h0

theorem table_integrable (h0 : 0 ≤ K) (hp : p ∈ allParams 6) (a b : ℝ) :
    IntervalIntegrable (fun u => (S.dens 4 (nine p √u)).re) volume a b := by
  have key (b : ℝ) : IntervalIntegrable (fun u => (S.dens 4 (nine p √u)).re) volume 0 b := by
    rcases le_total b 0 with hb | hb
    · refine (intervalIntegrable_const (c := (S.dens 4 (nine p √0)).re)).congr fun u hu => ?_
      rw [uIoc_of_ge hb] at hu
      simp only [Real.sqrt_eq_zero_of_nonpos hu.2, Real.sqrt_zero]
    · have h1 : IntervalIntegrable (fun u : ℝ => K * rayMajor 6 (1 / 34) p *
          u ^ (-(1 / 2) : ℝ)) volume 0 b :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
      refine h1.mono_fun ?_ ?_
      · exact ((table_measurable S).comp (measurable_const.prodMk measurable_id)
          |>.aestronglyMeasurable)
      · rw [uIoc_of_le hb]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (table_le hK h0 hp hu.1).trans (le_abs_self _)
  exact (key a).symm.trans (key b)

theorem piece_cont (h0 : 0 ≤ K) (hp : p ∈ allParams 6) :
    ContinuousOn (fun s => piece S s p) (Ioi 0) := by
  have hg := table_integrable hK h0 hp
  have hug (a b : ℝ) : IntervalIntegrable (fun u => u * (S.dens 4 (nine p √u)).re) volume a b :=
    (hg a b).continuousOn_mul continuousOn_id
  have e : (fun s => piece S s p) = fun s => (s * (∫ u in (0 : ℝ)..s, (S.dens 4 (nine p √u)).re) -
      ∫ u in (0 : ℝ)..s, u * (S.dens 4 (nine p √u)).re) / (8 * s) := by
    funext s
    rw [piece, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hg 0 s).const_mul s) (hug 0 s)]
    simp only [sub_mul]
  rw [e]
  refine ContinuousOn.div ?_ (by fun_prop) fun s (hs : 0 < s) => by positivity
  exact ((continuous_id.mul (intervalIntegral.continuous_primitive hg 0)).sub
    (intervalIntegral.continuous_primitive hug 0)).continuousOn

omit hK in
theorem moment {s : ℝ} (hs : 0 < s) :
    ∫ u in (0 : ℝ)..s, (s - u) * u ^ (-(1 / 2) : ℝ) = 4 / 3 * (s * √s) := by
  have i1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have i2 : IntervalIntegrable (fun u : ℝ => u ^ (1 / 2 : ℝ)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have e : ∫ u in (0 : ℝ)..s, (s - u) * u ^ (-(1 / 2) : ℝ) =
      ∫ u in (0 : ℝ)..s, (s * u ^ (-(1 / 2) : ℝ) - u ^ (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    have h : u ^ (1 / 2 : ℝ) = u * u ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' hu.1.le (by norm_num)]
      norm_num
    rw [h]
    ring
  have h3 : s ^ (1 / 2 + 1 : ℝ) = s * √s := by
    rw [Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [e, intervalIntegral.integral_sub (i1.const_mul s) i2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)), h3,
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
    show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

theorem piece_sqrt (h0 : 0 ≤ K) (hp : p ∈ allParams 6) {s : ℝ} (hs : 0 < s) :
    |piece S s p| ≤ K / 6 * √s * rayMajor 6 (1 / 34) p := by
  set R := rayMajor 6 (1 / 34) p with hR
  have h1 : |∫ u in (0 : ℝ)..s, (s - u) * (S.dens 4 (nine p √u)).re| ≤
      ∫ u in (0 : ℝ)..s, K * R * ((s - u) * u ^ (-(1 / 2) : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ)
      (f := fun u => (s - u) * (S.dens 4 (nine p √u)).re) hs.le
      (Filter.Eventually.of_forall fun u hu => ?_) ?_
    · have h2 : 0 ≤ s - u := sub_nonneg.mpr hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
      calc _ ≤ (s - u) * (K * R * u ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (table_le hK h0 hp hu.1) h2
        _ = _ := by ring
    · refine IntervalIntegrable.const_mul ?_ _
      exact IntervalIntegrable.continuousOn_mul (f := fun u : ℝ => u ^ (-(1 / 2) : ℝ))
        (g := fun u => s - u) (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        (by fun_prop)
  rw [intervalIntegral.integral_const_mul, moment hs] at h1
  rw [piece, abs_div, abs_of_pos (by positivity : 0 < 8 * s), div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  ring

end Bound

/-! ### A flavour of mass `M` -/

theorem heavy_mem {M : ℝ} (hM : 0 < M) (hp : p ∈ allParams 6) : heavy M p ∈ allParams 6 :=
  ⟨⟨mul_pos (by positivity) hp.1.1, mul_pos (by positivity) hp.1.2⟩, hp.2⟩

theorem heavy_integrable {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    IntegrableOn (fun p => rayMajor 6 δ (heavy M p)) (allParams 6) := by
  have h := logMajor_integrable hδ
  have hs : IntegrableOn (fun x => logMajor δ (M ^ 2 * x)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ (by positivity : 0 < M ^ 2), mul_zero]
    exact h
  have h2 : IntegrableOn (fun t : ℝ × ℝ => logMajor δ (M ^ 2 * t.1) * logMajor δ (M ^ 2 * t.2))
      quadrant := by
    rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hs hs
  have h3 : IntegrableOn (fun α : Fin 6 → ℝ => ∏ i, logMajor δ (α i)) (posT 6) := by
    rw [IntegrableOn, posT_measure]
    exact Integrable.fintype_prod (f := fun _ x => logMajor δ x) fun _ => h
  rw [IntegrableOn, allParams_measure]
  exact Integrable.mul_prod h2 h3

/-- **From a majorant of the table to the hypotheses of `Dominated`.** -/
theorem pieceStatement : PieceStatement := by
  intro S K h0 hK
  have root {s : ℝ} (hs : 0 < s) : √s ≤ (1 + s) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨fun s hs => piece_measurable S hs, fun p hp => piece_cont hK h0 hp,
    fun p hp s hs => ?_, fun M hM => ⟨heavy_integrable (by norm_num) hM, fun p hp s hs => ?_⟩⟩
  · refine (piece_sqrt hK h0 hp hs).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (root hs) (by positivity))
      (rayMajor_nonneg hp)
  · have hm := heavy_mem hM hp
    refine (piece_sqrt hK h0 hm (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (rayMajor_nonneg hm)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_div hs.le, Real.sqrt_sq hM.le, div_eq_inv_mul]
    exact mul_le_mul (le_max_right _ _) (root hs) (Real.sqrt_nonneg _)
      (zero_le_one.trans (le_max_left _ _))

/-! ### Taylor's formula -/

theorem curve_smooth (r : ℝ) (q : Fin 4 → ℝ) : ContDiff ℝ ⊤ (expCurve r q) := by
  rw [funext (expCurve_eq r q)]
  fun_prop

/-- The part of `expCurve` of second order at zero as an integral of its second derivative. -/
theorem expRest_integral (r : ℝ) (q : Fin 4 → ℝ) (s : ℝ) :
    expRest r q s = ∫ u in (0 : ℝ)..s, (s - u) * iteratedDeriv 2 (expCurve r q) u := by
  have d1 : deriv (expCurve r q) = expDiff r q := funext fun z => (expCurve_deriv r q z).deriv
  have hc : Continuous (iteratedDeriv 2 (expCurve r q)) :=
    (curve_smooth r q).continuous_iteratedDeriv 2 (by simp)
  have d2 (u : ℝ) : HasDerivAt (expDiff r q) (iteratedDeriv 2 (expCurve r q) u) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1, ← d1]
    refine DifferentiableAt.hasDerivAt ?_
    have := (curve_smooth r q).differentiable_iteratedDeriv 1 (by simp)
    rw [iteratedDeriv_one] at this
    exact this u
  have h : ∀ u ∈ uIcc 0 s, HasDerivAt (fun u => (s - u) * expDiff r q u + expCurve r q u)
      ((s - u) * iteratedDeriv 2 (expCurve r q) u) u := fun u _ => by
    refine ((((hasDerivAt_id u).const_sub s).mul (d2 u)).add (expCurve_deriv r q u)).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable
    (by fun_prop) _ _), expRest_eq, expDiff_zero, expCurve_zero]
  ring

/-- **The piece of term 0 is the rest of the word.** -/
theorem restStatement : RestStatement := by
  intro S l h p hp s hs
  have e : ∫ u in (0 : ℝ)..s, (s - u) * ((only S 0).dens 4 (nine p √u)).re =
      8 * wordRest l ![p.1.1, p.1.2] s p.2 := by
    rw [wordRest, expRest_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    have h1 := h p hp √u (Real.sqrt_pos.mpr hu.1)
    rw [Real.sq_sqrt hu.1.le] at h1
    simp only [← h1]
    ring
  rw [piece, e, mul_div_mul_left _ _ (by norm_num)]

end

end QED.FourLoop.QuenchedLoop.Electron
end
