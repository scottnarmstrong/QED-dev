/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronPieceBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The piece of a table with any number of parameters

A table with `N` parameters of lines and the variable `y` is 8 times a second derivative in
`s = y ^ 2`. Its piece `Fan.piece` is the function without its terms of order zero and one, divided
by `s`.

* `Fan.piece_measurable`: measurability in the parameters.
* `Fan.piece_slope`: from a majorant of the table, the piece is differentiable in `s`, and the piece
  and `s` times its derivative are at most `√s` times an integrable function of the parameters.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)
open scoped Topology
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

namespace Fan

variable {N : ℕ}

/-- The variables of a table: `N` parameters and `y`. -/
def point (α : Fin N → ℝ) (y : ℝ) : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) α y

/-- **The piece of a table** with `N` parameters of lines. -/
def piece (S : Data) (s : ℝ) (α : Fin N → ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..s, (s - u) * (S.dens 4 (point α √u)).re) / (8 * s)

/-! ### Measurability -/

theorem dens_measurable (S : Data) (d : ℂ) (n : ℕ) :
    Measurable fun α : Fin n → ℝ => S.dens d α := by
  have hx (i : ℕ) : Measurable fun α : Fin n → ℝ => ThmR.ext α i := by
    unfold ThmR.ext
    split
    · fun_prop
    · exact measurable_const
  have he (p : Poly) : Measurable fun α : Fin n → ℝ => ev p (ThmR.ext α) :=
    ev_measurable p (fun i α => ThmR.ext α i) hx
  unfold Data.dens
  refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => by fun_prop) ?_
  refine list_sum_measurable (fun X (α : Fin n → ℝ) => S.tval X d (ThmR.ext α)) S.terms fun X => ?_
  unfold Data.tval
  refine Measurable.mul (Measurable.mul ?_ ((he _).pow_const _)) ?_
  · refine list_sum_measurable (fun (m : List ℤ × List (ℕ × ℕ)) (α : Fin n → ℝ) =>
      evC m.1 d * S.evA m.2 (ThmR.ext α)) X.num fun m => Measurable.const_mul ?_ _
    exact list_prod_measurable (fun (p : ℕ × ℕ) (α : Fin n → ℝ) =>
      (ev (S.at p.1).1 (ThmR.ext α) / ev (S.p (S.at p.1).2) (ThmR.ext α)) ^ p.2) m.2
        fun p => ((he _).div (he _)).pow_const _
  · exact (list_sum_measurable (fun (e : ℕ × ℕ) (α : Fin n → ℝ) =>
      ev (S.p e.1) (ThmR.ext α) / ev (S.p e.2) (ThmR.ext α)) X.ex fun e =>
        (he _).div (he _)).neg.cexp

theorem point_measurable : Measurable fun q : (Fin N → ℝ) × ℝ => point q.1 √q.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [point, Fin.snoc_last]
    fun_prop
  · simp only [point, Fin.snoc_castSucc]
    fun_prop

theorem table_measurable (S : Data) :
    Measurable fun q : (Fin N → ℝ) × ℝ => (S.dens 4 (point q.1 √q.2)).re :=
  Complex.measurable_re.comp ((dens_measurable S 4 _).comp point_measurable)

theorem piece_measurable (S : Data) {s : ℝ} (hs : 0 < s) :
    Measurable (piece S s : (Fin N → ℝ) → ℝ) := by
  unfold piece
  refine Measurable.div_const ?_ _
  simp only [intervalIntegral.integral_of_le hs.le]
  have h : StronglyMeasurable fun q : (Fin N → ℝ) × ℝ =>
      (s - q.2) * (S.dens 4 (point q.1 √q.2)).re :=
    ((measurable_const.sub measurable_snd).mul (table_measurable S)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable

/-! ### The bound -/

/-- The majorant in all parameters. -/
def major (δ : ℝ) (α : Fin N → ℝ) : ℝ := ∏ i, logMajor δ (α i)

theorem major_nonneg {δ : ℝ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) : 0 ≤ major δ α :=
  Finset.prod_nonneg fun i _ => logMajor_nonneg (hα i)

theorem point_pos {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {y : ℝ} (hy : 0 < y) (i : Fin (N + 1)) :
    0 < point α y i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [point, Fin.snoc_last] using hy
  · simpa only [point, Fin.snoc_castSucc] using hα i

theorem pMaj_point {δ : ℝ} (hδ : 0 ≤ δ) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {y : ℝ}
    (hy : 0 < y) : pMaj δ (point α y) ≤ major δ α * y⁻¹ := by
  rw [pMaj, Fin.prod_univ_castSucc]
  simp only [point, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Finset.prod_congr rfl fun i _ => pMaj_one (hα i)]
  exact mul_le_mul_of_nonneg_left (pMaj_one_le hδ hy) (major_nonneg hα)

/-- The derivative of the part of second order of Taylor's formula. No continuity of `g` is needed,
only a bound near `s`. -/
theorem taylor_hasDerivAt {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) {s B : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 s) (hB : ∀ u ∈ U, |g u| ≤ B) :
    HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, (x - u) * g u) (∫ u in (0 : ℝ)..s, g u) s := by
  have hug (x a b : ℝ) : IntervalIntegrable (fun u => (x - u) * g u) volume a b :=
    (hg a b).continuousOn_mul (f := g) (g := fun u => x - u) (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have key (x : ℝ) : (∫ u in (0 : ℝ)..x, (x - u) * g u) - (∫ u in (0 : ℝ)..s, (s - u) * g u) -
      (x - s) * ∫ u in (0 : ℝ)..s, g u = ∫ u in s..x, (x - u) * g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hug x 0 s) (hug x s x),
      ← intervalIntegral.integral_const_mul]
    have e : ∫ u in (0 : ℝ)..s, (x - u) * g u = (∫ u in (0 : ℝ)..s, (s - u) * g u) +
        ∫ u in (0 : ℝ)..s, (x - s) * g u := by
      rw [← intervalIntegral.integral_add (hug s 0 s) ((hg 0 s).const_mul _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    rw [e]
    ring
  have hO : (fun x => (∫ u in (0 : ℝ)..x, (x - u) * g u) - (∫ u in (0 : ℝ)..s, (s - u) * g u) -
      (x - s) * ∫ u in (0 : ℝ)..s, g u) =O[𝓝 s] fun x => ‖x - s‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [Metric.ball_mem_nhds s hε] with x hx
    rw [key, norm_pow, norm_norm, Real.norm_eq_abs (x - s)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |x - s| * B)
      fun u hu => ?_).trans (le_of_eq (by ring))
    have h1 : |u - s| ≤ |x - s| := by
      rcases mem_uIoc.1 hu with h | h
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have h2 : |x - u| ≤ |x - s| := by
      rcases mem_uIoc.1 hu with h | h
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul h2 (hB u (hball ?_)) (abs_nonneg _) (abs_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    exact h1.trans_lt hx
  have h := (hO.hasFDerivAt one_lt_two).hasDerivAt
  have h' := (h.add (((hasDerivAt_id s).sub_const s).mul_const (∫ u in (0 : ℝ)..s, g u))).add_const
    (∫ u in (0 : ℝ)..s, (s - u) * g u)
  refine (h'.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [id_eq, Pi.add_apply]
  ring

section Bound

variable {S : Data} {K δ : ℝ}
  (hK : ∀ α : Fin (N + 1) → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj δ α)
  {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)

include hK hα

theorem table_le (h0 : 0 ≤ K) (hδ : 0 ≤ δ) {u : ℝ} (hu : 0 < u) :
    |(S.dens 4 (point α √u)).re| ≤ K * major δ α * u ^ (-(1 / 2) : ℝ) := by
  have hy : 0 < √u := Real.sqrt_pos.mpr hu
  refine (Complex.abs_re_le_norm _).trans ((hK _ (point_pos hα hy)).trans ?_)
  rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pMaj_point hδ hα hy) h0

theorem table_integrable (h0 : 0 ≤ K) (hδ : 0 ≤ δ) (a b : ℝ) :
    IntervalIntegrable (fun u => (S.dens 4 (point α √u)).re) volume a b := by
  have key (b : ℝ) : IntervalIntegrable (fun u => (S.dens 4 (point α √u)).re) volume 0 b := by
    rcases le_total b 0 with hb | hb
    · refine (intervalIntegrable_const (c := (S.dens 4 (point α √0)).re)).congr fun u hu => ?_
      rw [uIoc_of_ge hb] at hu
      simp only [Real.sqrt_eq_zero_of_nonpos hu.2, Real.sqrt_zero]
    · have h1 : IntervalIntegrable (fun u : ℝ => K * major δ α * u ^ (-(1 / 2) : ℝ))
          volume 0 b :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
      refine h1.mono_fun ?_ ?_
      · exact ((table_measurable S).comp (measurable_const.prodMk measurable_id)
          |>.aestronglyMeasurable)
      · rw [uIoc_of_le hb]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (table_le hK hα h0 hδ hu.1).trans (le_abs_self _)
  exact (key a).symm.trans (key b)

/-- The integral of the table up to `s`. -/
theorem table_primitive (h0 : 0 ≤ K) (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) :
    |∫ u in (0 : ℝ)..s, (S.dens 4 (point α √u)).re| ≤ 2 * (K * major δ α * √s) := by
  have h1 : |∫ u in (0 : ℝ)..s, (S.dens 4 (point α √u)).re| ≤
      ∫ u in (0 : ℝ)..s, K * major δ α * u ^ (-(1 / 2) : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ)
      (f := fun u => (S.dens 4 (point α √u)).re) hs.le
      (Filter.Eventually.of_forall fun u hu => table_le hK hα h0 hδ hu.1) ?_
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h1
  refine h1.trans (le_of_eq ?_)
  ring

theorem piece_sqrt (h0 : 0 ≤ K) (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) :
    |piece S s α| ≤ K / 6 * √s * major δ α := by
  set R := major δ α with hR
  have h1 : |∫ u in (0 : ℝ)..s, (s - u) * (S.dens 4 (point α √u)).re| ≤
      ∫ u in (0 : ℝ)..s, K * R * ((s - u) * u ^ (-(1 / 2) : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ)
      (f := fun u => (s - u) * (S.dens 4 (point α √u)).re) hs.le
      (Filter.Eventually.of_forall fun u hu => ?_) ?_
    · have h2 : 0 ≤ s - u := sub_nonneg.mpr hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
      calc _ ≤ (s - u) * (K * R * u ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (table_le hK hα h0 hδ hu.1) h2
        _ = _ := by ring
    · refine IntervalIntegrable.const_mul ?_ _
      exact IntervalIntegrable.continuousOn_mul (f := fun u : ℝ => u ^ (-(1 / 2) : ℝ))
        (g := fun u => s - u) (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        (by fun_prop)
  rw [intervalIntegral.integral_const_mul, moment hs] at h1
  rw [piece, abs_div, abs_of_pos (by positivity : 0 < 8 * s), div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **The derivative of a piece in `s`.** -/
theorem piece_hasDerivAt (h0 : 0 ≤ K) (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => piece S s α)
      ((∫ u in (0 : ℝ)..s, (S.dens 4 (point α √u)).re) / (8 * s) - piece S s α / s) s := by
  have hg := table_integrable hK hα h0 hδ
  have hb : ∀ u ∈ Ioi (s / 2), |(S.dens 4 (point α √u)).re| ≤
      K * major δ α * (s / 2) ^ (-(1 / 2) : ℝ) := fun u (hu : s / 2 < u) => by
    refine (table_le hK hα h0 hδ ((half_pos hs).trans hu)).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0 (major_nonneg hα)))
    exact Real.rpow_le_rpow_of_nonpos (half_pos hs) hu.le (by norm_num)
  have h := (taylor_hasDerivAt hg (Ioi_mem_nhds (half_lt_self hs)) hb).div
    ((hasDerivAt_id s).const_mul 8) (by simpa using hs.ne')
  refine h.congr_deriv ?_
  have hs' := hs.ne'
  simp only [piece, id_eq]
  field_simp

/-- **The bound of a piece and of its derivative**: both grow at most like `√s`. -/
theorem piece_slope (h0 : 0 ≤ K) (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun s => piece S s α) s ∧ |piece S s α| ≤ √s * (K * major δ α) ∧
      |s * deriv (fun s => piece S s α) s| ≤ √s * (K * major δ α) := by
  have hd := piece_hasDerivAt hK hα h0 hδ hs
  have h1 := piece_sqrt hK hα h0 hδ hs
  have h2 := table_primitive hK hα h0 hδ hs
  have h3 : 0 ≤ √s * (K * major δ α) :=
    mul_nonneg (Real.sqrt_nonneg s) (mul_nonneg h0 (major_nonneg hα))
  refine ⟨hd.differentiableAt, h1.trans (by linarith), ?_⟩
  have e : s * deriv (fun s => piece S s α) s =
      (∫ u in (0 : ℝ)..s, (S.dens 4 (point α √u)).re) / 8 - piece S s α := by
    have hs' := hs.ne'
    rw [hd.deriv]
    field_simp
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

end Bound

theorem major_integrable {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (major δ : (Fin N → ℝ) → ℝ) (posT N) := by
  rw [IntegrableOn, posT_measure]
  exact Integrable.fintype_prod (f := fun _ x => logMajor δ x) fun _ => logMajor_integrable hδ

end Fan

end

end QED.FourLoop.QuenchedLoop.Electron
