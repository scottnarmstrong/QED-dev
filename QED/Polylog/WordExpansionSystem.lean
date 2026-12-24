/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionRays
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Graded differential systems and the expansion class

A finite graded family of functions of `X = log x` and `Y = |log y|`, whose derivatives are
combinations of members of lower weight with coefficients in the class `WexpMem M`, lies in the
class (`wexpMem_of_system`). The derivative in `Y` is needed on the line `X = 0` only. No bound on
a remainder is a hypothesis.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {M : Set ℝ} {f fX : ℝ → ℝ → ℝ}

theorem exists_poly_antideriv (q : Polynomial ℝ) :
    ∃ r : Polynomial ℝ, r.derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    exact ⟨r + r', by simp [hr, hr']⟩
  | monomial n c =>
    refine ⟨.monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]

/-- A primitive of a function that is a polynomial up to an exponentially small error is of the
same kind. -/
theorem ReparNear.of_hasDerivAt {k g : ℝ → ℝ} {q : Polynomial ℝ} (hg : ReparNear g q)
    (hk : ∀ Y, 0 ≤ Y → HasDerivAt k (g Y) Y) : ∃ p, p.derivative = q ∧ ReparNear k p := by
  obtain ⟨ε, C, hε, hC, h1⟩ := hg
  obtain ⟨r, hr'⟩ := exists_poly_antideriv q
  have hr (x : ℝ) : HasDerivAt (fun x => r.eval x) (q.eval x) x := hr' ▸ r.hasDerivAt x
  have hd (Y : ℝ) (hY : 0 ≤ Y) :
      HasDerivAt (fun Y => k Y - r.eval Y) (g Y - q.eval Y) Y := (hk Y hY).sub (hr Y)
  have hi0 : IntegrableOn (fun Y => C * exp (-ε * Y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hε) 0).const_mul C
  have hb (Y : ℝ) (hY : 0 ≤ Y) : ‖g Y - q.eval Y‖ ≤ C * exp (-ε * Y) := by
    rw [Real.norm_eq_abs, neg_mul]
    exact h1 Y hY
  have hi : IntegrableOn (fun Y => g Y - q.eval Y) (Ioi 0) := by
    refine Integrable.mono' hi0 ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun Y hY =>
      hb Y (le_of_lt hY))
    refine (measurable_deriv fun Y => k Y - r.eval Y).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY using (hd Y (le_of_lt hY)).deriv
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun Y hY => hd Y (le_of_lt hY)) hi
  set l := limUnder atTop fun Y => k Y - r.eval Y
  refine ⟨r + .C l, by simp [hr'], ε, C / ε, hε, by positivity, fun Y hY => ?_⟩
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun Z hZ => hd Z (hY.trans hZ))
    (hi.mono_set (Ioi_subset_Ioi hY)) hl
  have e : k Y - (r + .C l).eval Y = -∫ Z in Ioi Y, (g Z - q.eval Z) := by
    rw [h2, Polynomial.eval_add, Polynomial.eval_C]
    ring
  rw [e, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi0.mono_set (Ioi_subset_Ioi hY))
    ((ae_restrict_mem measurableSet_Ioi).mono fun Z hZ => hb Z (hY.trans (le_of_lt hZ)))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hε)]
  refine le_of_eq ?_
  rw [neg_mul]
  field_simp

/-- Functions of `Y` alone. -/
theorem WexpMem.of_near (h0 : 0 ∈ M) {k : ℝ → ℝ} (hc : ContinuousOn k (Ici 0))
    {p : Polynomial ℝ} (hk : ReparNear k p) : WexpMem M fun _ Y => k Y := by
  obtain ⟨ε, C, hε, hC, h1⟩ := hk
  have hm : Measurable fun Y => k (max Y 0) :=
    (hc.comp_continuous (by fun_prop) fun Y => le_max_right _ _).measurable
  have hs : WexpFam (-ε) fun _ Y => k (max Y 0) - p.eval Y := .of_poly <| by
    simpa using WexpPoly.mono (a := -ε) 0 (fun Y => k (max Y 0) - p.eval Y)
      (hm.sub p.continuous.measurable) C fun Y hY => by
        rw [max_eq_left hY, neg_mul]
        exact h1 Y hY
  refine ((WexpMem.poly_right h0 p 0 1).add (.small (neg_lt_zero.2 hε) hs)).congr
    fun X Y hY => ?_
  rw [max_eq_left hY]
  simp

/-- The restriction to the line `X = 0`. -/
theorem WexpMem.at_zero (h0 : 0 ∈ M) (hf : WexpMem M f) : WexpMem M fun _ Y => f 0 Y := by
  induction hf with
  | @ray k m hm h hh =>
    refine ((WexpMem.poly_right h0 (.X ^ k) 0 1).mul (WexpMem.of_near h0
      (k := fun Y => h (0 + m * Y))
      ?_ (hh.near 0 m).choose_spec)).congr fun X Y _ => by simp
    have : Continuous h := WexpFam.cont hh 0 le_rfl
    fun_prop
  | @small a ha s hs =>
    obtain ⟨C, hC, h2⟩ := hs.grow 1 one_pos
    refine .small ha (.of_poly ?_)
    simpa using WexpPoly.mono (a := a) 0 (fun Y => s 0 Y)
      (hs.meas.comp (measurable_const.prodMk measurable_id)) C fun Y hY => by
        simpa using h2 0 Y hY
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => exact h1.congr fun X Y hY => hfg _ _ hY

/-- **One step.** A function whose derivative in `X` is in the class, and whose derivative in `Y`
on the line `X = 0` is a polynomial up to an exponentially small error, is in the class. -/
theorem WexpMem.of_deriv (h0 : 0 ∈ M) (hX : WexpMem M fX)
    (hdX : ∀ Y, 0 ≤ Y → ∀ X, HasDerivAt (fun X => f X Y) (fX X Y) X) {g : ℝ → ℝ}
    {q : Polynomial ℝ} (hg : ReparNear g q)
    (hdY : ∀ Y, 0 ≤ Y → HasDerivAt (fun Y => f 0 Y) (g Y) Y) :
    WexpMem M f := by
  obtain ⟨G, hG, hG'⟩ := hX.prim h0
  obtain ⟨p, _, hp⟩ := hg.of_hasDerivAt hdY
  have h1 := WexpMem.of_near h0 (fun Y hY => (hdY Y hY).continuousAt.continuousWithinAt) hp
  have h2 : WexpMem M fun _ Y => G 0 Y := by
    exact WexpMem.at_zero h0 hG
  refine ((h1.add hG).sub h2).congr fun X Y hY => ?_
  have h3 (X : ℝ) : HasDerivAt (fun X => f X Y - G X Y) 0 X := by
    simpa [Pi.sub_def] using (hdX Y hY X).sub ((hG' Y hY).1 X)
  have h4 := is_const_of_deriv_eq_zero (fun X => (h3 X).differentiableAt)
    (fun X => (h3 X).deriv) X 0
  beta_reduce at h4
  linarith

/-- **Graded systems.** `wt` is the weight. The coefficients `a i j` are in the class, and the
coefficients `b i j` on the line `X = 0` are polynomials up to exponentially small errors. -/
theorem wexpMem_of_system (h0 : 0 ∈ M) {ι : Type*} (wt : ι → ℕ) (F : ι → ℝ → ℝ → ℝ)
    (J : ι → Finset ι) (hJ : ∀ i, ∀ j ∈ J i, wt j < wt i) (a : ι → ι → ℝ → ℝ → ℝ)
    (b : ι → ι → ℝ → ℝ) (ha : ∀ i, ∀ j ∈ J i, WexpMem M (a i j))
    (hb : ∀ i, ∀ j ∈ J i, ∃ q, ReparNear (b i j) q)
    (hdX : ∀ i Y, 0 ≤ Y → ∀ X,
      HasDerivAt (fun X => F i X Y) (∑ j ∈ J i, a i j X Y * F j X Y) X)
    (hdY : ∀ i Y, 0 ≤ Y →
      HasDerivAt (fun Y => F i 0 Y) (∑ j ∈ J i, b i j Y * F j 0 Y) Y) (i : ι) :
    WexpMem M (F i) := by
  induction hn : wt i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have h1 (j : ι) (hj : j ∈ J i) : WexpMem M (F j) := ih _ (hn ▸ hJ i j hj) j rfl
    have h2 (s : Finset ι) (hs : s ⊆ J i) :
        WexpMem M (fun X Y => ∑ j ∈ s, a i j X Y * F j X Y) ∧
          ∃ q, ReparNear (fun Y => ∑ j ∈ s, b i j Y * F j 0 Y) q := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using WexpMem.const h0 0, _, by simpa using ReparNear.const 0⟩
      | insert j s hj h3 =>
        obtain ⟨h4, q, h5⟩ := h3 ((Finset.subset_insert _ _).trans hs)
        have hj' := hs (Finset.mem_insert_self _ _)
        obtain ⟨p, hp⟩ := hb i j hj'
        obtain ⟨r, hr⟩ := (h1 j hj').near 0 0
        simp only [Finset.sum_insert hj]
        exact ⟨((ha i j hj').mul (h1 j hj')).add h4, _,
          (hp.mul (hr.congr' fun Y _ => by simp)).add h5⟩
    obtain ⟨h3, q, h4⟩ := h2 _ Subset.rfl
    exact WexpMem.of_deriv h0 h3 (hdX i) h4 (hdY i)

end QED.Polylog
