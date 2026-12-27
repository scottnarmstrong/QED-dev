/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ObservableRows
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A real solution of a linear system in the complex plane

`F` solves the system `E F' = M F` on open sets of the real line, with matrices of polynomials, and
one component of `F` is the restriction of a function `g` that is holomorphic on a connected open
set `H` of the complex plane. If the rows of the derivatives of this component are independent, then
`F` is the restriction of a function `Z` that solves the system at all points of `H` where `E` is
not zero (`exists_continuation`), and the component is `g` there. So the values of `F` in different
intervals of the real line are connected by paths in `H` around the zeros of `E`.

`no_pole`: a solution that is meromorphic at a regular point of the system has no pole there.
-/

@[expose] public section

open Filter Set Topology Polynomial

namespace QED.Quadrature.ObservableMod

noncomputable section

/-- The value at the complex number `z` of a polynomial in `x = z - r`. -/
def valC (r : ℤ) (z : ℂ) : ℤ[X] →+* ℂ := (aeval (z - r) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom

theorem valC_ofReal (r : ℤ) (s : ℝ) (P : ℤ[X]) : valC r s P = (valAt r s P : ℝ) := by
  change aeval ((s : ℂ) - r) P = ((aeval (s - r) P : ℝ) : ℂ)
  rw [show ((s : ℂ) - r) = algebraMap ℝ ℂ (s - r) by simp, Polynomial.aeval_algebraMap_apply]
  rfl

theorem hasDerivAt_valC (r : ℤ) (P : ℤ[X]) (z : ℂ) :
    HasDerivAt (fun z => valC r z P) (valC r z (derivative P)) z := by
  have h := (P.hasDerivAt_aeval (z - r)).comp z ((hasDerivAt_id z).sub_const (r : ℂ))
  rw [mul_one] at h
  exact h

theorem differentiable_valC (r : ℤ) (P : ℤ[X]) : Differentiable ℂ fun z => valC r z P :=
  fun z => (hasDerivAt_valC r P z).differentiableAt

/-! ### No poles at regular points -/

variable {N : ℕ}

/-- **A meromorphic solution has no pole at a regular point.** -/
theorem no_pole {a : ℂ} {B : ℂ → Fin N → Fin N → ℂ} (hB : ContinuousAt B a) {Z : ℂ → Fin N → ℂ}
    (hZ : ∀ᶠ z in 𝓝[≠] a, HasDerivAt Z (fun i => ∑ j, B z i j * Z z j) z) :
    ∀ (p : ℕ) (u : ℂ → Fin N → ℂ), AnalyticAt ℂ u a → (∀ᶠ z in 𝓝[≠] a, u z = (z - a) ^ p • Z z) →
      ∃ v : ℂ → Fin N → ℂ, AnalyticAt ℂ v a ∧ ∀ᶠ z in 𝓝[≠] a, v z = Z z
  | 0, u, hu, h => ⟨u, hu, h.mono fun z hz => by rw [hz, pow_zero, one_smul]⟩
  | p + 1, u, hu, h => by
    have h' : ∀ᶠ z in 𝓝[≠] a, ∀ᶠ w in 𝓝 z, u w = (w - a) ^ (p + 1) • Z w := by
      have := eventually_eventually_nhdsWithin.2 h
      filter_upwards [this, self_mem_nhdsWithin] with z hz hza
      rwa [isOpen_compl_singleton.nhdsWithin_eq hza] at hz
    have h1 : ∀ᶠ z in 𝓝[≠] a, ∀ i,
        (z - a) * deriv u z i = (p + 1) * u z i + (z - a) * ∑ j, B z i j * u z j := by
      filter_upwards [h', hZ] with z hz hd i
      have e := ((((hasDerivAt_id z).sub_const a).fun_pow (p + 1)).smul hd).congr_of_eventuallyEq hz
      rw [e.deriv, hz.self_of_nhds]
      simp only [id, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, mul_one]
      have e2 : ∑ j, B z i j * ((z - a) ^ (p + 1) * Z z j) =
          (z - a) ^ (p + 1) * ∑ j, B z i j * Z z j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2]
      push_cast
      ring
    have h2 : u a = 0 := by
      funext i
      have hBi (j) : ContinuousAt (fun z => B z i j) a :=
        continuousAt_pi.1 (continuousAt_pi.1 hB i) j
      have hui (j) : ContinuousAt (fun z => u z j) a := continuousAt_pi.1 hu.continuousAt j
      have hdi : ContinuousAt (fun z => deriv u z i) a := continuousAt_pi.1 hu.deriv.continuousAt i
      have c1 : ContinuousAt (fun z => (z - a) * deriv u z i) a := by fun_prop
      have c2 : ContinuousAt
          (fun z => ((p : ℂ) + 1) * u z i + (z - a) * ∑ j, B z i j * u z j) a := by
        refine (continuousAt_const.mul (hui i)).add
          ((continuousAt_id.sub continuousAt_const).mul ?_)
        exact tendsto_finsetSum _ fun j _ => (hBi j).mul (hui j)
      have e := tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.mono_left nhdsWithin_le_nhds)
        (c2.tendsto.mono_left nhdsWithin_le_nhds) (h1.mono fun z hz => hz i)
      simp only [sub_self, zero_mul, add_zero] at e
      have : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
      exact (mul_eq_zero.1 e.symm).resolve_left this
    refine no_pole hB hZ p (dslope u a) ?_ ?_
    · have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ u z :=
        hu.eventually_analyticAt.mono fun z hz => hz.differentiableAt
      obtain ⟨s, hs, hso, has⟩ := eventually_nhds_iff.1 hd
      have h3 : DifferentiableOn ℂ (dslope u a) s :=
        (Complex.differentiableOn_dslope (hso.mem_nhds has)).2
          fun z hz => (hs z hz).differentiableWithinAt
      exact h3.analyticAt (hso.mem_nhds has)
    · filter_upwards [h, self_mem_nhdsWithin] with z hz hza
      rw [dslope_of_ne _ hza, slope_def_module, h2, sub_zero, hz, pow_succ', mul_smul, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.2 hza), one_smul]

/-! ### The continuation -/

variable {E : ℤ[X]} {M : Fin N → Fin N → ℤ[X]} {i₀ : Fin N} {r : ℤ} {g : ℂ → ℂ} {F : ℝ → Fin N → ℝ}

/-- **The derivatives of the component `i₀`** in terms of the functions at real points. -/
theorem row_eq {U : Set ℝ} (hU : IsOpen U) (hE : ∀ s ∈ U, valAt r s E ≠ 0)
    (hF : ∀ s ∈ U, HasDerivAt F (fun i => ∑ j, valAt r s (M i j) / valAt r s E * F s j) s)
    {H : Set ℂ} (hH : IsOpen H) (hUH : ∀ s ∈ U, (s : ℂ) ∈ H) (hg : DifferentiableOn ℂ g H)
    (h0 : ∀ s ∈ U, (F s i₀ : ℂ) = g s) (k : ℕ) :
    ∀ s ∈ U, ((∑ j, valAt r s (rowP E M i₀ k j) * F s j : ℝ) : ℂ) =
      valC r s E ^ k * deriv^[k] g s := by
  have han (k : ℕ) : DifferentiableOn ℂ (deriv^[k] g) H :=
    ((hg.analyticOnNhd hH).iterated_deriv k).differentiableOn
  induction k with
  | zero =>
    intro s hs
    rw [pow_zero, one_mul, Function.iterate_zero_apply, ← h0 s hs]
    simp [rowP, Pi.single_apply, ite_mul]
  | succ k ih =>
    intro s hs
    have hEs := hE s hs
    have e1 : ∀ᶠ t in 𝓝 s, ((∑ j, valAt r t (rowP E M i₀ k j) / valAt r t E ^ k * F t j : ℝ) : ℂ) =
        deriv^[k] g t := by
      filter_upwards [hU.mem_nhds hs] with t ht
      have h1 := ih t ht
      have h2 : (valC r t E) ^ k ≠ 0 := by
        rw [valC_ofReal]; exact pow_ne_zero k (by exact_mod_cast hE t ht)
      rw [← mul_right_inj' h2, ← h1, valC_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hE t ht]
    have d1 : HasDerivAt (fun t => ∑ j, valAt r t (rowP E M i₀ k j) / valAt r t E ^ k * F t j)
        (∑ j, (valAt r s (E * derivative (rowP E M i₀ k j) - k * derivative E * rowP E M i₀ k j) /
          valAt r s E ^ (k + 1) * F s j + valAt r s (rowP E M i₀ k j) / valAt r s E ^ k *
            ∑ l, valAt r s (M j l) / valAt r s E * F s l)) s :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_quot r _ E k hEs).fun_mul
        (hasDerivAt_pi.1 (hF s hs) j)
    have d2 : HasDerivAt (fun t : ℝ => deriv^[k] g t) (deriv^[k + 1] g s) s := by
      rw [Function.iterate_succ_apply']
      exact ((han k).differentiableAt (hH.mem_nhds (hUH s hs))).hasDerivAt.comp_ofReal
    have e2 := (d1.ofReal_comp.congr_of_eventuallyEq
      (e1.mono fun t ht => ht.symm)).unique d2
    rw [← e2, valC_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have e3 : ∑ j, valAt r s (rowP E M i₀ k j) / valAt r s E ^ k *
        ∑ l, valAt r s (M j l) / valAt r s E * F s l =
        ∑ j, (∑ i, valAt r s (rowP E M i₀ k i) * valAt r s (M i j)) / valAt r s E ^ (k + 1) *
          F s j := by
      simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      field_simp
      try ring
    rw [Finset.sum_add_distrib, e3, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowP, map_add, map_sub, map_mul, map_sum, map_natCast]
    field_simp

/-- The matrix of the rows at a complex number. -/
def rowC (E : ℤ[X]) (M : Fin N → Fin N → ℤ[X]) (i₀ : Fin N) (r : ℤ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := (valC r z).mapMatrix (rowMat E M i₀)

/-- The numerator of the continued solution. -/
def numC (E : ℤ[X]) (M : Fin N → Fin N → ℤ[X]) (i₀ : Fin N) (r : ℤ) (g : ℂ → ℂ) (z : ℂ) :
    Fin N → ℂ := (rowC E M i₀ r z).adjugate.mulVec fun k => valC r z E ^ (k : ℕ) * deriv^[k] g z

/-- At real points the numerator is the determinant times the solution. -/
theorem numC_eq {U : Set ℝ} (hU : IsOpen U) (hE : ∀ s ∈ U, valAt r s E ≠ 0)
    (hF : ∀ s ∈ U, HasDerivAt F (fun i => ∑ j, valAt r s (M i j) / valAt r s E * F s j) s)
    {H : Set ℂ} (hH : IsOpen H) (hUH : ∀ s ∈ U, (s : ℂ) ∈ H) (hg : DifferentiableOn ℂ g H)
    (h0 : ∀ s ∈ U, (F s i₀ : ℂ) = g s) {s : ℝ} (hs : s ∈ U) :
    numC E M i₀ r g s = fun i => valC r s (rowMat E M i₀).det * F s i := by
  have h1 : (fun k : Fin N => valC r s E ^ (k : ℕ) * deriv^[k] g s) =
      (rowC E M i₀ r s).mulVec fun i => (F s i : ℂ) := by
    funext k
    rw [← row_eq hU hE hF hH hUH hg h0 k s hs]
    simp only [Matrix.mulVec, dotProduct, rowC, RingHom.mapMatrix_apply, Matrix.map_apply, rowMat,
      Matrix.of_apply, valC_ofReal]
    push_cast; rfl
  rw [numC, h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, rowC, ← RingHom.map_det,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem differentiableOn_numC {H : Set ℂ} (hH : IsOpen H) (hg : DifferentiableOn ℂ g H) :
    DifferentiableOn ℂ (numC E M i₀ r g) H := by
  have hadj (i k : Fin N) :
      (fun z => (rowC E M i₀ r z).adjugate i k) =
        fun z => valC r z ((rowMat E M i₀).adjugate i k) := by
    funext z
    rw [rowC, ← RingHom.map_adjugate]; rfl
  refine differentiableOn_pi.2 fun i => ?_
  simp only [numC, Matrix.mulVec, dotProduct]
  refine DifferentiableOn.fun_sum fun k _ => ?_
  rw [show (fun z => (rowC E M i₀ r z).adjugate i k * (valC r z E ^ (k : ℕ) * deriv^[k] g z)) =
    fun z => valC r z ((rowMat E M i₀).adjugate i k) * (valC r z E ^ (k : ℕ) * deriv^[k] g z) from
      funext fun z => by rw [← congrFun (hadj i k) z]]
  exact (differentiable_valC r _).differentiableOn.mul
    (((differentiable_valC r E).differentiableOn.pow _).mul
      ((hg.analyticOnNhd hH).iterated_deriv k).differentiableOn)

/-- **The continuation of a solution.** -/
theorem exists_continuation {H : Set ℂ} (hH : IsOpen H) (hc : IsPreconnected H)
    (hg : DifferentiableOn ℂ g H) {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    (hUH : ∀ s ∈ U, (s : ℂ) ∈ H) (hE : ∀ s ∈ U, valAt r s E ≠ 0)
    (hF : ∀ s ∈ U, HasDerivAt F (fun i => ∑ j, valAt r s (M i j) / valAt r s E * F s j) s)
    (h0 : ∀ s ∈ U, (F s i₀ : ℂ) = g s) (hdet : (rowMat E M i₀).det ≠ 0) :
    ∃ Z : ℂ → Fin N → ℂ, (∀ s ∈ U, ∀ i, Z s i = F s i) ∧ (∀ z ∈ H, valC r z E ≠ 0 →
      HasDerivAt Z (fun i => ∑ j, valC r z (M i j) / valC r z E * Z z j) z ∧ Z z i₀ = g z) ∧
        ∀ a ∈ H, MeromorphicAt Z a := by
  set d : ℂ → ℂ := fun z => valC r z (rowMat E M i₀).det with hd
  set u := numC E M i₀ r g with hu
  have hda : AnalyticOnNhd ℂ d univ :=
    (differentiable_valC r _).differentiableOn.analyticOnNhd isOpen_univ
  have hua : AnalyticOnNhd ℂ u H := (differentiableOn_numC hH hg).analyticOnNhd hH
  -- the determinant has isolated zeros
  have hdz : ∀ a, ∀ᶠ z in 𝓝[≠] a, d z ≠ 0 := by
    intro a
    rcases (hda a (mem_univ a)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h1 := hda.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ a) h
      obtain ⟨s, -, hs⟩ := exists_valAt_ne r hdet isOpen_univ univ_nonempty
      have h2 : d s = 0 := h1 (mem_univ (s : ℂ))
      rw [hd] at h2
      simp only [valC_ofReal] at h2
      exact hs (by exact_mod_cast h2)
    · exact h
  -- the system for the numerator, first at real points and then everywhere
  have hsys : ∀ i, ∀ z ∈ H, valC r z E * (d z * deriv u z i) - valC r z E * (deriv d z * u z i) -
      d z * ∑ j, valC r z (M i j) * u z j = 0 := by
    intro i
    have hv (P : ℤ[X]) : AnalyticOnNhd ℂ (fun z => valC r z P) H :=
      (differentiable_valC r _).differentiableOn.analyticOnNhd hH
    have hui (j : Fin N) : AnalyticOnNhd ℂ (fun z => u z j) H := fun z hz =>
      (analyticAt_pi_iff.1 (hua z hz)) j
    have han : AnalyticOnNhd ℂ (fun z => valC r z E * (d z * deriv u z i) -
        valC r z E * (deriv d z * u z i) - d z * ∑ j, valC r z (M i j) * u z j) H := by
      refine (((hv E).mul ((hv _).mul fun z hz => (analyticAt_pi_iff.1 (hua.deriv z hz)) i)).sub
        ((hv E).mul ((hda.mono (subset_univ H)).deriv.mul (hui i)))).sub ((hv _).mul ?_)
      exact Finset.analyticOnNhd_fun_sum _ fun j _ => (hv _).mul (hui j)
    obtain ⟨s, hs⟩ := hne
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero hc (hUH s hs) ?_
    have key : ∀ t ∈ U, valC r t E * (d t * deriv u t i) - valC r t E * (deriv d t * u t i) -
        d t * ∑ j, valC r t (M i j) * u t j = 0 := by
      intro t ht
      have e1 : ∀ᶠ x : ℝ in 𝓝 t, u x i = d x * F x i := by
        filter_upwards [hU.mem_nhds ht] with x hx
        rw [hu, numC_eq hU hE hF hH hUH hg h0 hx]
      have d1 : HasDerivAt (fun x : ℝ => u x i) (deriv u t i) t :=
        (hasDerivAt_pi.1 ((hua t (hUH t ht)).differentiableAt.hasDerivAt) i).comp_ofReal
      have d2 : HasDerivAt (fun x : ℝ => d x * F x i) (deriv d t * F t i +
          d t * ((∑ j, valAt r t (M i j) / valAt r t E * F t j : ℝ) : ℂ)) t :=
        ((hda t (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal).mul
          ((hasDerivAt_pi.1 (hF t ht) i).ofReal_comp)
      rw [(d1.congr_of_eventuallyEq (e1.mono fun x hx => hx.symm)).unique d2]
      have e2 : ∀ j, u t j = d t * F t j := fun j => by
        rw [hu, numC_eq hU hE hF hH hUH hg h0 ht]
      have hEt : (valAt r t E : ℂ) ≠ 0 := by exact_mod_cast hE t ht
      simp only [e2, valC_ofReal]
      push_cast
      have e3 : ∑ j, (valAt r t (M i j) : ℂ) * (d t * F t j) =
          d t * ((valAt r t E : ℂ) * ∑ j, (valAt r t (M i j) : ℂ) / valAt r t E * F t j) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      rw [e3]
      ring
    have hfr : ∃ᶠ x : ℝ in 𝓝[≠] s, x ∈ U :=
      Eventually.frequently (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs))
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] s) (𝓝[≠] (s : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => by simpa using hx⟩
    exact ht.frequently (hfr.mono fun x hx => key x hx)
  -- the component `i₀`
  have hcomp : ∀ z ∈ H, u z i₀ - d z * g z = 0 := by
    have han : AnalyticOnNhd ℂ (fun z => u z i₀ - d z * g z) H := fun z hz =>
      ((analyticAt_pi_iff.1 (hua z hz)) i₀).sub
        ((hda z (mem_univ z)).mul (hg.analyticOnNhd hH z hz))
    obtain ⟨s, hs⟩ := hne
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero hc (hUH s hs) ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] s) (𝓝[≠] (s : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => by simpa using hx⟩
    have hfr : ∃ᶠ x : ℝ in 𝓝[≠] s, x ∈ U :=
      Eventually.frequently (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs))
    refine ht.frequently (hfr.mono fun x hx => ?_)
    rw [hu, numC_eq hU hE hF hH hUH hg h0 hx]
    simp only
    rw [h0 x hx, sub_self]
  -- the quotient solves the system outside the zeros of the determinant
  set Q : ℂ → Fin N → ℂ := fun z => (d z)⁻¹ • u z with hQ
  have hQd : ∀ z ∈ H, valC r z E ≠ 0 → d z ≠ 0 →
      HasDerivAt Q (fun i => ∑ j, valC r z (M i j) / valC r z E * Q z j) z := by
    intro z hz hEz hdz
    have h1 := ((hda z (mem_univ _)).differentiableAt.hasDerivAt.fun_inv hdz).smul
      (hua z hz).differentiableAt.hasDerivAt
    refine h1.congr_deriv ?_
    funext i
    have h2 := hsys i z hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hQ]
    have e3 : ∑ j, valC r z (M i j) / valC r z E * ((d z)⁻¹ * u z j) =
        (valC r z E)⁻¹ * (d z)⁻¹ * ∑ j, valC r z (M i j) * u z j := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e3]
    field_simp
    linear_combination h2
  -- the extension to the zeros of the determinant
  have hext : ∀ a ∈ H, valC r a E ≠ 0 →
      ∃ v : ℂ → Fin N → ℂ, AnalyticAt ℂ v a ∧ ∀ᶠ z in 𝓝[≠] a, v z = Q z := by
    intro a ha hEa
    have hB : ContinuousAt (fun z => fun i j => valC r z (M i j) / valC r z E) a :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
        (differentiable_valC r _ a).continuousAt.div (differentiable_valC r _ a).continuousAt hEa
    have hEn : ∀ᶠ z in 𝓝 a, valC r z E ≠ 0 :=
      (differentiable_valC r E a).continuousAt.eventually_ne hEa
    have hQe : ∀ᶠ z in 𝓝[≠] a,
        HasDerivAt Q (fun i => ∑ j, valC r z (M i j) / valC r z E * Q z j) z := by
      filter_upwards [hdz a, mem_nhdsWithin_of_mem_nhds (hH.mem_nhds ha),
        mem_nhdsWithin_of_mem_nhds hEn] with z h1 h2 h3 using hQd z h2 h3 h1
    have hdn : ¬ ∀ᶠ z in 𝓝 a, d z = 0 := fun h => by
      obtain ⟨z, h1, h2⟩ := ((hdz a).and (mem_nhdsWithin_of_mem_nhds h)).exists
      exact h1 h2
    obtain ⟨p, w, hw, hwa, hwe⟩ :=
      (hda a (mem_univ a)).exists_eventuallyEq_pow_smul_nonzero_iff.2 hdn
    refine no_pole hB hQe p (fun z => (w z)⁻¹ • u z) ((hw.inv hwa).smul (hua a ha)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwe, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hw.continuousAt.eventually_ne hwa)] with z h1 h2 h3
    have h4 : (z - a) ^ p ≠ 0 := pow_ne_zero p (sub_ne_zero.2 h2)
    rw [hQ]
    simp only
    rw [h1, smul_smul, smul_eq_mul, mul_inv, mul_inv_cancel_left₀ h4]
  classical
  let Z : ℂ → Fin N → ℂ := fun z =>
    if h : z ∈ H ∧ valC r z E ≠ 0 then (hext z h.1 h.2).choose z else 0
  -- near each regular point the function is the analytic extension
  have hZ : ∀ a (ha : a ∈ H) (hEa : valC r a E ≠ 0), Z =ᶠ[𝓝 a] (hext a ha hEa).choose := by
    intro a ha hEa
    set v := (hext a ha hEa).choose with hv
    obtain ⟨hva, hvQ⟩ : AnalyticAt ℂ v a ∧ ∀ᶠ z in 𝓝[≠] a, v z = Q z :=
      (hext a ha hEa).choose_spec
    have h1 : ∀ᶠ z in 𝓝[≠] a, Z z = v z := by
      have h' := eventually_eventually_nhdsWithin.2 hvQ
      filter_upwards [h', self_mem_nhdsWithin, hdz a, hvQ,
        mem_nhdsWithin_of_mem_nhds (hH.mem_nhds ha),
        mem_nhdsWithin_of_mem_nhds ((differentiable_valC r E a).continuousAt.eventually_ne hEa)]
        with z _ _ h4 h5 h6 h7
      have e : Z z = (hext z h6 h7).choose z := dite_eq_left ⟨h6, h7⟩
      obtain ⟨hza, hzQ⟩ := (hext z h6 h7).choose_spec
      have hQc : ContinuousAt Q z := (hQd z h6 h7 h4).continuousAt
      rw [e, h5]
      exact tendsto_nhds_unique_of_eventuallyEq
        (hza.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hQc.tendsto.mono_left nhdsWithin_le_nhds) hzQ
    have h2 : Z a = v a := dite_eq_left ⟨ha, hEa⟩
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with z hz
    rcases eq_or_ne z a with rfl | h
    · exact h2
    · exact hz h
  refine ⟨Z, fun s hs i => ?_, fun a ha hEa => ⟨?_, ?_⟩, fun a ha => ?_⟩
  · have hEs : valC r s E ≠ 0 := by rw [valC_ofReal]; exact_mod_cast hE s hs
    have hsH := hUH s hs
    obtain ⟨hva, hvQ⟩ := (hext s hsH hEs).choose_spec
    have hc : ContinuousAt (fun x : ℝ => Z x i) s :=
      ((continuousAt_pi.1 (hva.continuousAt.congr (hZ s hsH hEs).symm) i).comp
        (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt)
    have hFc : ContinuousAt (fun x : ℝ => (F x i : ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_pi.1 (hF s hs) i).continuousAt
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] s) (𝓝[≠] (s : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => by simpa using hx⟩
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hc.tendsto.mono_left nhdsWithin_le_nhds) (hFc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (hZ s hsH hEs)), ht.eventually hvQ,
      ht.eventually (hdz s), mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs)] with x h1 h2 h3 h4
    rw [h1, h2, hQ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hu, numC_eq hU hE hF hH hUH hg h0 h4]
    exact inv_mul_cancel_left₀ h3 _
  · obtain ⟨hva, hvQ⟩ := (hext a ha hEa).choose_spec
    set v := (hext a ha hEa).choose with hv
    refine ((hva.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hZ a ha hEa)).congr_deriv ?_
    rw [show Z a = v a from (hZ a ha hEa).self_of_nhds]
    have hvi (j) : ContinuousAt (fun z => v z j) a := continuousAt_pi.1 hva.continuousAt j
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
      (hva.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (g := fun z => fun i => ∑ j, valC r z (M i j) / valC r z E * v z j)
      (Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_pi.2 fun i =>
        tendsto_finsetSum _ fun j _ => ((differentiable_valC r _ a).continuousAt.div
          (differentiable_valC r _ a).continuousAt hEa).mul (hvi j))) nhdsWithin_le_nhds) ?_
    have h' := eventually_eventually_nhdsWithin.2 hvQ
    filter_upwards [h', self_mem_nhdsWithin, hdz a, hvQ,
        mem_nhdsWithin_of_mem_nhds (hH.mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds ((differentiable_valC r E a).continuousAt.eventually_ne hEa)]
      with z h2 h3 h4 h5 h6 h7
    rw [isOpen_compl_singleton.nhdsWithin_eq h3] at h2
    rw [h5]
    exact ((hQd z h6 h7 h4).congr_of_eventuallyEq h2).deriv
  · obtain ⟨hva, hvQ⟩ := (hext a ha hEa).choose_spec
    rw [(hZ a ha hEa).self_of_nhds]
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
      ((continuousAt_pi.1 hva.continuousAt i₀).tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.continuousOn.continuousAt (hH.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hvQ, hdz a, mem_nhdsWithin_of_mem_nhds (hH.mem_nhds ha)] with z h1 h2 h3
    rw [h1, hQ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_zero.1 (hcomp z h3), inv_mul_cancel_left₀ h2]
  · have hEz : ∀ᶠ z in 𝓝[≠] a, valC r z E ≠ 0 := by
      have hEa : AnalyticOnNhd ℂ (fun z => valC r z E) univ :=
        (differentiable_valC r _).differentiableOn.analyticOnNhd isOpen_univ
      rcases (hEa a (mem_univ a)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        have h1 := hEa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (mem_univ a) h
        obtain ⟨s, hs⟩ := hne
        have h2 : valC r (s : ℂ) E = 0 := h1 (mem_univ (s : ℂ))
        rw [valC_ofReal] at h2
        exact hE s hs (by exact_mod_cast h2)
      · exact h
    have hQm : MeromorphicAt Q a :=
      (hda a (mem_univ a)).meromorphicAt.inv.smul (hua a ha).meromorphicAt
    refine hQm.congr ?_
    filter_upwards [hEz, hdz a, mem_nhdsWithin_of_mem_nhds (hH.mem_nhds ha)] with z h1 h2 h3
    obtain ⟨hva, hvQ⟩ := (hext z h3 h1).choose_spec
    rw [(hZ z h3 h1).self_of_nhds]
    exact (tendsto_nhds_unique_of_eventuallyEq
      (hva.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hQd z h3 h1 h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hvQ).symm

end

end QED.Quadrature.ObservableMod
end
