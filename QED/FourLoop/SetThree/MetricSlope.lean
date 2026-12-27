/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LowIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Derivatives of open lines in the external energy

`Slope a F M M'`: the matrix function `F` of a real variable has the value `M` and the derivative
`M'` at `a`, entrywise.

The external momentum is `(-z / m) (1, 0, 0, 0)` in units of the mass, near `z = -m`:
* `slope_propU`: the derivative of the propagator is the propagator with one insertion of `γ⁰`,
  times `-1/m`;
* `slope_openTwo`, `slope_openOne`: the same for an open line under two photons and one photon.

So the derivative of a self-energy graph is `-1/m` times the sum of the vertex graphs with the
external photon on each electron line.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.Dirac QED.Algebra.DiracTrace
open QED.ChainProof.RepsIntBB
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree

/-- `F` has the value `M` and the derivative `M'` at `a`, entrywise. -/
def Slope (a : ℝ) (F : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (M M' : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  F a = M ∧ ∀ i j, HasDerivAt (fun t => F t i j) (M' i j) a

namespace Slope

variable {a : ℝ} {F G : ℝ → Matrix (Fin 4) (Fin 4) ℂ} {M M' N N' : Matrix (Fin 4) (Fin 4) ℂ}

theorem const (a : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Slope a (fun _ => M) M 0 :=
  ⟨rfl, fun _ _ => hasDerivAt_const _ _⟩

theorem mul (h : Slope a F M M') (h' : Slope a G N N') :
    Slope a (fun t => F t * G t) (M * N) (M' * N + M * N') := by
  refine ⟨congrArg₂ (· * ·) h.1 h'.1, fun i j => ?_⟩
  have e : (M' * N + M * N') i j = ∑ l, (M' i l * G a l j + F a i l * N' l j) := by
    rw [h.1, h'.1]
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (h.2 i l).mul (h'.2 l j)

theorem add (h : Slope a F M M') (h' : Slope a G N N') :
    Slope a (fun t => F t + G t) (M + N) (M' + N') :=
  ⟨congrArg₂ (· + ·) h.1 h'.1, fun i j => (h.2 i j).add (h'.2 i j)⟩

theorem smul (z : ℂ) (h : Slope a F M M') : Slope a (fun t => z • F t) (z • M) (z • M') :=
  ⟨congrArg (z • ·) h.1, fun i j => (h.2 i j).const_mul z⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {M M' : ι → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ r, Slope a (F r) (M r) (M' r)) :
    Slope a (fun t => ∑ r ∈ s, F r t) (∑ r ∈ s, M r) (∑ r ∈ s, M' r) := by
  refine ⟨Finset.sum_congr rfl fun r _ => (h r).1, fun i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun r _ => (h r).2 i j

theorem congr (h : Slope a F M M') (hG : G =ᶠ[𝓝 a] F) : Slope a G M M' :=
  ⟨hG.self_of_nhds.trans h.1, fun i j =>
    (h.2 i j).congr_of_eventuallyEq (hG.mono fun t ht => by simp only [ht])⟩

theorem trace (h : Slope a F M M') (N : Matrix (Fin 4) (Fin 4) ℂ) :
    HasDerivAt (fun t => (N * F t).trace) (N * M').trace a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h.2 j i).const_mul _

end Slope

/-! ### The propagator -/

theorem slashV_rest : slashV sdUnitRestMomentum = -gamma 0 := by
  simp [slashV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

private theorem slashV_add (κ κ' : Fin 4 → ℂ) : slashV (κ + κ') = slashV κ + slashV κ' := by
  simp only [slashV, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]

private theorem slashV_smul (z : ℂ) (κ : Fin 4 → ℂ) : slashV (z • κ) = z • slashV κ :=
  slashC_smul z κ

/-- The external momentum in units of the mass, for the eigenvalue `z` of the slashed momentum. -/
noncomputable def shellU (m z : ℝ) : Fin 4 → ℂ := (-(z : ℂ) / m) • sdUnitRestMomentum

theorem shellU_neg {m : ℝ} (hm : m ≠ 0) : shellU m (-m) = sdUnitRestMomentum := by
  have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  simp [shellU, this]

private theorem continuous_shellU (m : ℝ) (κ : Fin 4 → ℂ) :
    Continuous fun z => shellU m z + κ := by
  unfold shellU
  fun_prop

private theorem continuous_dotV : Continuous fun κ : Fin 4 → ℂ => dotV κ κ := by
  unfold dotV
  fun_prop

private theorem continuous_slashV (i j : Fin 4) : Continuous fun κ : Fin 4 → ℂ => slashV κ i j := by
  simp only [slashV, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem eventually_den {m : ℝ} (hm : m ≠ 0) {κ : Fin 4 → ℂ}
    (h : dotV (sdUnitRestMomentum + κ) (sdUnitRestMomentum + κ) + 1 ≠ 0) :
    ∀ᶠ z in 𝓝 (-m), dotV (shellU m z + κ) (shellU m z + κ) + 1 ≠ 0 := by
  have hc : Continuous fun z => dotV (shellU m z + κ) (shellU m z + κ) + 1 :=
    (continuous_dotV.comp (continuous_shellU m κ)).add continuous_const
  exact hc.continuousAt.eventually_ne (by rwa [shellU_neg hm])

/-- **The derivative of the propagator** in the external energy. -/
theorem slope_propU {m : ℝ} (hm : m ≠ 0) {κ : Fin 4 → ℂ}
    (h : dotV (sdUnitRestMomentum + κ) (sdUnitRestMomentum + κ) + 1 ≠ 0) :
    Slope (-m) (fun z => propU (shellU m z + κ)) (propU (sdUnitRestMomentum + κ))
      ((-(m : ℂ)⁻¹) • (propU (sdUnitRestMomentum + κ) * gamma 0 *
        propU (sdUnitRestMomentum + κ))) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  set P := propU (sdUnitRestMomentum + κ) with hP
  refine ⟨by simp only [shellU_neg hm, hP], fun i j => ?_⟩
  -- the difference of two propagators
  have key : ∀ᶠ z in 𝓝 (-m), propU (shellU m z + κ) =
      P + (-((z : ℂ) + m) / m) • (propU (shellU m z + κ) * gamma 0 * P) := by
    filter_upwards [eventually_den hm h] with z hz
    have h1 := propU_mul hz
    have h2 : (slashV (sdUnitRestMomentum + κ) + 1) * P = 1 := mul_eq_one_comm.1 (propU_mul h)
    have h3 : slashV (shellU m z + κ) + 1 = slashV (sdUnitRestMomentum + κ) + 1 +
        (((z : ℂ) + m) / m) • gamma 0 := by
      rw [slashV_add, slashV_add, shellU, slashV_smul, slashV_rest]
      have : (((z : ℂ) + m) / m) = z / m + 1 := by field_simp
      rw [this, neg_div]
      module
    set Q := propU (shellU m z + κ)
    have h4 : Q * (slashV (sdUnitRestMomentum + κ) + 1) =
        1 - (((z : ℂ) + m) / m) • (Q * gamma 0) := by
      have h5 := h1
      rw [h3, mul_add Q (slashV (sdUnitRestMomentum + κ) + 1), mul_smul_comm] at h5
      exact eq_sub_of_add_eq h5
    calc Q = Q * (slashV (sdUnitRestMomentum + κ) + 1) * P := by rw [mul_assoc, h2, mul_one]
      _ = _ := by
        rw [h4, sub_mul, one_mul, smul_mul_assoc, neg_div, neg_smul, sub_eq_add_neg]
  -- the propagator is continuous
  have hc (i j : Fin 4) : ContinuousAt (fun z => propU (shellU m z + κ) i j) (-m) := by
    simp only [propU, sdUnitNumerator, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    refine ContinuousAt.mul (ContinuousAt.inv₀ ?_ ?_) ?_
    · exact ((continuous_dotV.comp (continuous_shellU m κ)).add continuous_const).continuousAt
    · rwa [shellU_neg hm]
    · exact (continuous_const.sub
        ((continuous_slashV i j).comp (continuous_shellU m κ))).continuousAt
  have hg : ContinuousAt (fun z => (-(m : ℂ)⁻¹) * (propU (shellU m z + κ) * gamma 0 * P) i j)
      (-m) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact continuousAt_const.mul (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun l' _ =>
      ((hc i l').mul continuousAt_const).mul continuousAt_const)
  rw [hasDerivAt_iff_tendsto_slope]
  have hv : (-(m : ℂ)⁻¹) * (propU (shellU m (-m) + κ) * gamma 0 * P) i j =
      ((-(m : ℂ)⁻¹) • (P * gamma 0 * P)) i j := by
    rw [shellU_neg hm, Matrix.smul_apply, smul_eq_mul]
  rw [ContinuousAt, hv] at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
  have hzm : (z : ℂ) + m ≠ 0 := by
    have h1 : z + m ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
    exact_mod_cast h1
  have e := congrFun (congrFun hz i) j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
  have e0 : propU (shellU m (-m) + κ) i j = P i j := by rw [shellU_neg hm]
  rw [slope_def_module, e0]
  have e1 : propU (shellU m z + κ) i j - P i j =
      (-((z : ℂ) + m) / m) * (propU (shellU m z + κ) * gamma 0 * P) i j := by
    linear_combination e
  rw [e1, real_smul, sub_neg_eq_add]
  push_cast
  field_simp

/-! ### Open lines -/

theorem slope_openOne {a : ℝ} {F : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {M M' : Matrix (Fin 4) (Fin 4) ℂ} (h : Slope a F M M') :
    Slope a (fun t => openOne (F t)) (openOne M) (openOne M') := by
  have key := Slope.sum Finset.univ fun r : Fin 4 =>
    (((Slope.const a (gamma r)).mul h).mul (Slope.const a (gamma r))).smul (sdTraceMetricSign r)
  simpa only [openOne, zero_mul, zero_add, mul_zero, add_zero] using key

/-- The derivative of an open line under two photons, if the derivative on each line is a multiple
`z` of an insertion `Y`. -/
theorem slope_openTwo {a : ℝ} (s : Fin 2) {F : Fin 3 → ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {M Y : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {z : ℂ} (h : ∀ i, Slope a (F i) (M i) (z • Y i)) :
    Slope a (fun t => openTwo s fun i => F i t) (openTwo s M)
      (z • ∑ j, openTwo s fun i => if i = j then Y i else M i) := by
  have key := Slope.sum Finset.univ fun r : Fin 2 → Fin 4 =>
    ((((((Slope.const a (gamma (r (seCtOrd2 s 3)))).mul (h 2)).mul
      (Slope.const a (gamma (r (seCtOrd2 s 2))))).mul (h 1)).mul
        (Slope.const a (gamma (r (seCtOrd2 s 1))))).mul (h 0)).mul
          (Slope.const a (gamma (r (seCtOrd2 s 0)))) |>.smul (∏ c, sdTraceMetricSign (r c))
  refine cast (congrArg (Slope a (fun t => openTwo s fun i => F i t) (openTwo s M)) ?_) key
  simp only [openTwo]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum, smul_comm z]
  congr 1
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero,
    zero_add, add_zero, mul_smul_comm, smul_mul_assoc, add_mul, smul_add]
  abel

end QED.FourLoop.SetThree

end
