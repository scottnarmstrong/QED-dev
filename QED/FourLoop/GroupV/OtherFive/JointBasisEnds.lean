/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointBasisRates
public import QED.FourLoop.GroupV.OtherFive.JointGrowth

/-!
# Powers sufficient for the direct row in the generated order

At zero only the 85 nonconvergent entries require a decay test. At
infinity use the actual exponent of each nonconstant entry. The
integer powers permit arbitrary fixed powers of the logarithm.
-/

open Filter Topology Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- Greatest integer strictly below the available decay exponent. -/
def farPower (i : Fin 857) : ℤ := (OtherFive.fnRate i - 1) / 16

/-- For each nonconstant entry there is a gap of at least 14 sixteenths. -/
theorem gap : ∀ i : Fin 857, OtherFive.fnCst i = false →
    OtherFive.fnRate i - 16 * farPower i ∈ ([14, 15] : List ℤ) := by
  decide +kernel

/-- Only one nonconstant function requires an inverse power with this test. -/
theorem inverse_place : ∀ i : Fin 857, farPower i < 0 ↔ i = 3 := by decide +kernel

/-- The exceptional function and its precise bound in this convention. -/
theorem inverse_name : pathName 3 = 700004 ∧ farPower 3 = -1 ∧ OtherFive.fnRate 3 = -1 := by
  decide +kernel

/-- Number of nonconstant weights with each permitted power of the variable. -/
def numberAt (a : ℤ) : ℕ :=
  ((List.finRange 857).filter fun i : Fin 857 => !OtherFive.fnCst i && farPower i == a).length

/-- These powers apply to the row in the original 857 coordinates. -/
theorem numbers :
    numberAt (-1) = 1 ∧ numberAt 0 = 440 ∧ numberAt 1 = 352 ∧ numberAt 2 = 58 := by
  decide +kernel

/-- Number of weights subject to the left-end decay test. -/
theorem number_edge :
    ((List.range 857).filter fun i => !OtherFive.fnConv i).length = 85 := by decide +kernel

variable {w : ℝ → Fin 857 → ℝ} {u : Fin 857 → ℚ}

/-- At positive arguments the pairing can be read on either list of functions. -/
theorem pair_eq {t : ℝ} (ht : 0 < t) : pairing w model.value t = pairing w G t :=
  sum_congr rfl fun i _ => congrArg (w t i * ·) (value_pos i ht)

/-- It suffices to identify the weights of the convergent functions and
prove decay of any order strictly greater than one sixteenth on the others. -/
theorem start_limit
    (off : ∀ i : Fin 857, OtherFive.fnConv i = false → u i = 0)
    (on : ∀ i : Fin 857, OtherFive.fnConv i = true →
      Tendsto (fun t => w t i) (𝓝[>] 0) (𝓝 (u i : ℝ)))
    (edge : ∀ i : Fin 857, OtherFive.fnConv i = false →
      ∃ a, 1 / 16 < a ∧ Growth (𝓝[>] 0) (fun t => w t i) a) :
    Tendsto (pairing w G) (𝓝[>] 0) (𝓝 (∑ i, (u i : ℝ) * G 0 i)) := by
  have hv : ∑ i, (u i : ℝ) * model.value 0 i = ∑ i, (u i : ℝ) * G 0 i := by
    refine sum_congr rfl fun i _ => ?_
    cases hc : OtherFive.fnConv i with
    | false => simp only [off i hc, Rat.cast_zero, zero_mul]
    | true => rw [value_zero i hc]; rfl
  rw [← hv]
  refine (pairing_zero (w := w) (sizesAtZero (G := model.value) zero) off ?_ on).congr' ?_
  · intro i
    change Tendsto (fun t : ℝ => w t i * t ^ ((p i : ℝ) / 16)) _ _
    cases hc : OtherFive.fnConv i with
    | true => exact (Growth.bounded (on i hc)).zero (by norm_num [p, hc])
    | false =>
      obtain ⟨a, ha, h⟩ := edge i hc
      exact h.zero (by norm_num [p, hc]; linarith)
  · exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun _ ht => pair_eq ht

/-- The six constants need finite limiting weights. Every other function
has a checked rate, leaving enough margin for logarithms. -/
theorem finish_limit
    (on : ∀ i : Fin 857, OtherFive.fnCst i = true →
      Tendsto (fun t => w t i) atTop (𝓝 (u i : ℝ)))
    (rate : ∀ i : Fin 857, OtherFive.fnCst i = false →
      Growth atTop (fun t => w t i) (farPower i)) :
    Tendsto (pairing w G) atTop (𝓝 (∑ i, (u i : ℝ) * constant i)) := by
  refine (pairing_far (w := w) (u := u) (sizesAtInfinity (G := model.value) infinity)
    ?_ ?_).congr' ?_
  · intro i
    change Tendsto (fun t : ℝ => w t i * t ^ (-((q i : ℝ) / 16))) _ _
    cases hc : OtherFive.fnCst i with
    | true => exact (Growth.bounded (on i hc)).far (by norm_num [q, hc])
    | false =>
      apply (rate i hc).far
      have h : 16 * farPower i < q i := by
        have h' := gap i hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, q, hc, Bool.cond_false] at h' ⊢
        omega
      rw [lt_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast h
  · intro i hi
    change known i ≠ some 0 at hi
    exact on i (by by_contra! h; simp [known, h] at hi)
  · exact (eventually_gt_atTop 0).mono fun _ ht => pair_eq ht

end QED.FourLoop.GroupV.OtherFive.Basis
