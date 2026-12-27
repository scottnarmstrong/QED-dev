/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartInsert
public import QED.FourLoop.SetOneD.Num.StartRest

/-!
# The start values from the expansions of the photon sums

`RestTwo`, `RestOne M`: the expansions at `s = 0` of the sums with two photons and with one photon,
without subtraction terms, have the coefficients of the tables, for `d` near `4`.
`startValues_of_rest`: with them the first nine Taylor coefficients of the renormalized function
are those of `startTable`.
-/

public section

open Polynomial
open MeasureTheory Set Filter Topology
open scoped Interval
open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The expansion of the sum with two photons** at `s = 0` has the coefficients of the table. -/
@[expose] def RestTwo : Prop := ∀ᶠ d in toFour, ∃ p : ℝ[X],
  Agrees (photonTwo (only · 0) d) p 8 ∧ ∀ k : Fin 9, p.coeff k = restRow k d 0

/-- **The expansion of the sum with one photon** and one mass insertion for the tables `M` has the
coefficients of the table. -/
@[expose] def RestOne (M : List (Letter 1) → Data) : Prop :=
  ∀ᶠ d in toFour, ∃ p : ℝ[X],
    Agrees (photonOne M (only · 0) d) p 8 ∧ ∀ k : Fin 9, p.coeff k = restRow k d 1

private theorem coeff_series (u : ℕ → ℝ) (k : Fin 9) :
    (∑ j ∈ Finset.range (8 + 1), C (u j) * X ^ j : ℝ[X]).coeff k = u k := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_range.2 k.isLt)

/-- The coefficients of `insertOne d` converge to those of `insertOne 4`. -/
theorem insertOneCoeff_tendsto (k : Fin 9) :
    Tendsto (fun d => insertOneCoeff d k) toFour (𝓝 (insertCoeff k)) := by
  have e : insertCoeff k = insertOneCoeff 4 k := by
    rw [insertCoeff_table, ← insertOne_table]
    fin_cases k <;> norm_num [quot, insertOneTable, toRat, listVal, epsAt]
  have h : Continuous epsAt := by unfold epsAt; fun_prop
  have h0 : listVal (toRat (insertOneTable k).2) (epsAt 4) ≠ 0 := by
    fin_cases k <;> norm_num [insertOneTable, toRat, listVal, epsAt]
  have hc : ContinuousAt (fun d => insertOneCoeff d k) 4 := by
    simp only [← insertOne_table]
    exact ((continuous_listVal _).comp h).continuousAt.div
      ((continuous_listVal _).comp h).continuousAt h0
  rw [e]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **The start values** follow from the expansions of the two photon sums at `s = 0`. -/
theorem startValues_of_rest {M : List (Letter 1) → Data} {u : ℕ → ℝ}
    (hS : SeriesLimit M u) (hI : Subtraction M Inner.rhoInt) (h2 : RestTwo) (h1 : RestOne M) :
    StartValues shiftFinite u startTable := by
  intro k
  obtain ⟨-, w, hw, hl⟩ := hS
  refine tendsto_nhds_unique (((hl k).mono_left toFour_le).sub
    ((insertOneCoeff_tendsto k).const_mul shiftFinite)) ((restRow_limit k).congr' ?_)
  filter_upwards [toFour_dims, toFour_le hw, h2, h1] with d hd hw h2 h1
  obtain ⟨p, hp, ep⟩ := h2
  obtain ⟨q, hq, eq⟩ := h1
  have a1 := agrees_of_series hw 8
  have a2 := agrees_of_series (insertOne_hasSeries d) 8
  have a3 := agrees_of_series (insertTwo_hasSeries d) 8
  have a4 := Agrees.sum (M := 8) Finset.univ (f := fun i s =>
      (C (factor Inner.rhoInt 0 d i)).eval s * bareLoop M d s i)
    (p := fun i => C (factor Inner.rhoInt 0 d i) *
      ![p, q, ∑ j ∈ Finset.range (8 + 1), C (insertTwoCoeff d j) * X ^ j,
        ∑ j ∈ Finset.range (8 + 1), C (insertOneCoeff d j) * X ^ j] i)
    fun i _ => by
      refine Agrees.mul (C _) (f := fun s => bareLoop M d s i) ?_
      fin_cases i
      exacts [hp, hq, a3, a2]
  have a5 := agrees_unique a1 (a4.congr (g := renormalizedAt M d) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [eval_C]
    rw [← renormalizedAt_eq hI hd hs 0, zero_mul, sub_zero]))
  have a6 := X_pow_dvd_iff.1 a5 k (by omega)
  rw [coeff_sub, coeff_series, sub_eq_zero] at a6
  rw [a6]
  simp only [Fin.sum_univ_four, coeff_add, coeff_C_mul, Matrix.cons_val, coeff_series, ep, eq,
    ← insertOne_table, ← insertTwo_table, restRow, factor]
  ring

end QED.FourLoop.QuenchedLoop.Num

end
