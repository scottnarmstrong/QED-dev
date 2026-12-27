/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartTwo
public import QED.FourLoop.SetOneD.Num.StartMastersOne
import QED.FourLoop.SetOneD.Num.StartSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The loops with one photon and one mass insertion at `s = 0`

A master with two loop momenta times a tadpole is one of the 36 masters with three loop momenta.
So the coefficients at `s = 0` of the loops with one photon and one mass insertion (`RestOne`)
follow from the expansions of the masters and from one more relation, `OneEquation`
(`restOne_of`). With the loops with two photons this gives all start values
(`startValues_of_masters`).
-/

@[expose] public section

open Polynomial Filter Topology Asymptotics QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.WickModel QED.OrderNine QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The relation between the tables** for one photon, up to the order `11` in `s`. -/
theorem one_ok : ∀ v : Fin 3, combK 440 112 11 masterDen (masterTab v) (oneTab v) 1 oneDen
    oneRow = true := by decide +kernel

theorem oneRow_order : ∀ e ∈ oneRow, e.1 < 36 ∧ 10 ≤ e.2.1 + (masterRow e.1).M := by
  decide +kernel

/-- The coefficients of the table; the last two factors are `ε ^ 2` and `(ε - 1) ^ 2`. -/
theorem oneCoeff_ok : ∀ k : Fin 9, 1 ≤ (k : ℕ) →
    coefK 1200 200 48 ((oneTab 0).getD (k + 1) []) (oneTable k).2 (oneTable k).1
      ([0, 0, 1] :: [1, -2, 1] :: masterDen.take (k + 2)) = true := by
  decide +kernel

theorem oneTable_zero : (oneTable 0).1 = [] := by decide +kernel

/-- The unit tadpole, divided by `loopGamma`. -/
noncomputable def tadUnit (d : ℝ) : ℝ := 1 / (epsAt d * (epsAt d - 1))

/-- **The first vacuum integral** is the cube of the tadpole. -/
theorem vacuum_zero : ∀ᶠ d in toFour, vacuum d 0 = tadUnit d ^ 3 := by
  filter_upwards [cube_val, toFour_dims] with d h hd
  have h1 : 0 < epsAt d := by have := hd.2.1; unfold epsAt; linarith
  have h2 : epsAt d < 1 := by have := hd.1; unfold epsAt; linarith
  have e : (epsAt d - 1 : ℝ) ≠ 0 := by linarith
  have h3 : Real.Gamma (epsAt d + 1) = epsAt d * Real.Gamma (epsAt d) :=
    Real.Gamma_add_one h1.ne'
  have h4 : Real.Gamma (epsAt d) = (epsAt d - 1) * Real.Gamma (epsAt d - 1) := by
    have := Real.Gamma_add_one e
    rwa [sub_add_cancel] at this
  have h5 : 0 < Real.Gamma (epsAt d + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : QED.ThreeLoopD.setDMasterI18 (epsAt d : ℝ) = ((tadUnit d ^ 3 : ℝ) : ℂ) := by
    have hpi : ((Real.pi : ℂ) ^ ((epsAt d : ℝ) : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have ht : QED.DimReg.tadpole 1 1 (4 - 2 * ((epsAt d : ℝ) : ℂ)) =
        ((Real.Gamma (epsAt d - 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      simp only [QED.DimReg.tadpole]
      simp
      congr 1
      ring
    have hg : Complex.Gamma (1 + ((epsAt d : ℝ) : ℂ)) = ((Real.Gamma (epsAt d + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      rw [add_comm]
    rw [QED.ThreeLoopD.setDMasterI18, QED.DimReg.lr96I18, QED.ThreeLoopD.lr96C,
      QED.DimReg.lr96LoopFactor_four_sub, ht, hg, mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hpi), ← div_pow, ← Complex.ofReal_div]
    rw [← Complex.ofReal_pow]
    congr 2
    rw [tadUnit, h3, h4]
    have h7 : Real.Gamma (epsAt d - 1) ≠ 0 := fun h => by rw [h3, h4, h] at h5; simp at h5
    have h8 := h1.ne'
    field_simp
  have h9 := (h 0).trans h6
  exact_mod_cast h9

/-- **The sum of the loops with one photon and one mass insertion**, times a tadpole, in terms of
the masters. -/
def OneEquation (M : List (Letter 1) → Data) : Prop :=
  ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ᶠ s in 𝓝[>] 0,
    s ^ 1 * pv oneDen s (epsAt d) *
      (48 * tadUnit d * (s * photonOne M (only · 0) d s + A + B * s)) = masterSum oneRow d s

/-- **The coefficients of the loops with one photon at `s = 0`.** -/
theorem restOne_of (h1 : MasterEquations) (h2 : MasterValues) (h3 : OneEquation oneTableD) :
    RestOne oneTableD := by
  have hD : ∀ᶠ d in toFour, ∀ k : Fin 9, ev (oneTable k).2 (epsAt d) ≠ 0 := by
    refine eventually_all.2 fun k => ev_eventually_ne 1000 ?_
    revert k
    decide +kernel
  filter_upwards [master_agrees h1 h2, h3, hD, toFour_dims, vacuum_zero,
    ev_eventually_ne (l := oneDen.headD []) 1000 (by decide +kernel)] with d h1 h3 hD hd hv hq
  obtain ⟨hr, h1⟩ := h1
  obtain ⟨A, B, h3⟩ := h3
  have he : 0 < epsAt d := by have := hd.2.1; unfold epsAt; linarith
  have he' : epsAt d - 1 ≠ 0 := by have := hd.1; unfold epsAt; linarith
  have ht : tadUnit d ≠ 0 := by
    rw [tadUnit]
    exact one_div_ne_zero (mul_ne_zero he.ne' he')
  have ht' : tadUnit d * (epsAt d * (epsAt d - 1)) = 1 := by
    rw [tadUnit]
    exact one_div_mul_cancel (mul_ne_zero he.ne' he')
  set ε := epsAt d
  set T := tabP masterDen masterTab (vacuum d) ε
  have h4 : Agrees (fun s => masterSum oneRow d s) (sumP T oneRow ε) (1 + (8 + 1)) :=
    agrees_sum (f := fun a => (masterPoint a).val d) (T := T) (o := fun a => (masterRow a).M) _
      (fun e he => h1 _ (oneRow_order e he).1) fun e he => (oneRow_order e he).2
  set U : ℝ[X] := ∑ v, C (vacuum d v) * serP masterDen (oneTab v) ε
  have h5 : X ^ (1 + (8 + 1) + 1) ∣ X ^ 1 * pvP oneDen ε * U - sumP T oneRow ε := by
    have h6 := Finset.dvd_sum fun v (_ : v ∈ Finset.univ) =>
      (combK_ok (one_ok v) hr).mul_left (C (vacuum d v))
    convert h6 using 1
    rw [sumP_tabP, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨p, h6, h7, h8⟩ := agrees_quotient (F := photonOne oneTableD (only · 0) d)
    (c := 48 * tadUnit d) h4 h5
    (by
      have e : (pvP oneDen ε).eval 0 = ev (oneDen.headD []) ε := by simp [oneDen, pvP]
      rwa [e]) (mul_ne_zero (by norm_num) ht)
    (h3.mono fun s hs => by rw [pvP_eval]; exact hs) (photonOne_small hd)
  refine ⟨p, h6, fun k => ?_⟩
  have e : restRow k d 1 = quot (oneTable k) ε := rfl
  rw [e]
  rcases Nat.eq_zero_or_pos (k : ℕ) with h9 | h9
  · obtain rfl : k = 0 := Fin.ext h9
    rw [Fin.val_zero, h7, eq_comm, quot, oneTable_zero]
    simp [listVal, toRat]
  · have h10 := h8 k h9
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num) ht) (h10.trans ?_)
    have hl : (k : ℕ) + 1 < masterDen.length := by
      have : masterDen.length = 12 := by decide +kernel
      omega
    have z (n : ℕ) : ev (([] : List (List ℤ)).getD n []) ε = 0 := by simp [ev_nil]
    rw [finsetSum_coeff, Fin.sum_univ_three]
    simp only [coeff_C_mul, serP_coeff _ _ _ _ hl]
    rw [show oneTab 1 = [] from rfl, show oneTab 2 = [] from rfl, z, quot, listVal_eq, listVal_eq,
      hv]
    have h11 := coefK_ok (oneCoeff_ok k h9) ε
    have h12 : denV (masterDen.take (k + 1 + 1)) ε ≠ 0 := fun h => hr (by
      rw [denV, ← List.take_append_drop (k + 1 + 1) masterDen, List.map_append, List.prod_append]
      exact mul_eq_zero_of_left h _)
    have h13 := hD k
    rw [denV_cons, denV_cons, show ev [0, 0, 1] ε = ε ^ 2 by simp [ev_cons, ev_nil]; ring,
      show ev [1, -2, 1] ε = (ε - 1) ^ 2 by simp [ev_cons, ev_nil]; ring] at h11
    push_cast at h11
    have h14 : tadUnit d ^ 2 * (ε ^ 2 * (ε - 1) ^ 2) = 1 := by
      rw [← mul_pow, ← mul_pow, ht', one_pow]
    rw [zero_div, mul_zero, mul_zero, add_zero, add_zero, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff h12 h13]
    linear_combination tadUnit d ^ 3 * h11 +
      48 * tadUnit d * ev (oneTable k).1 ε * denV (masterDen.take (k + 1 + 1)) ε * h14

/-- **The start values** follow from four relations between values of labels, and from the relation
between the subtraction terms and the function `rhoInt`. -/
theorem startValues_of_masters {u : ℕ → ℝ} (hS : SeriesLimit oneTableD u)
    (hI : Subtraction oneTableD Inner.rhoInt) (h1 : MasterEquations) (h2 : MasterValues)
    (h3 : WordEquation) (h4 : OneEquation oneTableD) : StartValues shiftFinite u startTable :=
  startValues_of_rest hS hI (restTwo_of h1 h2 h3) (restOne_of h1 h2 h4)

end QED.FourLoop.QuenchedLoop.Num

end
