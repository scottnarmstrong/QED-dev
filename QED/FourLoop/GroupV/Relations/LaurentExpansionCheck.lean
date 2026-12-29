/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Div

/-!
# Laurent Expansion Check

Why matching a finite list of coefficients certifies a rational function's Laurent expansion.
-/

@[expose] public section

open Finset Filter Topology Polynomial Asymptotics
open scoped Asymptotics
namespace QED.FourLoop.GroupV.Relations

/-- The polynomial with the given list of coefficients in ascending order. -/
private noncomputable def listPoly (P : List ℤ) : ℂ[X] :=
  ∑ k ∈ range P.length, monomial k (P.getD k 0 : ℂ)

private theorem listPoly_coeff (P : List ℤ) (i : ℕ) :
    (listPoly P).coeff i = (P.getD i 0 : ℂ) := by
  rw [listPoly, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  by_cases hi : i < P.length
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      Option.getD_none, Int.cast_zero]

private theorem listPoly_eval_sum (P : List ℤ) (z : ℂ) :
    (listPoly P).eval z = ∑ k ∈ range P.length, (P.getD k 0 : ℂ) * z ^ k := by
  simp only [listPoly, eval_finsetSum, eval_monomial]

private theorem ev_eq_sum (P : List ℤ) (z : ℂ) :
    ev P z = ∑ k ∈ range P.length, (P.getD k 0 : ℂ) * z ^ k := by
  induction P with
  | nil => simp [ev]
  | cons x P ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    change (x : ℂ) + z * ev P z = _ + x
    rw [ih, mul_sum, add_comm (x : ℂ)]
    refine congrArg (· + (x : ℂ)) (sum_congr rfl fun k _ => ?_)
    rw [pow_succ]
    ring

private theorem listPoly_eval (P : List ℤ) (z : ℂ) : (listPoly P).eval z = ev P z :=
  (listPoly_eval_sum P z).trans (ev_eq_sum P z).symm

private theorem listPoly_mul_coeff (P Q : List ℤ) (i : ℕ) :
    (listPoly P * listPoly Q).coeff i = (mulC P Q i : ℂ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mulC, RelationRowProof.list_range_sum]
  simp only [listPoly_coeff, Int.cast_sum, Int.cast_mul]

private theorem laurent_eq {g : List ℤ} (hg : g.length = 16) {z : ℂ} (hz : z ≠ 0) :
    (∑ k ∈ range 16, (g.getD k 0 : ℂ) * z ^ ((k : ℤ) - 11)) = ev g z / z ^ 11 := by
  rw [ev_eq_sum, hg, sum_div]
  apply sum_congr rfl
  intro k _
  rw [zpow_sub₀ hz, zpow_natCast, show (11 : ℤ) = (11 : ℕ) by rfl, zpow_natCast, mul_div_assoc]

/-- A successful coefficient check bounds the remainder of the Laurent expansion by order five. -/
theorem exp_ok' {Den : ℤ} {num den : List ℤ} {v : ℕ} {g : List ℤ}
    (h : expOk Den num den v g = true) {l : Filter ℝ}
    (hl : Tendsto (fun d : ℝ => d) l (𝓝[≠] 4)) :
    (fun d : ℝ => (Den : ℂ) * (ev num ((d : ℂ) - 4) / ev den ((d : ℂ) - 4)) -
      ∑ k ∈ range 16, (g.getD k 0 : ℂ) * ((d : ℂ) - 4) ^ ((k : ℤ) - 11)) =O[l]
        fun d => ((d : ℂ) - 4) ^ 5 := by
  simp only [expOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hg, hv⟩, hlead⟩, hr⟩ := h
  let P : ℂ[X] := C (Den : ℂ) * (X ^ 11 * listPoly num) - listPoly den * listPoly g
  obtain ⟨W, hW⟩ : X ^ v ∣ listPoly den := X_pow_dvd_iff.mpr (by
    intro i hi
    rw [listPoly_coeff, hv i hi, Int.cast_zero])
  obtain ⟨R, hR⟩ : X ^ (16 + v) ∣ P := X_pow_dvd_iff.mpr (by
    intro i hi
    have he := hr i hi
    simp only [P, coeff_sub, coeff_C_mul, coeff_X_pow_mul', listPoly_coeff, listPoly_mul_coeff]
    apply sub_eq_zero.mpr
    by_cases hi' : 11 ≤ i
    · rw [ite_eq_left hi'] at he ⊢
      exact_mod_cast he
    · rw [ite_eq_right hi'] at he ⊢
      simpa only [mul_zero, Int.cast_zero] using congrArg (fun n : ℤ => (n : ℂ)) he)
  have hW0 : W.eval 0 ≠ 0 := by
    have he := congrArg (fun Q : ℂ[X] => Q.coeff v) hW
    rw [listPoly_coeff, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at he
    rw [← coeff_zero_eq_eval_zero, ← he]
    exact_mod_cast hlead
  let e := fun d : ℝ => (d : ℂ) - 4
  have he : Tendsto e l (𝓝 0) := by
    have hd : Tendsto (fun d : ℝ => d) l (𝓝 4) := hl.mono_right nhdsWithin_le_nhds
    have hc : Tendsto (fun d : ℝ => (d : ℂ)) l (𝓝 (4 : ℂ)) := by
      have hc' := Complex.continuous_ofReal.continuousAt.tendsto.comp hd
      change Tendsto (fun d : ℝ => (d : ℂ)) l (𝓝 ((4 : ℝ) : ℂ)) at hc'
      convert hc' using 1
    simpa only [e, sub_self] using hc.sub (tendsto_const_nhds (x := (4 : ℂ)))
  have hWlim : Tendsto (fun d => W.eval (e d)) l (𝓝 (W.eval 0)) :=
    W.continuousAt.tendsto.comp he
  have hRlim : Tendsto (fun d => R.eval (e d)) l (𝓝 (R.eval 0)) :=
    R.continuousAt.tendsto.comp he
  have hb : (fun d => e d ^ 5 * (R.eval (e d) / W.eval (e d))) =O[l] (fun d => e d ^ 5) := by
    simpa only [Pi.mul_apply, Pi.div_apply, mul_one] using
      (isBigO_refl (fun d => e d ^ 5) l).mul ((hRlim.div hWlim hW0).isBigO_one ℂ)
  have hne : ∀ᶠ d in l, d ≠ (4 : ℝ) := hl.eventually self_mem_nhdsWithin
  refine hb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne, hWlim.eventually_ne hW0] with d hd hw
  let z := e d
  have hz : z ≠ 0 := by
    change (d : ℂ) - 4 ≠ 0
    rw [sub_ne_zero]
    exact_mod_cast hd
  change z ^ 5 * (R.eval z / W.eval z) =
    (Den : ℂ) * (ev num z / ev den z) - ∑ k ∈ range 16, (g.getD k 0 : ℂ) * z ^ ((k : ℤ) - 11)
  have hden : ev den z = z ^ v * W.eval z := by
    simpa only [listPoly_eval, eval_mul, eval_pow, eval_X] using congrArg (fun Q : ℂ[X] => Q.eval z)
        hW
  have hnum : (Den : ℂ) * (z ^ 11 * ev num z) - ev den z * ev g z = z ^ (16 + v) * R.eval z := by
    simpa only [P, eval_sub, eval_mul, eval_pow, eval_C, eval_X, listPoly_eval] using
      congrArg (fun Q : ℂ[X] => Q.eval z) hR
  have hB : ev den z ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (pow_ne_zero _ hz) hw
  symm
  rw [laurent_eq hg hz]
  calc
    _ = ((Den : ℂ) * (z ^ 11 * ev num z) - ev den z * ev g z) / (z ^ 11 * ev den z) := by
      field_simp [hz, hB]
    _ = z ^ 5 * (R.eval z / W.eval z) := by
      rw [hnum, hden, show 16 + v = 5 + (11 + v) by omega, pow_add z 5, pow_add z 11]
      field_simp [hz, hw]

end QED.FourLoop.GroupV.Relations
