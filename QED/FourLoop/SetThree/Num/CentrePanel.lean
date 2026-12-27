/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreFour
public import QED.FourLoop.SetThree.Num.CentreRows
public import QED.Quadrature.ComplexPanelLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials as approximate solutions near `T = 4`

`Column m P w n k E` collects the finite tests for one vector of `51` polynomials in `z`, where
`T = 4 + 7 z / 4`: the residuals of the rows `sysRows` have small coefficients, and their low
coefficients are zero.

* `Column.res_le`: the residual at a point `z`.
* `Column.approx`: the polynomials are an approximate solution (`Approx`) of the order `m`.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)

namespace QED.FourLoop.SetThree.Num.Final

/-- The order of the residual of the row `i`: `m`, and `m - 2` for the vertex and the integral. -/
def ordAt (m i : ℕ) : ℕ := if i = 0 ∨ i = 50 then m - 2 else m

/-- The number of the coefficients of the residual that have to be zero. -/
def lowAt (m i : ℕ) : ℕ := ordAt m i + poleAt i - 1

/-- **The finite tests for a vector of polynomials near `T = 4`.** -/
structure Column (m : ℕ) (P : Panel) (w n k : ℕ) (E : List ℕ) : Prop where
  alpha : P.α = ⟨16, 0⟩
  eta : P.η = ⟨7, 0⟩
  scale : P.m = 4
  real : (P.sol.all fun s => s.2.isEmpty) = true
  sol : solTest P.a n P.sol = true
  rows : rowsTest P sysRows w n k E 0 51 = true
  low : ∀ i < 51, lowRow P w (lowAt m i) i (sysRows.getD i ⟨[], []⟩) = true

variable {m : ℕ} {P : Panel} {w n k : ℕ} {E : List ℕ}

namespace Column

theorem ptC (h : Column m P w n k E) (z : ℂ) : P.ptC z = 4 + 7 / 4 * z := by
  rw [Panel.ptC, h.alpha, h.eta, h.scale]; push_cast; ring

theorem dir (h : Column m P w n k E) : P.dir = 7 / 4 := by
  rw [Panel.dir, h.eta, h.scale]; push_cast; ring

theorem row (h : Column m P w n k E) {i : ℕ} (hi : i < 51) : rowTest P w n k (E.getD i 0)
    ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
      Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
    (kslope w (P.sol.getD i ([], []))) (sysRows.getD i ⟨[], []⟩) = true :=
  rowsTest_get h.rows i (Nat.zero_le i) (by omega)

/-- The functions are real at real points. -/
theorem fnC_im (h : Column m P w n k E) (i : ℕ) (x : ℝ) : (P.fnC i x).im = 0 := by
  have h1 : (P.sol.getD i ([], [])).2 = [] := by
    rw [List.getD_eq_getElem?_getD]
    rcases h2 : P.sol[i]? with _ | s
    · rfl
    · exact List.isEmpty_iff.1 (List.all_eq_true.1 h.real s (List.mem_of_getElem? h2))
  have h3 (r : Polynomial ℤ) :
      Polynomial.aeval (x : ℂ) r = ((Polynomial.aeval x r : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ x r
  rw [Panel.fnC, evC, solP, h1, show spoly [] = 0 from rfl, map_zero, zero_mul, add_zero, h3]
  have h4 : (2 : ℂ) ^ P.p = ((2 ^ P.p : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.ofReal_div, Complex.ofReal_im]

/-- **The residual of a row at a point near `T = 4`.** -/
theorem res_le (h : Column m P w n k E) (hm : 3 ≤ m) {i : ℕ} (hi : i < 51) {z : ℂ} (h0 : z ≠ 0)
    (hz : ‖z‖ < 1) (hne : pev (freeRow i).den (4 + 7 / 4 * z) ≠ 0) :
    ‖z * P.derC i z - 7 / 4 * z * (sysRows.getD i ⟨[], []⟩).rhs (fun j => P.fnC j z)
      (4 + 7 / 4 * z)‖ * (4 ^ (deg (sysRows.getD i ⟨[], []⟩).den + 1) * (7 / 4) ^ poleAt i *
        ‖pev (freeRow i).den (4 + 7 / 4 * z)‖ * 2 ^ P.p) ≤
      2 ^ (E.getD i 0 + 1) * ‖z‖ ^ ordAt m i / (1 - ‖z‖) := by
  have h1 := h.row hi
  have hent : ∀ e ∈ (sysRows.getD i ⟨[], []⟩).ent, e.2.length ≤
      deg (sysRows.getD i ⟨[], []⟩).den + 1 := by
    have h2 := h1
    simp only [rowTest, Bool.and_eq_true] at h2
    exact fun e he => (entTest_get h2.1 e he).2
  have h3 := norm_resP_le h.sol h1 (h.low i hi) hz
  have hT : 4 + 7 / 4 * z - 4 = 7 / 4 * z := by ring
  have h4 : pev (sysRows.getD i ⟨[], []⟩).den (4 + 7 / 4 * z) =
      (7 / 4 * z) ^ poleAt i * pev (freeRow i).den (4 + 7 / 4 * z) := by rw [den_free hi, hT]
  have h5 : pev (sysRows.getD i ⟨[], []⟩).den (4 + 7 / 4 * z) ≠ 0 := by
    rw [h4]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) h0)) hne
  rw [evC_resP (by rw [h.scale]; norm_num) hent (by rw [h.ptC]; exact h5), h.ptC, h.dir, h.scale,
    h4] at h3
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h6 : lowAt m i + 1 = ordAt m i + poleAt i := by
    have : 1 ≤ ordAt m i := by rw [ordAt]; split_ifs <;> omega
    rw [lowAt]; omega
  have e1 : z * P.derC i z - 7 / 4 * z * (sysRows.getD i ⟨[], []⟩).rhs (fun j => P.fnC j z)
      (4 + 7 / 4 * z) = z * (P.derC i z - 7 / 4 * (sysRows.getD i ⟨[], []⟩).rhs
        (fun j => P.fnC j z) (4 + 7 / 4 * z)) := by ring
  rw [e1, norm_mul]
  have h7 := mul_le_mul_of_nonneg_left h3 hz0.le
  refine le_of_mul_le_mul_right ?_ (pow_pos hz0 (poleAt i))
  have e2 : ‖z‖ * (2 ^ (E.getD i 0 + 1) * ‖z‖ ^ lowAt m i / (1 - ‖z‖)) =
      2 ^ (E.getD i 0 + 1) * ‖z‖ ^ ordAt m i / (1 - ‖z‖) * ‖z‖ ^ poleAt i := by
    have : ‖z‖ * ‖z‖ ^ lowAt m i = ‖z‖ ^ ordAt m i * ‖z‖ ^ poleAt i := by
      rw [← pow_succ', h6, pow_add]
    linear_combination 2 ^ (E.getD i 0 + 1) / (1 - ‖z‖) * this
  rw [← e2]
  refine le_of_eq_of_le ?_ h7
  simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, Nat.cast_ofNat]
  ring

end Column

theorem free_ne {i : ℕ} (hi : i < 51) : pev (freeRow i).den 4 ≠ 0 := by
  by_cases h1 : i < 50
  · rw [freeRow, ite_eq_right h1.ne, pev_rowOf, pev_fac]
    refine mul_ne_zero (by exact_mod_cast ak_ne i h1) (Finset.prod_ne_zero_iff.2 fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    rcases eq_or_ne k 3 with rfl | h2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set, ite_eq_left rfl]
      split_ifs <;> simp
    · refine pow_ne_zero _ ?_
      have := pt_ne (l := 3) (by norm_num) hk' h2
      exact_mod_cast this
  · rw [eq_fifty hi h1]
    simp [freeRow, pev, cev]

/-- **The polynomials are an approximate solution** near `T = 4`. -/
theorem Column.approx {S : SysData} (hS : IsFinal S) (h : Column m P w n k E) (hm : 3 ≤ m) :
    Approx S (7 / 4) m P.fnC := by
  have key (i : ℕ) (hi : i < 51) : (fun z => z * deriv (P.fnC i) z - ((7 / 4 : ℝ) : ℂ) * z *
      (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => P.fnC j z) (4 + ((7 / 4 : ℝ) : ℂ) * z))
        =O[𝓝[≠] 0] fun z => z ^ ordAt m i := by
    have hc : ((7 / 4 : ℝ) : ℂ) = 7 / 4 := by push_cast; rfl
    have h1 : Continuous fun z : ℂ => pev (freeRow i).den (4 + 7 / 4 * z) := by
      have h2 : ∀ F : List (List ℤ), Continuous fun z : ℂ => pev F (4 + 7 / 4 * z) := by
        intro F
        have h3 (l : List ℤ) : Continuous fun z : ℂ => cev l (4 + 7 / 4 * z) := by
          induction l with
          | nil => exact continuous_const
          | cons c l ih => simp only [cev_cons]; fun_prop
        induction F with
        | nil => simpa [pev] using continuous_const
        | cons f F ih => simp only [pev_cons]; exact (h3 f).mul ih
      exact h2 _
    set c := ‖pev (freeRow i).den 4‖ with hcdef
    have hc0 : 0 < c := norm_pos_iff.2 (free_ne hi)
    have h2 : ∀ᶠ z : ℂ in 𝓝[≠] 0, c / 2 < ‖pev (freeRow i).den (4 + 7 / 4 * z)‖ := by
      refine (h1.norm.tendsto' 0 c (by simp [hcdef])).eventually_const_lt (by linarith)
        |>.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 / 2 :=
      (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually_lt_const (by norm_num)
        |>.filter_mono nhdsWithin_le_nhds
    set A : ℝ := 4 ^ (deg (sysRows.getD i ⟨[], []⟩).den + 1) * (7 / 4) ^ poleAt i * (c / 2) *
      2 ^ P.p with hA
    have hA0 : 0 < A := by positivity
    refine IsBigO.of_bound (2 ^ (E.getD i 0 + 1) * 2 / A) ?_
    filter_upwards [h2, h3, self_mem_nhdsWithin] with z h4 h5 h6
    have h7 := h.res_le hm hi h6 (h5.trans (by norm_num)) (norm_pos_iff.1 (by linarith))
    rw [hc, rhs_sysRows hS hi, (P.hasDerivAt_fnC i z).deriv, norm_pow,
      div_mul_eq_mul_div (2 ^ (E.getD i 0 + 1) * 2) A,
      le_div_iff₀ hA0]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (h7.trans ?_)
    · rw [hA]; gcongr
    · rw [div_le_iff₀ (by linarith)]
      have h8 : 0 ≤ 2 ^ (E.getD i 0 + 1) * ‖z‖ ^ ordAt m i := by positivity
      nlinarith
  refine ⟨fun i _ => ?_, fun i _ => by simpa using h.fnC_im i 0, fun i h1 h2 => ?_, fun i hi => ?_⟩
  · have h1 : Differentiable ℂ (P.fnC i) := fun z => (P.hasDerivAt_fnC i z).differentiableAt
    exact h1.analyticAt 0
  · have h3 := key i (by omega)
    rwa [ordAt, ite_eq_right (by omega)] at h3
  · have h3 := key i (by omega)
    rwa [ordAt, ite_eq_left hi] at h3

end QED.FourLoop.SetThree.Num.Final
end
