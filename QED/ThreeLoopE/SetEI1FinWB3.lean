/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1FinWB3Gt
public import QED.ThreeLoopE.SetEI1FinWB3Lt
public import QED.ThreeLoopE.SetEI1TabWB3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# The finite parts of `WB3gt` and `WB3lt` over `g`

With `y = g / (1 + g)`, the tables `i1BTabWB3gt`, `i1BTabWB3lt` have finite parts over
`g ∈ (0, ∞)` with respect to `dg / g`, and these are explicit rational combinations `i1BFinGt`,
`i1BFinLt` of `ζ`-values times values at `1` of convergent words in the letters
`0, 1, -1, qa, qb`.

The theorems are CONDITIONAL on the vanishing of the power-divergent terms at `g = ∞`, which are
the explicit combinations `i1BLeadGt j`, `i1BLeadLt j`, `j = 0, 1, 2`.

## Main results

* `QED.ThreeLoopE.i1B_hasFP_gt_of_lead`, `QED.ThreeLoopE.i1B_hasFP_lt_of_lead`.
-/

@[expose] public section

open Real Set
open QED.Polylog QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-! ### Reading the data -/

/-- The letter of a digit. -/
def i1BLetter : ℕ → Letter4
  | 0 => .zero
  | 1 => .one
  | 2 => .negOne
  | 3 => .qa
  | _ => .qb

/-- The word of a code, at most `n` letters. -/
def i1BWord : ℕ → ℕ → List Letter4
  | 0, _ => []
  | n + 1, c => match Nat.blt c 10 with
    | true => []
    | false => i1BLetter (c % 10) :: i1BWord n (c / 10)

/-- The rows of a table in the variable `y`. -/
def i1BYRows (L : List (Dig × Fac4 × List (ℤ × ℕ × ℕ))) : List YRow :=
  L.flatMap fun p => p.2.2.map fun c => ((c.1 : ℚ) / c.2.1, p.1, p.2.1, i1BWord 6 c.2.2)

/-- The terms of a value. -/
def i1BVTerms (L : List (Dig × List (ℤ × ℕ × ℕ))) : List VTerm :=
  L.flatMap fun p => p.2.map fun c => ((c.1 : ℚ) / c.2.1, p.1, i1BWord 6 c.2.2)

/-- The digit of the index of a constant. -/
def i1BDig : ℕ → Dig
  | 0 => .d0
  | 1 => .d1
  | 2 => .d2
  | 3 => .d3
  | 4 => .d4
  | _ => .d5

/-- The constants `1, ζ(2), ζ(3), ζ(2)², ζ(2) ζ(3), ζ(5)`, by digit. -/
noncomputable def i1BKap : Dig → ℝ
  | .d0 => i1BConst 0
  | .d1 => i1BConst 1
  | .d2 => i1BConst 2
  | .d3 => i1BConst 3
  | .d4 => i1BConst 4
  | _ => i1BConst 5

theorem i1BKap_dig (k : ℕ) : i1BKap (i1BDig k) = i1BConst k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => rfl

/-- The terms of a table with rational coefficients. -/
def i1BGTerms (T : List I1BTerm) : List (ℚ × Dig × List ℕ) :=
  T.map fun c => ((c.1 : ℚ) / c.2.1, i1BDig c.2.2.1, c.2.2.2)

/-! ### The kernels -/

/-- The kernels `i1BKer` in the letters at `y = g / (1 + g)`. -/
def i1BImage : ℕ → List (ℤ × Letter4)
  | 0 => [(1, .zero), (1, .one)]
  | 1 => [(1, .one)]
  | 2 => [(1, .negOne), (1, .one)]
  | _ => [(2, .qb), (2, .one)]

theorem i1BKer_good (k : ℕ) (B : ℝ) : MwordGood i1BKer 0 B k := by
  have real (r : ℝ) (hr : 0 < r) (hk : ∀ y, i1BKer k y = (y + r)⁻¹) (h0 : k ≠ 0) :
      MwordGood i1BKer 0 B k := by
    have hg := mwordGood_real (B := B) (Or.inl hr.le)
    have e : i1BKer k = mwordKernel r := funext hk
    exact ⟨fun h => absurd h h0, by rw [e]; exact hg.cont, fun _ b hb => by
      rw [e]; exact hg.bdd hr.ne' b hb⟩
  match k with
  | 0 => exact ⟨fun _ y => rfl, fun t ht => (continuousAt_inv₀ ht.1.ne').continuousWithinAt,
      fun h => absurd rfl h⟩
  | 1 => exact real 1 one_pos (fun _ => rfl) (by simp)
  | 2 => exact real (1 / 2) (by norm_num) (fun _ => rfl) (by simp)
  | n + 3 =>
    refine ⟨fun h => absurd h (by simp), ContinuousOn.div (by fun_prop) (by fun_prop)
      fun y hy => ?_, fun _ b _ => ⟨4 * |b| + 2, fun y hy => ?_⟩⟩
    · have := hy.1
      positivity
    · have h0 := hy.1
      have h1 : y ≤ |b| := hy.2.trans (le_abs_self b)
      change |(4 * y + 2) / (2 * y ^ 2 + 2 * y + 1)| ≤ 4 * |b| + 2
      rw [abs_of_pos (by positivity)]
      refine (div_le_self (by positivity) ?_).trans (by linarith)
      nlinarith [sq_nonneg y]

theorem i1BKer_image (c : ℕ) (g : ℝ) (hg : 0 < g) :
    g * i1BKer c g = ((i1BImage c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h2 : 1 + g + g ≠ 0 := by positivity
  have h3 : (1 + g) ^ 2 + g ^ 2 ≠ 0 := by positivity
  have h4 : 2 * g ^ 2 + 2 * g + 1 ≠ 0 := by positivity
  have h5 : g + 1 / 2 ≠ 0 := by positivity
  have h6 : g + 1 ≠ 0 := by positivity
  match c with
  | 0 | 1 | 2 | n + 3 =>
    simp only [i1BKer, i1BImage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      gKernel, Letter4.kernel_zero, Letter4.kernel_one, Letter4.kernel_negOne,
      Letter4.kernel_qb, one_sub_gy hg]
    rw [gy]
    push_cast
    field_simp
    ring

/-! ### The tables -/

/-- The table `WB3gt` with the prefactors in partial fractions. -/
def i1BRowsGt : List GRow :=
  [([(1 / 4, .letter .one), (-1 / 4, .letter .negOne)], i1BGTerms i1BWB3Gt1),
   ([(-1 / 8, .sqNeg), (1 / 4, .letter .negOne), (-1 / 4, .letter .one), (1 / 8, .sqOne)],
    i1BGTerms i1BWB3Gt2),
   ([(1, .letter .negOne), (-1, .letter .one), (1 / 2, .letter .zero)], i1BGTerms i1BWB3Gt3)]

/-- The table `WB3lt` with the prefactors in partial fractions. -/
def i1BRowsLt : List GRow :=
  [([(-1 / 12, .letter .negOne), (1 / 12, .letter .one), (1 / 6, .letter .zero)],
    i1BGTerms i1BWB3Lt1),
   ([(-1 / 24, .sqNeg), (1 / 24, .sqOne)], i1BGTerms i1BWB3Lt2),
   ([(-1 / 24, .sqNeg), (1 / 12, .letter .negOne), (-1 / 12, .letter .one), (1 / 24, .sqOne)],
    i1BGTerms i1BWB3Lt3)]

theorem i1BSum_eq (T : List I1BTerm) (g : ℝ) :
    ((i1BGTerms T).map fun c => (c.1 : ℝ) * i1BKap c.2.1 * mwordK i1BKer 0 c.2.2 g).sum =
      i1BSum T g := by
  rw [i1BGTerms, List.map_map, i1BSum]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp, i1BKap_dig]
  push_cast
  rfl

theorem i1BTabWB3gt_eq {g : ℝ} (hg : 0 < g) :
    (i1BRowsGt.map fun t => gRowFun i1BKer i1BKap t g).sum = i1BTabWB3gt g := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h2 : 1 + g + g ≠ 0 := by positivity
  have h3 : 2 * g + 1 ≠ 0 := by positivity
  have h4 : g + 1 ≠ 0 := by positivity
  simp only [i1BRowsGt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gRowFun,
    i1BSum_eq, i1BTabWB3gt, gFac, gKernel, Letter4.kernel_zero, Letter4.kernel_one,
    Letter4.kernel_negOne, one_sub_gy hg, add_zero, ← add_assoc]
  rw [gy]
  push_cast
  congr 1
  · congr 1
    all_goals
      congr 1
      field_simp
      ring
  · congr 1
    field_simp
    ring

theorem i1BTabWB3lt_eq {g : ℝ} (hg : 0 < g) :
    (i1BRowsLt.map fun t => gRowFun i1BKer i1BKap t g).sum = i1BTabWB3lt g := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h2 : 1 + g + g ≠ 0 := by positivity
  have h3 : 2 * g + 1 ≠ 0 := by positivity
  have h4 : g + 1 ≠ 0 := by positivity
  simp only [i1BRowsLt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gRowFun,
    i1BSum_eq, i1BTabWB3lt, gFac, gKernel, Letter4.kernel_zero, Letter4.kernel_one,
    Letter4.kernel_negOne, one_sub_gy hg, add_zero, ← add_assoc]
  rw [gy]
  push_cast
  congr 1
  · congr 1
    all_goals
      congr 1
      field_simp
      ring
  · congr 1
    field_simp
    ring

/-! ### The checks -/

theorem i1BRowsGt_ok : rowsOK i1BImage i1BRowsGt (i1BYRows i1BYGt) = true := by decide +kernel

theorem i1BRowsLt_ok : rowsOK i1BImage i1BRowsLt (i1BYRows i1BYLt) = true := by decide +kernel

theorem i1BValGt_ok : valOK (i1BYRows i1BYGt) (i1BVTerms i1BVGt) = true := by decide +kernel

theorem i1BValLt_ok : valOK (i1BYRows i1BYLt) (i1BVTerms i1BVLt) = true := by decide +kernel

/-- The power-divergent terms of `WB3gt` at `g = ∞`, by the power of the logarithm. -/
def i1BLeadGt : ℕ → List VTerm
  | 0 => i1BVTerms i1BDGt0
  | 1 => i1BVTerms i1BDGt1
  | 2 => i1BVTerms i1BDGt2
  | _ => []

/-- The power-divergent terms of `WB3lt` at `g = ∞`, by the power of the logarithm. -/
def i1BLeadLt : ℕ → List VTerm
  | 0 => i1BVTerms i1BDLt0
  | 1 => i1BVTerms i1BDLt1
  | 2 => i1BVTerms i1BDLt2
  | _ => []

theorem i1BLeadGt_ok : ∀ j ≤ 5, leadOK j (i1BYRows i1BYGt) (i1BLeadGt j) = true := by
  decide +kernel

theorem i1BLeadLt_ok : ∀ j ≤ 5, leadOK j (i1BYRows i1BYLt) (i1BLeadLt j) = true := by
  decide +kernel

/-- The finite part of `WB3gt` over `g`. -/
noncomputable def i1BFinGt : ℝ := vEval i1BKap (i1BVTerms i1BVGt)

/-- The finite part of `WB3lt` over `g`. -/
noncomputable def i1BFinLt : ℝ := vEval i1BKap (i1BVTerms i1BVLt)

/-- **The finite part of `WB3gt` over `g`**, conditional on the vanishing of the power-divergent
terms at `g = ∞`. -/
theorem i1B_hasFP_gt_of_lead (h : ∀ j ≤ 2, vEval i1BKap (i1BLeadGt j) = 0) :
    HasFP i1BTabWB3gt i1BFinGt := by
  refine (hasFP_of_checks (n := 5) i1BKap i1BKer_good i1BKer_image i1BRowsGt_ok i1BValGt_ok
    (by decide +kernel) i1BLeadGt_ok fun j _ => ?_).congr fun g hg => i1BTabWB3gt_eq hg
  match j with
  | 0 => exact h 0 (by simp)
  | 1 => exact h 1 (by simp)
  | 2 => exact h 2 le_rfl
  | _ + 3 => rfl

/-- **The finite part of `WB3lt` over `g`**, conditional on the vanishing of the power-divergent
terms at `g = ∞`. -/
theorem i1B_hasFP_lt_of_lead (h : ∀ j ≤ 2, vEval i1BKap (i1BLeadLt j) = 0) :
    HasFP i1BTabWB3lt i1BFinLt := by
  refine (hasFP_of_checks (n := 5) i1BKap i1BKer_good i1BKer_image i1BRowsLt_ok i1BValLt_ok
    (by decide +kernel) i1BLeadLt_ok fun j _ => ?_).congr fun g hg => i1BTabWB3lt_eq hg
  match j with
  | 0 => exact h 0 (by simp)
  | 1 => exact h 1 (by simp)
  | 2 => exact h 2 le_rfl
  | _ + 3 => rfl

end QED.ThreeLoopE

end
