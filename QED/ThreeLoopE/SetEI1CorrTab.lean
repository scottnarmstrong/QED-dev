/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4TableValue
public import QED.ThreeLoopE.SetEI1FinWB3
public import QED.ThreeLoopE.SetEI1TabCorr
import QED.Polylog.FinitePartLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The profiles of `i1TabCorr` as tables of words

The profiles of `QED.ThreeLoopE.SetEI1TabCorr` times powers of the logarithms, as tables (`GRow`)
with the letters `0, 1, 1/2` in the variable `g`, and the theorem `i1Corr_hasFP` that gives their
finite parts by kernel checks.
-/

@[expose] public section

open Real Set
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- The kernels of the letters `0, 1, 1/2`. -/
noncomputable def i1CorrKer (a : ℕ) : ℝ → ℝ := mwordKernel (i1WB2GGt a)

/-- The kernels in the letters at `y = g / (1 + g)`. -/
def i1CorrImage : ℕ → List (ℤ × Letter4)
  | 0 => [(1, .zero), (1, .one)]
  | 1 => [(1, .one)]
  | _ => [(1, .negOne), (1, .one)]

theorem i1CorrKer_good (k : ℕ) (B : ℝ) : MwordGood i1CorrKer 0 B k := by
  have hr : 0 ≤ i1WB2GGt k := by unfold i1WB2GGt; split <;> norm_num
  have hz : i1WB2GGt k = 0 ↔ k = 0 := by unfold i1WB2GGt; split <;> simp_all
  have h := mwordGood_real (B := B) (Or.inl hr)
  exact ⟨fun hk => h.zero (hz.2 hk), h.cont, fun hk => h.bdd fun h0 => hk (hz.1 h0)⟩

theorem i1CorrKer_image (c : ℕ) (g : ℝ) (hg : 0 < g) :
    g * i1CorrKer c g = ((i1CorrImage c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h2 : 1 + g + g ≠ 0 := by positivity
  have h5 : g + 1 / 2 ≠ 0 := by positivity
  have h6 : g + 1 ≠ 0 := by positivity
  match c with
  | 0 | 1 | n + 2 =>
    simp only [i1CorrKer, mwordKernel, i1WB2GGt, i1CorrImage, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, gKernel, Letter4.kernel_zero, Letter4.kernel_one,
      Letter4.kernel_negOne, one_sub_gy hg, add_zero]
    rw [gy]
    push_cast
    field_simp
    try ring

theorem i1CorrKer_word (w : List ℕ) (g : ℝ) :
    mwordK i1CorrKer 0 w g = mword (w.map i1WB2GGt) g :=
  mwordK_eq_mword (fun a _ => by unfold i1WB2GGt; split <;> simp_all) (fun _ _ _ => rfl) g

/-- The constants of the table, by digit. -/
noncomputable def i1CorrKap : Dig → ℝ
  | .d0 => i1WB2Const 0
  | .d1 => i1WB2Const 1
  | .d2 => i1WB2Const 2
  | _ => i1WB2Const 3

/-- The constants of the table in the monomials of `hplCertMono`. -/
def i1CorrKapK : Dig → HplCertK
  | .d0 => [(1, ⟨1, 0⟩)]
  | .d1 => [(3, ⟨1, 5⟩)]
  | .d2 => [(5, ⟨1, 0⟩)]
  | _ => [(9, ⟨1, 35⟩)]

theorem i1CorrKap_val (k : Dig) : i1CorrKap k = (i1CorrKapK k).val := by
  cases k <;> simp only [i1CorrKap, i1CorrKapK, i1WB2Const] <;> hpl_cert_simp <;> ring

/-- The digit of the index of a constant. -/
def i1CorrDig : ℕ → Dig
  | 0 => .d0
  | 1 => .d1
  | 2 => .d2
  | _ => .d3

/-- The terms of a list, with rational coefficients. -/
def i1CorrTerms (T : List I1TabTerm) : List (ℚ × Dig × List ℕ) :=
  T.map fun c => ((c.1 : ℚ) / c.2.1, i1CorrDig c.2.2.1, c.2.2.2.2)

theorem i1CorrSum_eq {T : List I1TabTerm} (h : (T.all fun c => c.2.2.2.1.isEmpty) = true) (g : ℝ) :
    i1CorrSum T g = termsFun i1CorrKer i1CorrKap (i1CorrTerms T) g := by
  rw [termsFun, i1CorrTerms, List.map_map, i1CorrSum, i1TabSum]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have h1 : c.2.2.2.1 = [] := by simpa using List.all_eq_true.1 h c hc
  have h2 : i1CorrKap (i1CorrDig c.2.2.1) = i1WB2Const c.2.2.1 := by
    rcases c.2.2.1 with _ | _ | _ | n <;> rfl
  simp only [Function.comp, h1, h2, i1CorrKer_word, List.map_nil, mword_nil, mul_one]
  push_cast
  rfl

/-- **Finite parts by kernel checks.** The function `h` is given by the table `T`, `l` is the
logarithm with the words `M`, and `R` is the table of the product in the variable `y`. -/
theorem i1Corr_hasFP {h l : ℝ → ℝ} {T : List GRow} {M : List (ℚ × ℕ)} {R : List YRow}
    {V : HplCertK} (n : ℕ)
    (hT : ∀ g, 0 < g → (T.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = h g)
    (hl : ∀ g, 0 < g → (M.map fun m => (m.1 : ℝ) * mwordK i1CorrKer 0 [m.2] g).sum = l g)
    (hR : rowsOK i1CorrImage (mulPow M T n) R = true)
    (hV : valueOK i1CorrKapK R V 6 = true) : HasFP (fun g => h g * l g ^ n) V.val :=
  (hasFP_of_value i1CorrKap_val i1CorrKer_good i1CorrKer_image hR hV).congr fun g hg => by
    rw [sum_mulPow i1CorrKer_good _ _ _ _ hg, hT g hg, hl g hg]

/-! ### The logarithms -/

theorem i1CorrKer_log {g : ℝ} : mwordK i1CorrKer 0 [0] g = log g := by
  rw [mwordK_of_zeros (by simp)]
  simp

theorem i1CorrKer_log_one_add {g : ℝ} (hg : 0 < g) : mwordK i1CorrKer 0 [1] g = log (1 + g) := by
  rw [mwordK_eq_wordImage i1CorrKer_good i1CorrKer_image [1] hg, ← hpl4_one_gy hg]
  simp [wordImage, i1CorrImage]

/-- `-log v`. -/
def i1CorrLogA : List (ℚ × ℕ) := [(-1, 0)]

/-- `-log (1 + v)`. -/
def i1CorrLogB : List (ℚ × ℕ) := [(-1, 1)]

/-- `log ((1 + g) ^ 2 / g ^ 2)`. -/
def i1CorrLogC : List (ℚ × ℕ) := [(2, 1), (-2, 0)]

theorem i1CorrLogA_eq (g : ℝ) (_ : 0 < g) :
    (i1CorrLogA.map fun m => (m.1 : ℝ) * mwordK i1CorrKer 0 [m.2] g).sum = -log g := by
  simp [i1CorrLogA, i1CorrKer_log]

theorem i1CorrLogB_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrLogB.map fun m => (m.1 : ℝ) * mwordK i1CorrKer 0 [m.2] g).sum = -log (1 + g) := by
  simp [i1CorrLogB, i1CorrKer_log_one_add hg]

theorem i1CorrLogC_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrLogC.map fun m => (m.1 : ℝ) * mwordK i1CorrKer 0 [m.2] g).sum =
      log ((1 + g) ^ 2 / g ^ 2) := by
  have h : 1 + g ≠ 0 := by positivity
  rw [log_div (by positivity) (by positivity), log_pow, log_pow]
  simp [i1CorrLogC, i1CorrKer_log, i1CorrKer_log_one_add hg]
  ring

/-! ### The factors -/

/-- `1`. -/
def i1CorrF1 : List (ℚ × Fac4) := [(1, .letter .zero), (1, .letter .one)]

/-- `x / (x + 1)`. -/
def i1CorrF2 : List (ℚ × Fac4) := [(1, .letter .one)]

/-- `x ^ 2 / (x + 1)`. -/
def i1CorrF3 : List (ℚ × Fac4) := [(1, .sqOne), (-1, .letter .one)]

/-- `(2 * x + 1) / (x + 1)`. -/
def i1CorrF4 : List (ℚ × Fac4) := [(2, .letter .one), (1, .letter .zero)]

/-- `(x + 1) / (2 * x + 1)`. -/
def i1CorrF5 : List (ℚ × Fac4) := [(1, .letter .zero), (1 / 2, .letter .one),
  (-1 / 2, .letter .negOne)]

/-- A row: a factor times `1 / n`, and a list of terms. -/
def i1CorrRow (n : ℕ) (F : List (ℚ × Fac4)) (T : List I1TabTerm) : GRow :=
  (F.map fun r => (r.1 / n, r.2), i1CorrTerms T)

theorem i1CorrRow_eq (n : ℕ) (F : List (ℚ × Fac4)) {T : List I1TabTerm}
    (h : (T.all fun c => c.2.2.2.1.isEmpty) = true) (g : ℝ) :
    gRowFun i1CorrKer i1CorrKap (i1CorrRow n F T) g =
      (F.map fun r => (r.1 : ℝ) * gFac r.2 g).sum / n * i1CorrSum T g := by
  have h1 : ((F.map fun r => (r.1 / (n : ℚ), r.2)).map fun r => (r.1 : ℝ) * gFac r.2 g).sum =
      (F.map fun r => (r.1 : ℝ) * gFac r.2 g).sum / n := by
    rw [List.map_map, div_eq_inv_mul, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp]
    push_cast
    ring
  rw [i1CorrSum_eq h, gRowFun, i1CorrRow, termsFun]
  exact congrArg (· * _) h1

section Factors

variable {g : ℝ} (hg : 0 < g)

include hg

theorem i1CorrF1_eq : (i1CorrF1.map fun r => (r.1 : ℝ) * gFac r.2 g).sum = 1 := by
  have h1 : 1 + g ≠ 0 := by positivity
  simp only [i1CorrF1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gFac, gKernel,
    Letter4.kernel_zero, Letter4.kernel_one, one_sub_gy hg]
  rw [gy]
  push_cast
  field_simp
  try ring

theorem i1CorrF2_eq : (i1CorrF2.map fun r => (r.1 : ℝ) * gFac r.2 g).sum = g / (g + 1) := by
  have h1 : 1 + g ≠ 0 := by positivity
  simp only [i1CorrF2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gFac, gKernel,
    Letter4.kernel_one, one_sub_gy hg]
  rw [gy]
  push_cast
  field_simp
  try ring

theorem i1CorrF3_eq : (i1CorrF3.map fun r => (r.1 : ℝ) * gFac r.2 g).sum = g ^ 2 / (g + 1) := by
  have h1 : 1 + g ≠ 0 := by positivity
  simp only [i1CorrF3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gFac, gKernel,
    Letter4.kernel_one, one_sub_gy hg]
  rw [gy]
  push_cast
  field_simp
  try ring

theorem i1CorrF4_eq :
    (i1CorrF4.map fun r => (r.1 : ℝ) * gFac r.2 g).sum = (2 * g + 1) / (g + 1) := by
  have h1 : 1 + g ≠ 0 := by positivity
  simp only [i1CorrF4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gFac, gKernel,
    Letter4.kernel_zero, Letter4.kernel_one, one_sub_gy hg]
  rw [gy]
  push_cast
  field_simp
  try ring

theorem i1CorrF5_eq :
    (i1CorrF5.map fun r => (r.1 : ℝ) * gFac r.2 g).sum = (g + 1) / (2 * g + 1) := by
  have h1 : 1 + g ≠ 0 := by positivity
  have h2 : 1 + g + g ≠ 0 := by positivity
  have h3 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrF5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gFac, gKernel,
    Letter4.kernel_zero, Letter4.kernel_one, Letter4.kernel_negOne, one_sub_gy hg]
  rw [gy]
  push_cast
  field_simp
  try ring

end Factors

/-! ### The profiles -/

/-- The table of `i1CorrHGt 0`. -/
def i1CorrTHGt0 : List GRow :=
  [i1CorrRow 2 i1CorrF1 i1CorrHGtT0_1,
    i1CorrRow 2 i1CorrF2 i1CorrHGtT0_2,
    i1CorrRow 2 i1CorrF3 i1CorrHGtT0_3]

theorem i1CorrTHGt0_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTHGt0.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrHGt 0 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTHGt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF1_eq hg, i1CorrF2_eq hg, i1CorrF3_eq hg]
  simp only [i1CorrHGt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrHGt 1`. -/
def i1CorrTHGt1 : List GRow :=
  [i1CorrRow 2 i1CorrF1 i1CorrHGtT1_1,
    i1CorrRow 2 i1CorrF2 i1CorrHGtT1_2,
    i1CorrRow 2 i1CorrF3 i1CorrHGtT1_3]

theorem i1CorrTHGt1_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTHGt1.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrHGt 1 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTHGt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF1_eq hg, i1CorrF2_eq hg, i1CorrF3_eq hg]
  simp only [i1CorrHGt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrHLt 0`. -/
def i1CorrTHLt0 : List GRow :=
  [i1CorrRow 2 i1CorrF2 i1CorrHLtT0_1,
    i1CorrRow 2 i1CorrF4 i1CorrHLtT0_2,
    i1CorrRow 2 i1CorrF3 i1CorrHLtT0_3]

theorem i1CorrTHLt0_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTHLt0.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrHLt 0 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTHLt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF2_eq hg, i1CorrF3_eq hg, i1CorrF4_eq hg]
  simp only [i1CorrHLt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrHLt 1`. -/
def i1CorrTHLt1 : List GRow :=
  [i1CorrRow 2 i1CorrF2 i1CorrHLtT1_1,
    i1CorrRow 2 i1CorrF4 i1CorrHLtT1_2,
    i1CorrRow 2 i1CorrF3 i1CorrHLtT1_3]

theorem i1CorrTHLt1_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTHLt1.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrHLt 1 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTHLt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF2_eq hg, i1CorrF3_eq hg, i1CorrF4_eq hg]
  simp only [i1CorrHLt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrPhiLt 0`. -/
def i1CorrTPhiLt0 : List GRow :=
  [i1CorrRow 6 i1CorrF2 i1CorrPhiLtT0_1,
    i1CorrRow 6 i1CorrF4 i1CorrPhiLtT0_2]

theorem i1CorrTPhiLt0_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTPhiLt0.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrPhiLt 0 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTPhiLt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF2_eq hg, i1CorrF4_eq hg]
  simp only [i1CorrPhiLt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrPhiLt 1`. -/
def i1CorrTPhiLt1 : List GRow :=
  [i1CorrRow 6 i1CorrF2 i1CorrPhiLtT1_1,
    i1CorrRow 6 i1CorrF4 i1CorrPhiLtT1_2]

theorem i1CorrTPhiLt1_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTPhiLt1.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrPhiLt 1 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTPhiLt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide),
    i1CorrRow_eq _ _ (by decide), i1CorrF2_eq hg, i1CorrF4_eq hg]
  simp only [i1CorrPhiLt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrPhiGt 0`. -/
def i1CorrTPhiGt0 : List GRow :=
  [i1CorrRow 2 i1CorrF1 i1CorrPhiGtT0_1]

theorem i1CorrTPhiGt0_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTPhiGt0.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrPhiGt 0 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTPhiGt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF1_eq hg]
  simp only [i1CorrPhiGt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrPhiGt 1`. -/
def i1CorrTPhiGt1 : List GRow :=
  [i1CorrRow 2 i1CorrF1 i1CorrPhiGtT1_1]

theorem i1CorrTPhiGt1_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTPhiGt1.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrPhiGt 1 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTPhiGt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF1_eq hg]
  simp only [i1CorrPhiGt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrELt 0`. -/
def i1CorrTELt0 : List GRow :=
  [i1CorrRow 6 i1CorrF5 i1CorrELtT0_1]

theorem i1CorrTELt0_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTELt0.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrELt 0 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTELt0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF5_eq hg]
  simp only [i1CorrELt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrELt 1`. -/
def i1CorrTELt1 : List GRow :=
  [i1CorrRow 6 i1CorrF5 i1CorrELtT1_1]

theorem i1CorrTELt1_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTELt1.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrELt 1 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTELt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF5_eq hg]
  simp only [i1CorrELt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrELt 2`. -/
def i1CorrTELt2 : List GRow :=
  [i1CorrRow 6 i1CorrF5 i1CorrELtT2_1]

theorem i1CorrTELt2_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTELt2.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrELt 2 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTELt2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF5_eq hg]
  simp only [i1CorrELt]
  push_cast
  field_simp
  try ring

/-- The table of `i1CorrELt 3`. -/
def i1CorrTELt3 : List GRow :=
  [i1CorrRow 6 i1CorrF5 i1CorrELtT3_1]

theorem i1CorrTELt3_eq (g : ℝ) (hg : 0 < g) :
    (i1CorrTELt3.map fun t => gRowFun i1CorrKer i1CorrKap t g).sum = i1CorrELt 3 g := by
  have h1 : g + 1 ≠ 0 := by positivity
  have h2 : 2 * g + 1 ≠ 0 := by positivity
  simp only [i1CorrTELt3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [i1CorrRow_eq _ _ (by decide), i1CorrF5_eq hg]
  simp only [i1CorrELt]
  push_cast
  field_simp
  try ring

end QED.ThreeLoopE

end
