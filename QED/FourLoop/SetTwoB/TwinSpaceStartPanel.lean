/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartPanelData
public import QED.FourLoop.SetTwoB.TwinSpaceStartValue
public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The start values at `s = 4/3`: the integer lists are the system

`panel_matrix`: the lists `panelDen`, `panelNum` give the matrix of the system for the sixteen
functions and the forty integrals. `wide_system` is the system in the form which the tests of the
panels use.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open Tele Rows
open QED.Quadrature.Residual (lval gmat lval_nil lval_cons)

variable {t : ℝ}

theorem root_base : root base = 1 / 3 := by
  rw [root, phi_base]; norm_num

theorem panelDen_eq (t : ℝ) : lval panelDen t =
    8 * t ^ 2 * (t + 4) ^ 2 * (3 * t - 4) * (3 * t + 16) * (9 * t ^ 2 + 48 * t + 256) := by
  simp only [panelDen, lval_cons, lval_nil]; push_cast; ring

/-! ### The factors at `x = 1/3` -/

theorem factor₁ : val₂ (1 / 3) t [[1], [-1]] = 2 / 3 := by
  simp only [val₂, val₁]; push_cast; ring

theorem factor₆ : val₂ (1 / 3) t [[0, 1]] = t := by
  simp only [val₂, val₁]; push_cast; ring

theorem factor₇ : val₂ (1 / 3) t [[4, 1]] = t + 4 := by
  simp only [val₂, val₁]; push_cast; ring

theorem factor₈ : val₂ (1 / 3) t [[-1], [2, 1], [-1]] = (3 * t - 4) / 9 := by
  simp only [val₂, val₁]; push_cast; ring

theorem factor₉ : val₂ (1 / 3) t [[1], [2, 1], [1]] = (3 * t + 16) / 9 := by
  simp only [val₂, val₁]; push_cast; ring

theorem factor₁₀ : val₂ (1 / 3) t [[1], [4, -2], [6, 12, 1], [4, -2], [1]] =
    (9 * t ^ 2 + 48 * t + 256) / 81 := by
  simp only [val₂, val₁]; push_cast; ring

/-! ### The entries -/

set_option hygiene false in
/-- One entry: the fraction at `x = 1/3` is the quotient of the lists. -/
macro "entry" : tactic => `(tactic| (
  have h₁ : 3 * t - 4 ≠ 0 := by linarith
  have h₂ : t ≠ 0 := by linarith
  have h₃ : t + 4 ≠ 0 := by linarith
  have h₄ : 3 * t + 16 ≠ 0 := by linarith
  have h₅ : 9 * t ^ 2 + 48 * t + 256 ≠ 0 := by have := sq_nonneg t; linarith
  have h₆ : 8 * t ^ 2 * (t + 4) ^ 2 * (3 * t - 4) * (3 * t + 16) *
      (9 * t ^ 2 + 48 * t + 256) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 h₂)) (pow_ne_zero 2 h₃)) h₁) h₄) h₅
  rw [panelDen_eq, eq_div_iff h₆]
  simp only [Frac.val, prodVal, low, factors, factor₁, factor₆, factor₇, factor₈, factor₉,
    factor₁₀, pow_zero, inv_one, one_mul, mul_one, pow_one]
  obtain ⟨z, hz⟩ : ∃ z, z = 3 * t - 4 := ⟨_, rfl⟩
  rw [← hz] at h₁ ⊢
  simp only [val₂, val₁, lval_cons, lval_nil]
  push_cast
  field_simp
  subst hz
  ring))

theorem entry_1_1 (ht : 4 / 3 < t) : Frac.val ⟨[[[2, 1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, -1048576, -393216, 385024, 263424, 69120, 9936, 648] t / lval panelDen t := by
  entry

theorem entry_2_1 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, -524288, 65536, 159744, 51840, 8640, 648] t / lval panelDen t := by
  entry

theorem entry_3_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_3_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[2, 1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, -1048576, -393216, 385024, 263424, 69120, 9936, 648] t / lval panelDen t := by
  entry

theorem entry_4_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [-4, -4], [1]]], 1, [0, 0, 0, 0, 0, 0, 2, 0,
    1]⟩ (1 / 3) t =
    lval [-1048576, -7208960, -5840896, -2083584, -418176, -48816, -2592] t / lval panelDen t := by
  entry

theorem entry_4_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 1572864, 1376256, 503808, 102528, 12096, 648] t / lval panelDen t := by
  entry

theorem entry_4_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [2, 3], [1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 8388608, 12058624, 6815744, 2058240, 372096, 39744, 1944] t / lval panelDen t := by
  entry

theorem entry_4_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 4718592, 4128768, 1511424, 307584, 36288, 1944] t / lval panelDen t := by
  entry

theorem entry_5_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [2, 7], [6, 8, 6], [2, 7], [-1]]], 1,
    [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [196608, 1867776, 1553664, 501120, 72144, 3888] t / lval panelDen t := by
  entry

theorem entry_5_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [1], [-1, -2], [-4, -3, 1], [-1, -2], [1]]],
    1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [0, 98304, -466944, -296832, -44352, 2376, 648] t / lval panelDen t := by
  entry

theorem entry_5_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [1, -2], [-5, -6, 1], [-10, -24, -11], [-5,
    -6, 1], [1, -2], [1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [0, 524288, -3080192, -2707456, -822912, -106560, -4968] t / lval panelDen t := by
  entry

theorem entry_5_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [-3], [-6, -9], [-3]]], 1, [0, 0, 0, 0, 0,
    0, 1, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [0, -884736, -1105920, -480384, -88128, -5832] t / lval panelDen t := by
  entry

theorem entry_6_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [0, -2], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, -5242880, -7733248, -4431872, -1349376, -245376, -26352,
      -1296] t / lval panelDen t := by
  entry

theorem entry_6_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [1]]], 1, [0, 0, 0, 0, 0, 0, 0, 0,
    1]⟩ (1 / 3) t =
    lval [0, 0, 1572864, 1376256, 503808, 102528, 12096, 648] t / lval panelDen t := by
  entry

theorem entry_6_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[3], [-2, 1], [3]]], 1, [0, 0, 0, 0, 0, 0, 0, 0,
    1]⟩ (1 / 3) t =
    lval [0, 0, 12582912, 12582912, 5406720, 1324032, 199296, 17280, 648] t / lval panelDen t := by
  entry

theorem entry_6_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [-2, 2], [1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 2097152, 4980736, 3424256, 1144320, 221184, 25056, 1296] t / lval panelDen t := by
  entry

theorem entry_7_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [-5, -3], [5, 2, -1], [-1, 1]]], 1, [0, 1, 0,
    0, 0, 0, 2, 1, 1]⟩ (1 / 3) t =
    lval [-262144, -1474560, -1058816, -344256, -64368, -6912, -324] t / lval panelDen t := by
  entry

theorem entry_7_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [3, 1], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, -131072, 311296, 224256, 61344, 9288, 648] t / lval panelDen t := by
  entry

theorem entry_7_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [6, 5], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1048576, 2621440, 1400832, 347904, 49248, 3240] t / lval panelDen t := by
  entry

theorem entry_7_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1179648, 737280, 193536, 28512, 1944] t / lval panelDen t := by
  entry

theorem entry_7_7 (ht : 4 / 3 < t) : Frac.val ⟨[[[-2]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, -131072, -319488, -103680, -17280, -1296] t / lval panelDen t := by
  entry

theorem entry_8_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[3], [-8, -6], [3]]], 1, [0, 0, 0, 0, 0, 0, 2, 1,
    1]⟩ (1 / 3) t =
    lval [786432, -1867776, -1345536, -368064, -55728, -3888] t / lval panelDen t := by
  entry

theorem entry_8_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [3, 1], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, -131072, 311296, 224256, 61344, 9288, 648] t / lval panelDen t := by
  entry

theorem entry_8_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [6, 5], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1048576, 2621440, 1400832, 347904, 49248, 3240] t / lval panelDen t := by
  entry

theorem entry_8_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1179648, 737280, 193536, 28512, 1944] t / lval panelDen t := by
  entry

theorem entry_8_8 (ht : 4 / 3 < t) : Frac.val ⟨[[[-2]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, -131072, -319488, -103680, -17280, -1296] t / lval panelDen t := by
  entry

theorem entry_9_0 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [4], [-20, -5, 1], [16, -19, -13, -1], [-20,
    -3, 2], [4, -1]]], 2, [0, 2, 0, 0, 0, 0, 2, 1, 1, 1]⟩ (1 / 3) t =
    lval [-393216, -1142784, -715008, -223632, -41796, -4536, -243] t / lval panelDen t := by
  entry

theorem entry_9_1 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [3, 1], [1]]], 2, [0, 2, 0, 0, 0, 0, 2, 1,
    0, 1]⟩ (1 / 3) t =
    lval [-122880, 1536, 41760, 15552, 2754, 243] t / lval panelDen t := by
  entry

theorem entry_9_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [9, 2], [-12, -7, -1], [9, 2], [-1]]],
    1, [0, 2, 0, 0, 0, 0, 1, 1, 1, 1]⟩ (1 / 3) t =
    lval [0, 491520, 196608, -23040, -21384, -4698, -486] t / lval panelDen t := by
  entry

theorem entry_9_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [20, 8], [-22, -8, 1], [20, 8], [-1]]],
    1, [0, 2, 0, 0, 0, 0, 1, 1, 1, 1]⟩ (1 / 3) t =
    lval [0, 1966080, 1892352, 668160, 126144, 13608, 486] t / lval panelDen t := by
  entry

theorem entry_9_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [3]]], 1, [0, 2, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 884736, 552960, 145152, 21384, 1458] t / lval panelDen t := by
  entry

theorem entry_9_7 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 98304, -30720, -24192, -5184, -648] t / lval panelDen t := by
  entry

theorem entry_9_9 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1]]], 1, [0, 0, 0, 0, 0, 0, 1]⟩ (1 / 3) t =
    lval [0, 2097152, 262144, -704512, -367104, -86400, -11232, -648] t / lval panelDen t := by
  entry

theorem entry_10_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [-4, -4], [1]]], 1, [0, 0, 0, 0, 0, 0, 2, 0,
    1]⟩ (1 / 3) t =
    lval [-1048576, -7208960, -5840896, -2083584, -418176, -48816, -2592] t / lval panelDen t := by
  entry

theorem entry_10_4 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_10_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[-2, -1], [8, 5, 1], [-2, -1]]], 1, [0, 0, 0, 0,
    0, 0, 1, 1, 1]⟩ (1 / 3) t =
    lval [0, 524288, 983040, 888832, 365952, 81216, 10584, 648] t / lval panelDen t := by
  entry

theorem entry_10_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [2, 3], [1]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 8388608, 12058624, 6815744, 2058240, 372096, 39744, 1944] t / lval panelDen t := by
  entry

theorem entry_10_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 4718592, 4128768, 1511424, 307584, 36288, 1944] t / lval panelDen t := by
  entry

theorem entry_11_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [2, 7], [6, 8, 6], [2, 7], [-1]]], 1,
    [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [196608, 1867776, 1553664, 501120, 72144, 3888] t / lval panelDen t := by
  entry

theorem entry_11_5 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_11_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [1], [-1, -2], [-4, -3, 1], [-1, -2], [1]]],
    1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [0, 98304, -466944, -296832, -44352, 2376, 648] t / lval panelDen t := by
  entry

theorem entry_11_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[2], [0, -3, 1], [-18, -52, -20, -2], [-32, -34,
    -6, 5, 1], [-18, -52, -20, -2], [0, -3, 1], [2]]], 1, [0, 0, 0, 0, 0, 0, 1, 1, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, -524288, -3473408, -2322432, -559488, -37440, 4968, 648] t / lval panelDen t := by
  entry

theorem entry_11_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [-3], [-6, -9], [-3]]], 1, [0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 1]⟩ (1 / 3) t =
    lval [0, -884736, -1105920, -480384, -88128, -5832] t / lval panelDen t := by
  entry

theorem entry_12_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [0, -2], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1,
    0, 1]⟩ (1 / 3) t =
    lval [0, -5242880, -7733248, -4431872, -1349376, -245376, -26352,
      -1296] t / lval panelDen t := by
  entry

theorem entry_12_6 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_12_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [1]]], 1, [0, 0, 0, 0, 0, 0, 0, 0,
    1]⟩ (1 / 3) t =
    lval [0, 0, 1572864, 1376256, 503808, 102528, 12096, 648] t / lval panelDen t := by
  entry

theorem entry_12_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[3], [-2, 1], [3]]], 1, [0, 0, 0, 0, 0, 0, 0, 0,
    1]⟩ (1 / 3) t =
    lval [0, 0, 12582912, 12582912, 5406720, 1324032, 199296, 17280, 648] t / lval panelDen t := by
  entry

theorem entry_12_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[2], [-4, 10, 3], [2]]], 1, [0, 0, 0, 0, 0, 0,
    1, 1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, 4587520, 3809280, 1407744, 290304, 34992, 1944] t / lval panelDen t := by
  entry

theorem entry_13_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[1], [-5, -3], [5, 2, -1], [-1, 1]]], 1, [0, 1,
    0, 0, 0, 0, 2, 1, 1]⟩ (1 / 3) t =
    lval [-262144, -1474560, -1058816, -344256, -64368, -6912, -324] t / lval panelDen t := by
  entry

theorem entry_13_7 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_13_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [3, 1], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1,
    1, 1]⟩ (1 / 3) t =
    lval [0, -131072, 311296, 224256, 61344, 9288, 648] t / lval panelDen t := by
  entry

theorem entry_13_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [6, 5], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1,
    1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, 2621440, 1400832, 347904, 49248, 3240] t / lval panelDen t := by
  entry

theorem entry_13_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1179648, 737280, 193536, 28512, 1944] t / lval panelDen t := by
  entry

theorem entry_13_13 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, [0, 0, 0, 0, 0, 0, 0, 1]⟩ (1 / 3) t =
    lval [0, 0, -524288, 65536, 159744, 51840, 8640, 648] t / lval panelDen t := by
  entry

theorem entry_14_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[3], [-8, -6], [3]]], 1, [0, 0, 0, 0, 0, 0, 2, 1,
    1]⟩ (1 / 3) t =
    lval [786432, -1867776, -1345536, -368064, -55728, -3888] t / lval panelDen t := by
  entry

theorem entry_14_8 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_14_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [3, 1], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1,
    1, 1]⟩ (1 / 3) t =
    lval [0, -131072, 311296, 224256, 61344, 9288, 648] t / lval panelDen t := by
  entry

theorem entry_14_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[-1], [6, 5], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1,
    1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, 2621440, 1400832, 347904, 49248, 3240] t / lval panelDen t := by
  entry

theorem entry_14_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [3]]], 1, [0, 0, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 1179648, 737280, 193536, 28512, 1944] t / lval panelDen t := by
  entry

theorem entry_14_14 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, [0, 0, 0, 0, 0, 0, 0, 1]⟩ (1 / 3) t =
    lval [0, 0, -524288, 65536, 159744, 51840, 8640, 648] t / lval panelDen t := by
  entry

theorem entry_15_2 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [3, 1], [1]]], 2, [0, 2, 0, 0, 0, 0, 1,
    0, 0, 1]⟩ (1 / 3) t =
    lval [0, -491520, -116736, 168576, 103968, 26568, 3726, 243] t / lval panelDen t := by
  entry

theorem entry_15_3 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [4], [-20, -5, 1], [16, -19, -13, -1], [-20,
    -3, 2], [4, -1]]], 2, [0, 2, 0, 0, 0, 0, 2, 1, 1, 1]⟩ (1 / 3) t =
    lval [-393216, -1142784, -715008, -223632, -41796, -4536, -243] t / lval panelDen t := by
  entry

theorem entry_15_9 (ht : 4 / 3 < t) : Frac.val ⟨[[[1]]], 1, []⟩ (1 / 3) t =
    lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t / lval panelDen t := by
  entry

theorem entry_15_10 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [9, 2], [-12, -7, -1], [9, 2], [-1]]],
    1, [0, 2, 0, 0, 0, 0, 1, 1, 1, 1]⟩ (1 / 3) t =
    lval [0, 491520, 196608, -23040, -21384, -4698, -486] t / lval panelDen t := by
  entry

theorem entry_15_11 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1], [20, 8], [-22, -8, 1], [20, 8],
    [-1]]], 1, [0, 2, 0, 0, 0, 0, 1, 1, 1, 1]⟩ (1 / 3) t =
    lval [0, 1966080, 1892352, 668160, 126144, 13608, 486] t / lval panelDen t := by
  entry

theorem entry_15_12 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [], [3]]], 1, [0, 2, 0, 0, 0, 0, 1, 1,
    1]⟩ (1 / 3) t =
    lval [0, 884736, 552960, 145152, 21384, 1458] t / lval panelDen t := by
  entry

theorem entry_15_13 (ht : 4 / 3 < t) : Frac.val ⟨[[[], [-1]]], 1, [0, 0, 0, 0, 0, 0, 1, 1, 0,
    1]⟩ (1 / 3) t =
    lval [0, 98304, -30720, -24192, -5184, -648] t / lval panelDen t := by
  entry

theorem entry_15_15 (ht : 4 / 3 < t) : Frac.val ⟨[[[-2]]], 1, [0, 0, 0, 0, 0, 0, 1, 1]⟩ (1 / 3) t =
    lval [0, 1048576, -131072, -319488, -103680, -17280, -1296] t / lval panelDen t := by
  entry

/-! ### The rows -/

theorem row_0 (j : Fin 16) : pick (1 / 3) t j (second 0) =
    lval ((panelNum.getD 0 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second0 = _
  simp only [pick, second0]
  fin_cases j <;> simp [panelNum]

theorem row_1 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 1) =
    lval ((panelNum.getD 1 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second1 = _
  simp only [pick, second1, entry_1_1 ht]
  fin_cases j <;> simp [panelNum]

theorem row_2 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 2) =
    lval ((panelNum.getD 2 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second2 = _
  simp only [pick, second2, entry_2_1 ht]
  fin_cases j <;> simp [panelNum]

theorem row_3 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 3) =
    lval ((panelNum.getD 3 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second3 = _
  simp only [pick, second3, entry_3_0 ht, entry_3_3 ht]
  fin_cases j <;> simp [panelNum]

theorem row_4 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 4) =
    lval ((panelNum.getD 4 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second4 = _
  simp only [pick, second4, entry_4_0 ht, entry_4_4 ht, entry_4_5 ht, entry_4_6 ht]
  fin_cases j <;> simp [panelNum]

theorem row_5 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 5) =
    lval ((panelNum.getD 5 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second5 = _
  simp only [pick, second5, entry_5_0 ht, entry_5_4 ht, entry_5_5 ht, entry_5_6 ht]
  fin_cases j <;> simp [panelNum]

theorem row_6 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 6) =
    lval ((panelNum.getD 6 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second6 = _
  simp only [pick, second6, entry_6_0 ht, entry_6_4 ht, entry_6_5 ht, entry_6_6 ht]
  fin_cases j <;> simp [panelNum]

theorem row_7 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 7) =
    lval ((panelNum.getD 7 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second7 = _
  simp only [pick, second7, entry_7_0 ht, entry_7_4 ht, entry_7_5 ht, entry_7_6 ht, entry_7_7 ht]
  fin_cases j <;> simp [panelNum]

theorem row_8 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 8) =
    lval ((panelNum.getD 8 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second8 = _
  simp only [pick, second8, entry_8_0 ht, entry_8_4 ht, entry_8_5 ht, entry_8_6 ht, entry_8_8 ht]
  fin_cases j <;> simp [panelNum]

theorem row_9 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 9) =
    lval ((panelNum.getD 9 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second9 = _
  simp only [pick, second9, entry_9_0 ht, entry_9_1 ht, entry_9_4 ht, entry_9_5 ht, entry_9_6 ht,
    entry_9_7 ht, entry_9_9 ht]
  fin_cases j <;> simp [panelNum]

theorem row_10 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 10) =
    lval ((panelNum.getD 10 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second10 = _
  simp only [pick, second10, entry_10_3 ht, entry_10_4 ht, entry_10_10 ht, entry_10_11 ht,
    entry_10_12 ht]
  fin_cases j <;> simp [panelNum]

theorem row_11 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 11) =
    lval ((panelNum.getD 11 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second11 = _
  simp only [pick, second11, entry_11_3 ht, entry_11_5 ht, entry_11_10 ht, entry_11_11 ht,
    entry_11_12 ht]
  fin_cases j <;> simp [panelNum]

theorem row_12 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 12) =
    lval ((panelNum.getD 12 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second12 = _
  simp only [pick, second12, entry_12_3 ht, entry_12_6 ht, entry_12_10 ht, entry_12_11 ht,
    entry_12_12 ht]
  fin_cases j <;> simp [panelNum]

theorem row_13 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 13) =
    lval ((panelNum.getD 13 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second13 = _
  simp only [pick, second13, entry_13_3 ht, entry_13_7 ht, entry_13_10 ht, entry_13_11 ht,
    entry_13_12 ht, entry_13_13 ht]
  fin_cases j <;> simp [panelNum]

theorem row_14 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 14) =
    lval ((panelNum.getD 14 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second14 = _
  simp only [pick, second14, entry_14_3 ht, entry_14_8 ht, entry_14_10 ht, entry_14_11 ht,
    entry_14_12 ht, entry_14_14 ht]
  fin_cases j <;> simp [panelNum]

theorem row_15 (ht : 4 / 3 < t) (j : Fin 16) : pick (1 / 3) t j (second 15) =
    lval ((panelNum.getD 15 []).getD j []) t / lval panelDen t := by
  change pick (1 / 3) t j second15 = _
  simp only [pick, second15, entry_15_2 ht, entry_15_3 ht, entry_15_9 ht, entry_15_10 ht,
    entry_15_11 ht, entry_15_12 ht, entry_15_13 ht, entry_15_15 ht]
  fin_cases j <;> simp [panelNum]

theorem step_list (ht : 4 / 3 < t) (c j : Fin 16) : stepMatrix t c j =
    lval ((panelNum.getD c []).getD j []) t / lval panelDen t := by
  change pick (root base) t j (second c) = _
  rw [root_base]
  fin_cases c
  · exact row_0 j
  · exact row_1 ht j
  · exact row_2 ht j
  · exact row_3 ht j
  · exact row_4 ht j
  · exact row_5 ht j
  · exact row_6 ht j
  · exact row_7 ht j
  · exact row_8 ht j
  · exact row_9 ht j
  · exact row_10 ht j
  · exact row_11 ht j
  · exact row_12 ht j
  · exact row_13 ht j
  · exact row_14 ht j
  · exact row_15 ht j

/-- The quotients of the powers in the forms. -/
theorem power_list (ht : 4 / 3 < t) (k : Fin 40) : ∀ j : Fin 16, formRow k t j =
    lval ((panelNum.getD (16 + k) []).getD j []) t / lval panelDen t := by
  have h₁ : 0 < 3 * t - 4 := by linarith
  have h₂ : 0 < t := by linarith
  have h₃ : 0 < 3 * t + 16 := by linarith
  have h₄ : 0 < t + 4 := by linarith
  have e₁ : base + t + 4 = (3 * t + 16) / 3 := by rw [base]; ring
  have e₂ : t - base = (3 * t - 4) / 3 := by rw [base]; ring
  have a₁ : 1 / t = lval [0, -2097152, -262144, 704512, 367104, 86400, 11232, 648] t /
      lval panelDen t := by
    rw [div_eq_div_iff h₂.ne' (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have a₂ : 1 / (t + 4) = lval [0, 0, -524288, 65536, 159744, 51840, 8640, 648] t /
      lval panelDen t := by
    rw [div_eq_div_iff h₄.ne' (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have a₃ : 1 / (base + t + 4) = lval [0, 0, -393216, 24576, 127488, 44928, 7776,
      648] t / lval panelDen t := by
    rw [e₁, div_eq_div_iff (by positivity) (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have a₄ : 1 / (t - base) = lval [0, 0, 1572864, 1376256, 503808, 102528, 12096,
      648] t / lval panelDen t := by
    rw [e₂, div_eq_div_iff (by positivity) (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have a₅ : 1 / (t + 4) ^ 2 = lval [0, 0, -131072, 49152, 27648, 6048,
      648] t / lval panelDen t := by
    rw [div_eq_div_iff (by positivity) (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have a₆ : 1 = lval [0, 0, -2097152, -262144, 704512, 367104, 86400, 11232,
      648] t / lval panelDen t := by
    rw [eq_div_iff (by rw [panelDen_eq]; positivity), panelDen_eq]
    simp only [lval_cons, lval_nil]; push_cast; ring
  have row {c : Fin 16} {l : List ℤ} {v : ℝ} (hv : v = lval l t / lval panelDen t) (j : Fin 16) :
      (Pi.single c v : Fin 16 → ℝ) j = lval (if j = c then l else []) t / lval panelDen t := by
    by_cases h : j = c
    · subst h; simpa using hv
    · simp [h]
  intro j
  rw [formRow]
  have hk : ∀ k : Fin 40, ∀ j : Fin 16, (panelNum.getD (16 + k) []).getD j [] =
      if j = (shape k).1 then (![[0, 0, -2097152, -262144, 704512, 367104, 86400, 11232, 648], [],
      [], [], [0, -2097152, -262144, 704512, 367104, 86400, 11232, 648], [], [], [0, 0, -524288,
      65536, 159744, 51840, 8640, 648], [0, 0, -131072, 49152, 27648, 6048, 648], [0, 0, -393216,
      24576, 127488, 44928, 7776, 648], [0, 0, 1572864, 1376256, 503808, 102528, 12096, 648], []] :
        Fin 12 → List ℤ) (shape k).2 else [] := by decide +kernel
  rw [hk]
  refine row ?_ j
  have hp : (shape k).2 = 0 ∨ (shape k).2 = 4 ∨ (shape k).2 = 7 ∨ (shape k).2 = 8 ∨
      (shape k).2 = 9 ∨ (shape k).2 = 10 := by revert k; decide
  rcases hp with h | h | h | h | h | h <;> rw [h]
  · exact a₆
  · exact a₁
  · exact a₂
  · exact a₅
  · exact a₃
  · exact a₄

theorem panel_short : ∀ i j : Fin 56, 16 ≤ (j : ℕ) → (panelNum.getD i []).getD j [] = [] := by
  decide +kernel

/-- **The integer lists are the system** for the sixteen functions and the forty integrals. -/
theorem panel_matrix (ht : 4 / 3 < t) (i j : Fin 56) :
    gmat panelDen panelNum t i j = wideMatrix t i j := by
  rw [gmat]
  refine Fin.addCases (m := 16) (n := 40) (fun c => ?_) (fun k => ?_) i <;>
    refine Fin.addCases (m := 16) (n := 40) (fun j => ?_) (fun j => ?_) j
  · simp only [wideMatrix, Fin.append_left]; exact (step_list ht c j).symm
  · simp only [wideMatrix, Fin.append_left, Fin.append_right]
    rw [panel_short _ _ (by simp)]; simp
  · simp only [wideMatrix, Fin.append_left, Fin.append_right]; exact (power_list ht k j).symm
  · simp only [wideMatrix, Fin.append_right]
    rw [panel_short _ _ (by simp)]; simp

/-- **The system for the panels.** -/
theorem wide_system {T : ℝ} (hT : base < T) (ht : base < t) :
    HasDerivAt (wide T) (fun i => ∑ j, gmat panelDen panelNum t i j * wide T t j) t := by
  simp only [panel_matrix ht]
  exact wide_deriv hT ht

end
end QED.ChainPilot.Twin.Space.Start
end
