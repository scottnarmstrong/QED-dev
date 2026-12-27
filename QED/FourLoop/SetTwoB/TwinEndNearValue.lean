/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndNearMatch
public import QED.FourLoop.SetTwoB.TwinEndNearRow
public import QED.FourLoop.SetTwoB.TwinEndNearStart
public import QED.FourLoop.SetTwoB.TwinSpaceValue
import QED.FourLoop.SetTwoB.TwinEndNearStartTest
import QED.FourLoop.SetTwoB.TwinEndNearTests
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The end point `u = 1`: the value of the integral

The integral of the integrand over `63 / 64 ≤ u < 1`, from the finite tests of the data for the
end point. The only hypothesis is that the fifty-four functions at `u = 63 / 64` are close to the
rational numbers `startValues`.

* `near_integral`: the integral, with the errors of the start values as in the data.
* `near_end`: the same in the form of the results of the panels.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndNear
open QED.Quadrature QED.Quadrature.Residual QED.Quadrature.RegularEnd
open QED.Quadrature.RegularEnd.Check Matrix Real Set MeasureTheory
open Space.Path (pathFun pathDen pathNum readDen readNum readPart)
open Space.Value (density high_deriv high_integral high_row)

noncomputable section

/-! ### The system -/

theorem place_eq (y : ℝ) : (((64 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * y) / ((64 : ℕ) : ℝ) =
    1 - 1 / 64 * y := by push_cast; ring

theorem quotient_eq {y f T : ℝ} (hy : 0 < y) (hf : 0 < f) (hT : 0 < T) {D N p q : ℝ}
    (h₀ : f * (T * q) = y ^ 7 * D) (h₁ : f * (T * p) = -(64 * N)) :
    (D * y ^ 6)⁻¹ * N = -(1 / 64 * y * (p / q)) := by
  have hD : D = f * T * q / y ^ 7 := by rw [eq_div_iff (by positivity)]; linarith
  have hN : N = -(f * T * p / 64) := by linarith
  rw [hD, hN]
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · field_simp

theorem system_eq {y : ℝ} (hy : 0 < y) : data.mA y = Matrix.of fun i j : Fin 54 =>
    -(1 / 64 * y * gmat pathDen pathNum (1 - 1 / 64 * y) i j) := by
  refine Matrix.ext fun (i j : Fin 54) => ?_
  have h₀ := agreeMoved_eval (by norm_num) (by norm_num) den_match y
  have h₁ := agreeMoved_eval (by norm_num) (by norm_num) (Data.block_sound num_match
      (Nat.zero_le (i : ℕ))
    (by rw [zero_add]; exact i.2) (Nat.zero_le (j : ℕ)) (by rw [zero_add]; exact j.2)) y
  have e : data.mA y i j = (Polynomial.aeval y (poly 217 data.D) * y ^ 6)⁻¹ *
      Polynomial.aeval y (poly 217 (nth nil (nth [] data.N j) i)) := rfl
  have e' : gmat pathDen pathNum (1 - 1 / 64 * y) i j =
      lval (entryAt pathNum i j) (1 - 1 / 64 * y) / lval pathDen (1 - 1 / 64 * y) := rfl
  change _ = -(1 / 64 * y * gmat pathDen pathNum (1 - 1 / 64 * y) i j)
  rw [e, e']
  rw [place_eq] at h₀ h₁
  generalize Polynomial.aeval y (poly 217 data.D) = D at *
  generalize Polynomial.aeval y (poly 217 (nth nil (nth [] data.N j) i)) = N at *
  generalize lval pathDen (1 - 1 / 64 * y) = q at *
  generalize lval (entryAt pathNum i j) (1 - 1 / 64 * y) = p at *
  simp only [lval_cons, lval_nil] at h₀ h₁
  push_cast at h₀ h₁
  have hT : (0 : ℝ) < 64 ^ 31 := by positivity
  generalize (64 : ℝ) ^ 31 = T at *
  exact quotient_eq hy (f := 8192 + 1600 * y + 150 * y ^ 2) (by positivity) hT
    (by linear_combination h₀) (by linear_combination -h₁)

/-! ### The integrand -/

/-- The rest of the Taylor series of `-log (1 - y / 64)`. -/
def rest (y : ℝ) : ℝ :=
  -log (1 - 1 / 64 * y) - ∑ k ∈ Finset.range 61, (y / 64) ^ (k + 1) / (k + 1)

theorem rest_le {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) : |rest y| ≤ y ^ 62 / (63 * 2 ^ 366) := by
  have h₀ : |y / 64| = y / 64 := abs_of_pos (by linarith [hy.1])
  have h := abs_log_sub_add_sum_range_le (x := y / 64) (by rw [h₀]; linarith [hy.2]) 61
  have e : rest y =
      -((∑ k ∈ Finset.range 61, (y / 64) ^ (k + 1) / (k + 1)) + log (1 - y / 64)) := by
    rw [rest, show (1 : ℝ) - 1 / 64 * y = 1 - y / 64 by ring]; ring
  rw [e, abs_neg]
  refine h.trans ?_
  rw [h₀, div_pow, show (64 : ℝ) ^ (61 + 1) = 2 ^ 366 * 64 by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]]
  have hT : (0 : ℝ) < 2 ^ 366 := by positivity
  generalize (2 : ℝ) ^ 366 = T at *
  rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (by linarith [hy.2])) (by positivity)]
  have h₁ : (0 : ℝ) < y ^ 62 * T := by have := hy.1; positivity
  nlinarith [mul_le_mul_of_nonneg_left hy.2 h₁.le]

/-- The remainder of the rows. -/
def remainder (_ : ℕ) (y : ℝ) (i : Fin data.n) : ℝ :=
  (y ^ 16)⁻¹ * (readPart 1 i (1 - 1 / 64 * y) * rest y / 2 ^ 48)

/-- The common factor of numerators and denominator. -/
def extra (y : ℝ) : ℝ := 8192 + 1472 * y + 138 * y ^ 2

theorem read_den_eq (y : ℝ) : (denConst : ℝ) * (extra y *
    (64 ^ 30 * lval readDen (1 - 1 / 64 * y))) = y ^ 8 * Data.denR rowData y := by
  have h := agreeMoved_eval (by norm_num) (by norm_num) read_den_match y
  rw [place_eq] at h
  simp only [lval_cons, lval_nil] at h
  push_cast at h
  change _ = y ^ 8 * Polynomial.aeval y (poly 781 rowData.D)
  rw [extra]
  linear_combination h

theorem common_dvd : ∀ k < 61, (k + 1) ∣ common := by decide +kernel

theorem read_eq (y : ℝ) (i : Fin 54) : (numConst : ℝ) * (extra y * (64 ^ 30 * (common * 64 ^ 61 *
    (lval (entryAt readNum i 0) (1 - 1 / 64 * y) + lval (entryAt readNum i 1) (1 - 1 / 64 * y) *
      ∑ k ∈ Finset.range 61, (y / 64) ^ (k + 1) / (k + 1))))) =
    Polynomial.aeval y (poly 781 (nth nil (nth [] rowData.R 0) i)) := by
  have h₀ := all_sound read_match (Nat.zero_le (i : ℕ)) (by rw [zero_add]; exact i.2)
  have h := agreePair_eval (by norm_num) (by norm_num) h₀ y
  rw [place_eq, lval_logList (by norm_num) common_dvd] at h
  simp only [lval_cons, lval_nil] at h
  push_cast at h
  rw [extra]
  linear_combination h

theorem const_eq : (numConst : ℝ) * (common * 64 ^ 61) * 2 ^ 48 = rowData.sig * denConst := by
  have h : numConst * (common * 64 ^ 61) * 2 ^ 48 = rowData.sig * denConst := by decide +kernel
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℝ) h

theorem row_eq {S K V M y f T q p D R : ℝ} (hS : S ≠ 0) (hV : V ≠ 0) (hy : y ≠ 0) (hf : f ≠ 0)
    (hT : T ≠ 0) (hK : K * M * 2 ^ 48 = S * V) (hd : V * (f * (T * q)) = y ^ 8 * D)
    (hr : K * (f * (T * (M * p))) = R) : R / (S * D) = y ^ 8 * (p / q / 2 ^ 48) := by
  have hD : D = V * (f * (T * q)) / y ^ 8 := by rw [eq_div_iff (by positivity)]; linarith
  have hR : R = S * V / 2 ^ 48 * (f * T * p) := by rw [← hK, ← hr]; field_simp
  rw [hD, hR]
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · field_simp

theorem integrand_eq {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    1 / 64 * density (1 - 1 / 64 * y) / 2 ^ 42 =
      ∑ j : Fin 54, total rowData.rho rowData.K (data.fullR rowData (fun _ => 1) remainder) y j *
        pathFun (1 - 1 / 64 * y) j := by
  have hy₀ := hy.1
  have hS : (rowData.sig : ℝ) ≠ 0 := by
    exact_mod_cast (by decide +kernel : rowData.sig ≠ 0)
  have hV : (denConst : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : denConst ≠ 0)
  have hf : extra y ≠ 0 := by rw [extra]; positivity
  have key (i : Fin 54) : data.mR rowData 0 y i = y ^ 8 * ((readPart 0 i (1 - 1 / 64 * y) +
      readPart 1 i (1 - 1 / 64 * y) *
        ∑ k ∈ Finset.range 61, (y / 64) ^ (k + 1) / (k + 1)) / 2 ^ 48) := by
    have e : data.mR rowData 0 y i =
        Polynomial.aeval y (poly 781 (nth nil (nth [] rowData.R 0) i)) /
          (rowData.sig * Data.denR rowData y) := rfl
    have r₀ : readPart 0 i (1 - 1 / 64 * y) =
      lval (entryAt readNum i 0) (1 - 1 / 64 * y) / lval readDen (1 - 1 / 64 * y) := rfl
    have r₁ : readPart 1 i (1 - 1 / 64 * y) =
      lval (entryAt readNum i 1) (1 - 1 / 64 * y) / lval readDen (1 - 1 / 64 * y) := rfl
    rw [e, row_eq hS hV hy₀.ne' hf (by positivity : (64 : ℝ) ^ 30 ≠ 0) const_eq (read_den_eq y)
      (read_eq y i), r₀, r₁]
    ring
  have ht (j : Fin 54) :
      total rowData.rho rowData.K (data.fullR rowData (fun _ => 1) remainder) y j =
        (y ^ 8)⁻¹ * (data.mR rowData 0 y j + y ^ 24 * remainder 0 y j) := by
    have e₀ : total rowData.rho rowData.K (data.fullR rowData (fun _ => 1) remainder) y j =
        y ^ (-((8 : ℕ) : ℝ)) * (∑ k ∈ Finset.range 1,
          log y ^ k • (∑ a ∈ Finset.range 1, (1 : ℝ) • data.mR rowData (a * 1 + k) y +
            y ^ 24 • remainder k y)) j := rfl
    rw [e₀, Finset.sum_range_one, Finset.sum_range_one, rpow_neg hy₀.le, rpow_natCast, pow_zero,
      one_smul, one_smul]
    rfl
  rw [high_row (by norm_num) (by norm_num) hy, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : -log (1 - 1 / 64 * y) =
      ∑ k ∈ Finset.range 61, (y / 64) ^ (k + 1) / (k + 1) + rest y := by rw [rest]; ring
  have h₂ : remainder 0 y j =
      (y ^ 16)⁻¹ * (readPart 1 j (1 - 1 / 64 * y) * rest y / 2 ^ 48) := rfl
  rw [ht, key, h₂, h₁]
  field_simp
  ring

/-! ### The remainder of the rows -/

theorem term_le {y V f T D m B p q r A : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (hV : 0 < V) (hf : 0 < f)
    (hf' : f ≤ B) (hT : 0 < T) (hm : 0 < m) (hD : m ≤ D) (hd : V * (f * (T * q)) = y ^ 8 * D)
    (hp : |p| ≤ A) {E : ℝ} (hE : 0 < E) (hr : |r| ≤ y ^ 62 / E) :
    |(y ^ 16)⁻¹ * (p / q * r / 2 ^ 48)| ≤ V * B * T / (m * E * 2 ^ 48) * A := by
  have hy₀ := hy.1
  have hD₀ := hm.trans_le hD
  have hA := (abs_nonneg p).trans hp
  have hB := hf.trans_le hf'
  have hq : q = y ^ 8 * D / (V * (f * T)) := by rw [eq_div_iff (by positivity)]; linarith
  have hq₀ : 0 < q := by rw [hq]; positivity
  have h₁ : (q)⁻¹ ≤ V * B * T / (m * y ^ 8) := by
    rw [hq, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc V * (f * T) * (m * y ^ 8) ≤ V * (B * T) * (D * y ^ 8) := by gcongr
      _ = _ := by ring
  rw [abs_mul, abs_div, abs_mul, abs_div, abs_of_pos hq₀, abs_of_pos (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48), div_eq_mul_inv |p| q]
  calc (y ^ 16)⁻¹ * (|p| * q⁻¹ * |r| / 2 ^ 48)
      ≤ (y ^ 16)⁻¹ * (A * (V * B * T / (m * y ^ 8)) * (y ^ 62 / E) / 2 ^ 48) := by gcongr
    _ = V * B * T / (m * E * 2 ^ 48) * A * y ^ 38 := by field_simp
    _ ≤ V * B * T / (m * E * 2 ^ 48) * A * 1 := by
        gcongr; exact pow_le_one₀ hy₀.le hy.2
    _ = _ := mul_one _

theorem remainder_le {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (k : ℕ) :
    ∑ i, |remainder k y i| * data.rv i ≤ 2 ^ 17 := by
  have hy₀ := hy.1
  obtain ⟨hD, hm, -, -⟩ := Data.norm_facts passedRow passed.width
  have hV : (0 : ℝ) < denConst := by exact_mod_cast (by decide +kernel : 0 < denConst)
  have hu : |1 - 1 / 64 * y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.2]
  have hf : extra y ≤ 9802 := by
    rw [extra]; nlinarith [hy.2, pow_le_one₀ (n := 2) hy₀.le hy.2]
  have h₁ (i : Fin 54) : |remainder k y i| ≤ denConst * 9802 * 64 ^ 30 /
      ((rowData.d - bound rowData.nD rowData.eD : ℝ) * (63 * 2 ^ 366) * 2 ^ 48) *
        (norm1 (entryAt readNum i 1) : ℕ) :=
    term_le hy hV (by rw [extra]; positivity) hf (by positivity) hm (hD y hy) (read_den_eq y)
      (abs_lval_le _ hu) (by positivity) (rest_le hy)
  have h₂ : bound rowData.nD rowData.eD ≤ rowData.d := by
    have : (bound rowData.nD rowData.eD : ℝ) ≤ rowData.d := by linarith
    exact_mod_cast this
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true tail_test)
  rw [natSum_eq] at h₃
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_sub h₂, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sum] at h₃
  have h₄ : ∑ i : Fin 54, |remainder k y i| * data.rv i ≤ denConst * 9802 * 64 ^ 30 /
      ((rowData.d - bound rowData.nD rowData.eD : ℝ) * (63 * 2 ^ 366) * 2 ^ 48) *
        ∑ i ∈ Finset.range 54, (norm1 (entryAt readNum i 1) : ℝ) * data.vn i := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => (denConst * 9802 * 64 ^ 30 / ((rowData.d - bound rowData.nD rowData.eD : ℝ) *
        (63 * 2 ^ 366) * 2 ^ 48) * ((norm1 (entryAt readNum i 1) : ℝ) * data.vn i))) 54]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁ i) (Nat.cast_nonneg _)
  refine h₄.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : (2 : ℝ) ^ 366 = 2 ^ 186 * 64 ^ 30 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
  have e' : (2 : ℝ) ^ 234 = 2 ^ 186 * 2 ^ 48 := by rw [← pow_add]
  rw [e'] at h₃
  rw [e]
  have h₅ : (0 : ℝ) < 64 ^ 30 := by positivity
  generalize (64 : ℝ) ^ 30 = T at *
  generalize (2 : ℝ) ^ 186 = T' at *
  have h₆ := mul_le_mul_of_nonneg_left h₃ h₅.le
  refine le_trans (le_of_eq ?_) (h₆.trans (le_of_eq ?_)) <;> ring

/-! ### The constants -/

theorem powers : (2 : ℝ) ^ 301 = 2 ^ 200 * 2 ^ 101 ∧ (2 : ℝ) ^ 337 = 2 ^ 200 * 2 ^ 137 ∧
    (2 : ℝ) ^ 482 = 2 ^ 200 * 2 ^ 200 * 2 ^ 82 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [← pow_add]

theorem fields : data.k = 41 ∧ data.r = 6 ∧ data.p = 6 ∧ data.h = 16 ∧ data.sq = 2 ∧
    data.tL = 2 ∧ data.tG = 178 ∧ data.tW = 164 ∧ rowData.rho = 8 ∧ rowData.pole = 4 ∧
    rowData.K = 1 ∧ rowData.C = 1 ∧ rowData.g = 24 ∧ rowData.tQ = 301 ∧ rowData.tE = 16 ∧
    start.P = 320 ∧ start.tS = 482 ∧ start.tB = 337 ∧ start.Q = 250 ∧ start.lo = 0 ∧
    start.top = 19 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

theorem theta_eq : data.theta = 1 / 2 := by
  rw [Data.theta, show data.tL = 2 from rfl]; norm_num

theorem den_eq : (data.d : ℝ) = 27 * 2 ^ 176 ∧ (bound data.nD data.eD : ℝ) = 23 * 2 ^ 172 := by
  constructor
  · exact_mod_cast (by decide +kernel : data.d = 27 * 2 ^ 176)
  · exact_mod_cast (by decide +kernel : bound data.nD data.eD = 23 * 2 ^ 172)

/-! ### The value -/

/-- The approximate values of the fifty-four functions at `u = 63 / 64`. -/
def startValue (i : Fin 54) : ℚ := (nth zero startValues i).z / 2 ^ 320

/-- The errors allowed for these values. -/
def startError (i : Fin 54) : ℚ := (nth 0 startErrors i : ℕ) / 2 ^ 320

theorem start_cast (i : Fin 54) :
    (startValue i : ℝ) = ((nth zero startValues i).z : ℝ) / 2 ^ 320 := by
  rw [startValue]; push_cast; rfl

theorem error_cast (i : Fin 54) :
    (startError i : ℝ) = (nth 0 startErrors i : ℕ) / 2 ^ 320 := by
  rw [startError]; push_cast; rfl

/-- The rational value of the integral. -/
def nearValue : ℚ := 2 ^ 42 * 0xf9949b163d1911f0e801696a58754c8490e5065269243 / 2 ^ 250

theorem value_eq : (nth zero start.A 0).z = 0xf9949b163d1911f0e801696a58754c8490e5065269243 := by
  decide +kernel

/-- **The integral over `63 / 64 ≤ u < 1`.** -/
theorem near_integral
    (h : ∀ i, |pathFun (1 - 1 / 64) i - startValue i| ≤ startError i) :
    |(∫ y in Ioc (0 : ℝ) 1, 1 / 64 * density (1 - 1 / 64 * y)) - nearValue| ≤
      1 / 10 ^ 45 := by
  have hi := (high_integral (b := 1 / 64) (by norm_num) (by norm_num)).1
  have key := Data.value (d := data) (ρ := rowData) (σ := start) passed passedRow start_test
    value_test (t := 200) error_test (Z := fun y => pathFun (1 - 1 / 64 * y))
    (F := fun y => 1 / 64 * density (1 - 1 / 64 * y) / 2 ^ 42) (l := fun _ => 1)
    (P := remainder) (κ := 1 / (2 ^ 200 * 2 ^ 200 * 2 ^ 101)) (μ := 37 / 2)
    (M := 2 * 2 ^ 301) (N := 2 ^ 125) (H := 6 / 2 ^ 164) (px := 2 ^ 17) (ro := 1 * 2 ^ 301)
    (ep := 1 * (1 / 2 ^ 16) + 2 ^ 17) (T₃ := 4 * 2 ^ 301)
    (fun y hy => by
      rw [system_eq hy.1]
      exact (high_deriv (by norm_num) (by norm_num) hy).hasDerivWithinAt)
    (fun y hy => integrand_eq hy) (hi.div_const _) (fun _ => by simp)
    (fun y hy k _ => remainder_le hy k) (by positivity)
    (by decide +kernel) (fun j => ?_) ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ (by norm_num) ?_
    (by decide +kernel) ?_ ?_ ?_
  · have e : ∑ a ∈ Finset.range rowData.C,
        (1 : ℝ) * (((nth zero start.A a).z : ℝ) / 2 ^ start.Q) = nearValue / 2 ^ 42 := by
      rw [show rowData.C = 1 from rfl, show start.Q = 250 from rfl, Finset.sum_range_one,
        value_eq, nearValue]
      push_cast
      ring
    rw [integral_div, e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 42),
      div_le_iff₀ (by positivity)] at key
    refine key.trans ?_
    simp only [fields, theta_eq, powers]
    norm_num
  · have h₁ := h j
    rw [start_cast j, error_cast j] at h₁
    have e₁ : Data.zr data start j = ((nth Check.zero startValues j).z : ℝ) / 2 ^ 320 := rfl
    have e₂ : ((nth 0 start.del j : ℕ) : ℝ) / 2 ^ start.P =
      (nth 0 startErrors j : ℕ) / 2 ^ 320 := rfl
    rw [e₁, e₂]
    simpa only [mul_one] using h₁
  all_goals simp only [fields, theta_eq, den_eq, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial, powers]
  all_goals norm_num

/-- **The end point `u = 1`, from the results of the panels.** The hypotheses `t` compare the
rational results of the panels at `u = 63 / 64` with the values and errors in the data. -/
theorem near_end {A w : Fin 54 → ℚ} {e : ℚ}
    (t : ∀ i, w i * e + |A i - startValue i| ≤ startError i)
    (h : ∀ i, |pathFun (1 - ((1 / 64 : ℚ) : ℝ)) i - A i| ≤ (w i : ℝ) * e) :
    |(∫ y in Ioc (0 : ℝ) 1, ((1 / 64 : ℚ) : ℝ) * density (1 - ((1 / 64 : ℚ) : ℝ) * y)) -
      nearValue| ≤ (1 / 10 ^ 44 : ℚ) := by
  have e₀ : ((1 / 64 : ℚ) : ℝ) = 1 / 64 := by norm_num
  rw [e₀] at h ⊢
  have h₁ := near_integral fun i => by
    have h₂ := (Rat.cast_le (K := ℝ)).mpr (t i)
    push_cast at h₂
    exact (abs_sub_le _ (A i : ℝ) _).trans ((add_le_add_left (h i) _).trans h₂)
  refine h₁.trans ?_
  norm_num

end
end QED.ChainPilot.Twin.Space.EndNear
end
