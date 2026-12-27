/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.FourLoop.SetTwoB.TwinSpaceStartConst
public import QED.Quadrature.RegularEndLists
public import QED.Quadrature.RegularEndComponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The start values at `s = 4/3`: the two ends from finite tests

The variables are `t = 32 / x` near infinity and `t = (4 + x) / 3` near `t = s`.

* `farDen`, `farNum`, `farRowNum`, `nearDen`, `nearNum`: the systems and the integrands at the two
  ends as lists of integers, computed from `panelNum`.
* `far_start`: the sixteen functions at `t = 32`.
* `far_value`, `near_value`: the integrals of the forms near the two ends.
* `near_edge`, `near_last`: the seven functions at `t = s`.
-/

@[expose] public section

open Real Set MeasureTheory Matrix Filter Topology
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open QED.Quadrature.RegularEnd (term total)
open QED.Quadrature.RegularEnd.Check QED.Quadrature.RegularEnd.Check.Data
open QED.Quadrature.Residual (lval shift lval_shift flip lval_flip scaled lval_scaled raised
  lval_raised lval_cons)

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-! ### The lists -/

/-- The numerator with the numbers `i`, `j`. -/
def cell (i j : ℕ) : List ℤ := (panelNum.getD i []).getD j []

/-- The denominator near infinity, without the factor `x`. -/
def farDen : List ℤ := flip 32 panelDen
/-- The numerators of the system near infinity. -/
def farNum (i j : ℕ) : List ℤ :=
  raised (9 - (cell i j).length) (scaled (-32) (flip 32 (cell i j)))
/-- The numerators of form `k` near infinity, without the factor `x ^ (-2)`. -/
def farRowNum (k j : ℕ) : List ℤ :=
  raised (9 - (cell (16 + k) j).length) (scaled 32 (flip 32 (cell (16 + k) j)))
/-- The denominator near `t = s`. -/
def nearDen : List ℤ := scaled 3 (shift 4 1 3 panelDen).tail
/-- The numerators near `t = s`. The rows from `16` on belong to the forms, without the factor
`x ^ (-1)`. -/
def nearNum (i j : ℕ) : List ℤ :=
  scaled (3 ^ (9 - (cell i j).length)) (shift 4 1 3 (cell i j))

theorem cell_length : ∀ (i : Fin 56) (j : Fin 16), (cell i j).length ≤ 9 := by decide +kernel

theorem entry_pos {t : ℝ} (ht : 4 / 3 < t) : lval panelDen t ≠ 0 := by
  have h₁ : 0 < 3 * t - 4 := by linarith
  have h₂ : 0 < t := by linarith
  rw [panelDen_eq]; positivity

theorem farDen_ne {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : lval farDen x ≠ 0 := by
  intro h
  have h₀ := entry_pos (t := 32 / x) (by rw [lt_div_iff₀ hx]; linarith)
  have h₁ := lval_flip 32 hx.ne' panelDen
  rw [← farDen, h, mul_zero] at h₁
  push_cast at h₁
  exact mul_ne_zero (pow_ne_zero _ hx.ne') h₀ h₁.symm

/-- A quotient of the lists in the variable `x = 32 / t`. -/
theorem flip_entry {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (i : Fin 56) (j : Fin 16) (c : ℤ) :
    c * (lval (cell i j) (32 / x) / lval panelDen (32 / x)) =
      lval (raised (9 - (cell i j).length) (scaled c (flip 32 (cell i j)))) x /
        lval farDen x := by
  have ht : 4 / 3 < 32 / x := by rw [lt_div_iff₀ hx]; linarith
  have h₀ := entry_pos ht
  have h₁ := lval_flip 32 hx.ne' panelDen
  have h₂ := lval_flip 32 hx.ne' (cell i j)
  rw [show panelDen.length = 9 from rfl] at h₁
  push_cast at h₁ h₂
  have h₃ := farDen_ne hx hx'
  have h₄ : x ^ 9 = x ^ (9 - (cell i j).length) * x ^ (cell i j).length := by
    rw [← pow_add, Nat.sub_add_cancel (cell_length i j)]
  rw [lval_raised, lval_scaled, mul_div_assoc', div_eq_div_iff h₀ h₃]
  refine mul_left_cancel₀ hx.ne' ?_
  calc x * (c * lval (cell i j) (32 / x) * lval farDen x) =
        c * lval (cell i j) (32 / x) * (x * lval (flip 32 panelDen) x) := by rw [farDen]; ring
    _ = c * x ^ (9 - (cell i j).length) * (x ^ (cell i j).length * lval (cell i j) (32 / x)) *
          lval panelDen (32 / x) := by rw [h₁, h₄]; ring
    _ = _ := by rw [← h₂]; ring

theorem far_entry {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (i j : Fin 16) :
    farMatrix 32 x i j = lval (farNum i j) x / (x ^ 1 * lval farDen x) := by
  have ht : 4 / 3 < 32 / x := by rw [lt_div_iff₀ hx]; linarith
  have h := flip_entry hx hx' (i.castLE (by norm_num)) j (-32)
  simp only [Fin.val_castLE] at h
  rw [farMatrix, Matrix.smul_apply, smul_eq_mul, step_list ht]
  change -(32 / x) * (lval (cell i j) (32 / x) / lval panelDen (32 / x)) = _
  rw [farNum, mul_comm (x ^ 1), ← div_div, ← h]
  push_cast; ring

theorem far_row_entry {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (k : Fin 40) (j : Fin 16) :
    farRow 32 k x j = x ^ (-((2 : ℕ) : ℝ)) * (lval (farRowNum k j) x / lval farDen x) := by
  have ht : 4 / 3 < 32 / x := by rw [lt_div_iff₀ hx]; linarith
  have h := flip_entry hx hx' (Fin.natAdd 16 k) j 32
  simp only [Fin.val_natAdd] at h
  rw [farRow, Pi.smul_apply, smul_eq_mul, power_list ht k j]
  change 32 / x ^ 2 * (lval (cell (16 + k) j) (32 / x) / lval panelDen (32 / x)) = _
  rw [farRowNum, ← h, rpow_neg hx.le, rpow_natCast]
  push_cast; ring

theorem nearDen_eq (x : ℝ) : x * lval nearDen x = 3 ^ 9 * lval panelDen (base + 1 / 3 * x) := by
  have e : base + 1 / 3 * x = ((4 : ℤ) + (1 : ℤ) * x) / (3 : ℕ) := by rw [base]; push_cast; ring
  have h₁ := lval_shift (A := 4) (H := 1) (m := 3) (by norm_num) x panelDen
  rw [← e, show panelDen.length = 9 from rfl] at h₁
  have h₃ : lval (shift 4 1 3 panelDen) x = x * lval (shift 4 1 3 panelDen).tail x := by
    have : shift 4 1 3 panelDen = 0 :: (shift 4 1 3 panelDen).tail := by decide +kernel
    conv_lhs => rw [this, lval_cons]
    simp
  rw [nearDen, lval_scaled]
  push_cast at h₁ ⊢
  rw [← h₁, h₃]; ring

theorem nearDen_ne {x : ℝ} (hx : 0 < x) : lval nearDen x ≠ 0 := by
  intro h
  have h₁ := nearDen_eq x
  rw [h, mul_zero] at h₁
  exact mul_ne_zero (by norm_num) (entry_pos (t := base + 1 / 3 * x)
    (by rw [base]; linarith)) h₁.symm

/-- A quotient of the lists in the variable `x = 3 t - 4`. -/
theorem shift_entry {x : ℝ} (hx : 0 < x) (i : Fin 56) (j : Fin 16) :
    1 / 3 * (lval (cell i j) (base + 1 / 3 * x) / lval panelDen (base + 1 / 3 * x)) =
      lval (nearNum i j) x / (x * lval nearDen x) := by
  have e : base + 1 / 3 * x = ((4 : ℤ) + (1 : ℤ) * x) / (3 : ℕ) := by rw [base]; push_cast; ring
  have ht : 4 / 3 < base + 1 / 3 * x := by rw [base]; linarith
  have h₀ := entry_pos ht
  have h₂ := lval_shift (A := 4) (H := 1) (m := 3) (by norm_num) x (cell i j)
  rw [← e] at h₂
  have h₅ := nearDen_eq x
  have h₄ : (3 : ℝ) ^ 9 = 3 ^ (9 - (cell i j).length) * 3 ^ (cell i j).length := by
    rw [← pow_add, Nat.sub_add_cancel (cell_length i j)]
  rw [h₅, nearNum, lval_scaled, mul_div_assoc', div_eq_div_iff h₀ (by positivity)]
  push_cast at h₂ ⊢
  linear_combination (-(1 / 3 : ℝ)) * 3 ^ (9 - (cell i j).length) *
    lval panelDen (base + 1 / 3 * x) * h₂ + 1 / 3 * lval (cell i j) (base + 1 / 3 * x) *
      lval panelDen (base + 1 / 3 * x) * h₄

theorem near_entry {x : ℝ} (hx : 0 < x) (i j : Fin 16) :
    nearMatrix (1 / 3) x i j = lval (nearNum i j) x / (x ^ 0 * lval nearDen x) := by
  have ht : 4 / 3 < base + 1 / 3 * x := by rw [base]; linarith
  have h := shift_entry hx (i.castLE (by norm_num)) j
  simp only [Fin.val_castLE] at h
  rw [nearMatrix, Matrix.smul_apply, smul_eq_mul, step_list ht]
  change 1 / 3 * x * (lval (cell i j) _ / lval panelDen _) = _
  rw [mul_right_comm, h, pow_zero, one_mul]
  field_simp

theorem near_row_entry {x : ℝ} (hx : 0 < x) (k : Fin 40) (j : Fin 16) :
    nearRow (1 / 3) k x j =
      x ^ (-((1 : ℕ) : ℝ)) * (lval (nearNum (16 + k) j) x / lval nearDen x) := by
  have ht : 4 / 3 < base + 1 / 3 * x := by rw [base]; linarith
  have h := shift_entry hx (Fin.natAdd 16 k) j
  simp only [Fin.val_natAdd] at h
  rw [nearRow, Pi.smul_apply, smul_eq_mul, power_list ht k j]
  change 1 / 3 * (lval (cell (16 + k) j) _ / lval panelDen _) = _
  rw [h, rpow_neg hx.le, rpow_natCast, pow_one]
  field_simp

/-! ### The solutions for the data -/

variable {d : Data} {ρ : RowData} {σ : StartData} {c : LeadData} {l : Logs}

theorem sum_cast (hn : d.n = 16) (f : Fin 16 → ℝ) :
    ∑ j : Fin d.n, f (Fin.cast hn j) = ∑ j, f j := (finCongr hn).sum_comp f

/-- The functions near infinity solve the system of the data. -/
theorem far_solution (hn : d.n = 16) (hr : d.r = 1) (hd : Passed d)
    (h : d.testSystem farDen farNum = true) : ∀ x ∈ 𝕀,
    HasDerivWithinAt (fun x (i : Fin d.n) => state (32 / x) (Fin.cast hn i))
      (x⁻¹ • (d.mA x *ᵥ fun i => state (32 / x) (Fin.cast hn i))) 𝕀 x := by
  intro x hx
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  refine (hasDerivWithinAt_pi.mp (far_system (T := 32) (by norm_num [base]) x hx)
    (Fin.cast hn i)).congr_deriv ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  congr 1
  refine (sum_cast hn fun j => farMatrix 32 x (Fin.cast hn i) j * state (32 / x) j).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = d.mA x i j * state (32 / x) (Fin.cast hn j)
  rw [far_entry hx.1 hx.2, system_eq hd h hx (farDen_ne hx.1 hx.2), hr]; rfl

/-- The functions near `t = s` solve the system of the data. -/
theorem near_solution (hn : d.n = 16) (hr : d.r = 0) (hd : Passed d)
    (h : d.testSystem nearDen nearNum = true) : ∀ x ∈ 𝕀,
    HasDerivWithinAt (fun x (i : Fin d.n) => state (base + 1 / 3 * x) (Fin.cast hn i))
      (x⁻¹ • (d.mA x *ᵥ fun i => state (base + 1 / 3 * x) (Fin.cast hn i))) 𝕀 x := by
  intro x hx
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  refine (hasDerivWithinAt_pi.mp (near_system (b := 1 / 3) (by norm_num) x hx)
    (Fin.cast hn i)).congr_deriv ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  congr 1
  refine (sum_cast hn fun j => nearMatrix (1 / 3) x (Fin.cast hn i) j *
    state (base + 1 / 3 * x) j).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = d.mA x i j * state (base + 1 / 3 * x) (Fin.cast hn j)
  rw [near_entry hx.1, system_eq hd h hx (nearDen_ne hx.1), hr]; rfl

/-! ### The constants of an end -/

/-- The inequalities between the constants of an end and of one integrand. The numbers `M`, `N`,
`κ`, `H`, `T₃` are free upper bounds, `δ` bounds the influence of the
errors of the start values, and `E` is the error of the integral. -/
structure Bounds (d : Data) (ρ : RowData) (σ : StartData) (μ κ H M N T₃ δ E : ℝ) : Prop where
  order : ρ.g ≤ d.g
  hM : 2 * ∑ k ∈ Finset.range ρ.K, k.factorial / d.theta ^ k * (ρ.C * 2 ^ ρ.tQ) ≤ M
  hN : 2 * ∑ k ∈ Finset.range ρ.K, k.factorial / d.theta ^ k *
    ((ρ.C * (1 / 2 ^ ρ.tE) + 0) + (ρ.C * 2 ^ ρ.tQ + (ρ.C * (1 / 2 ^ ρ.tE) + 0)) *
      (1 / 2 ^ d.tG) * (1 - 1 / 2 ^ d.tG)⁻¹) ≤ N
  hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta
  hμ₀ : 0 < μ
  hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H
  hH' : H ≤ μ
  hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ
  pole : 2 * ρ.rho + d.h ≤ 2 * ρ.g + σ.lo + ρ.pole
  hq : ρ.pole / 2 + 2 * d.theta < μ + 1
  hν : -1 < (ρ.g : ℝ) - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta)
  hT : ρ.C * 2 ^ ρ.tQ * ∑ k ∈ Finset.range ρ.K, ∑ s ∈ Finset.range (2 ^ d.sq),
    (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) ≤ T₃
  hE : (M + N) * κ / (μ - (ρ.pole / 2 + 2 * d.theta) + 1) +
    N * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS + κ) /
      (ρ.g - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta) + 1) +
    κ * T₃ + δ + ρ.C * (1 / 2 ^ σ.Q) ≤ E

/-- **The integral of form `k` near infinity.** -/
theorem far_value (hn : d.n = 16) (hr : d.r = 1) {k : Fin 40}
    (h : Passed d) (hs : d.testSystem farDen farNum = true) (h' : PassedRow d ρ)
    (hl : d.testList ρ farDen (farRowNum k) = true) (hρ : ρ.rho = 2)
    (hσ : d.testStart ρ σ = true) (hv : d.testValue ρ σ = true)
    (hz : ∀ j : Fin d.n, |state 32 (Fin.cast hn j) - zr d σ j| ≤
      (nth 0 σ.del j : ℕ) / 2 ^ σ.P)
    {t : ℕ} (ht : d.testError ρ σ t = true) {μ κ H M N T₃ E : ℝ}
    (hb : Bounds d ρ σ μ κ H M N T₃ (1 / 2 ^ t) E) :
    |(∫ x in 𝕀, farRest 32 k x) - ((nth zero σ.A 0).z : ℝ) / 2 ^ σ.Q| ≤ E := by
  obtain ⟨-, -, hs₀, -⟩ := norm_facts h' h.width
  have hC : ρ.C = 1 := by
    simp only [testList, Bool.and_eq_true] at hl
    exact Nat.eq_of_beq_eq_true hl.1.2
  obtain ⟨hi, he⟩ := far_integrable (T := 32) (by norm_num [base]) k
  have key := value_counter_component (J := Finset.univ) (P' := farPoleTerm) (β := farPole 32 k)
    h h' hσ hv (l := fun _ => 1) (P := fun _ _ => 0) (px := 0) (far_solution hn hr h hs)
    (F := fun x => ∑ j, farRow 32 k x j * state (32 / x) j) (fun x hx => ?_)
    (fun j _ => farPoleTerm_le j) hi (fun _ => by simp) (fun _ _ _ _ => by simp) le_rfl hb.order
    (fun j => by simpa using hz j) rfl rfl hb.hM hb.hN hb.hμ hb.hμ₀ hb.hH hb.hH' hb.hκ hb.pole
    hb.hq hb.hν hb.hT (fun _ hγ => start_error h hσ hs₀ (fun _ => by simp) ht hγ)
  · rw [he, hC, Finset.sum_range_one, one_mul] at key
    refine key.trans (le_trans (le_of_eq ?_) hb.hE)
    rw [hC]
  · rw [← sum_cast hn fun j => farRow 32 k x j * state (32 / x) j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [list_eq h h' hl hx (farDen_ne hx.1 hx.2), hρ, far_row_entry hx.1 hx.2]; rfl

/-- **The integral of form `k` near `t = s`.** -/
theorem near_value (hn : d.n = 16) (hr : d.r = 0) {k : Fin 40}
    (h : Passed d) (hs : d.testSystem nearDen nearNum = true) (h' : PassedRow d ρ)
    (hl : d.testList ρ nearDen (fun j => nearNum (16 + k) j) = true) (hρ : ρ.rho = 1)
    (hσ : d.testStart ρ σ = true) (hv : d.testValue ρ σ = true)
    (hz : ∀ j : Fin d.n, |state (5 / 3) (Fin.cast hn j) - zr d σ j| ≤
      (nth 0 σ.del j : ℕ) / 2 ^ σ.P)
    {t : ℕ} (ht : d.testError ρ σ t = true) {μ κ H M N T₃ E : ℝ}
    (hb : Bounds d ρ σ μ κ H M N T₃ (1 / 2 ^ t) E) :
    |(∫ x in 𝕀, nearRest (1 / 3) k x) - ((nth zero σ.A 0).z : ℝ) / 2 ^ σ.Q| ≤ E := by
  obtain ⟨-, -, hs₀, -⟩ := norm_facts h' h.width
  have hC : ρ.C = 1 := by
    simp only [testList, Bool.and_eq_true] at hl
    exact Nat.eq_of_beq_eq_true hl.1.2
  obtain ⟨hi, he⟩ := near_integrable (b := 1 / 3) (by norm_num) k
  have e₁ : base + 1 / 3 * 1 = 5 / 3 := by rw [base]; norm_num
  have key := value_counter_component (J := (Finset.univ : Finset (Fin 1))) (P' := fun _ => (-1, 0))
    (β := fun _ => Forms.residue k base) h h' hσ hv
    (l := fun _ => 1) (P := fun _ _ => 0) (px := 0) (near_solution hn hr h hs)
    (F := fun x => ∑ j, nearRow (1 / 3) k x j * state (base + 1 / 3 * x) j) (fun x hx => ?_)
    (fun j _ => le_rfl) hi (fun _ => by simp) (fun _ _ _ _ => by simp) le_rfl hb.order
    (fun j => by rw [e₁]; exact hz j) rfl rfl hb.hM hb.hN hb.hμ hb.hμ₀ hb.hH hb.hH' hb.hκ hb.pole
    hb.hq hb.hν hb.hT (fun _ hγ => start_error h hσ hs₀ (fun _ => by simp) ht hγ)
  · rw [he, hC, Finset.sum_range_one, one_mul] at key
    refine key.trans (le_trans (le_of_eq ?_) hb.hE)
    rw [hC]
  · rw [← sum_cast hn fun j => nearRow (1 / 3) k x j * state (base + 1 / 3 * x) j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [list_eq h h' hl hx (nearDen_ne hx.1), hρ, near_row_entry hx.1]; rfl

/-! ### The functions at `t = 32` -/

/-- The coefficients of the leading terms at `t = 32 / x`, as `a + b log 2`. -/
def farPair (c : Fin 16) : Fin 5 → ℚ × ℚ :=
  ![(32 * farTable c 0, 160 * farTable c 1), (-(32 * farTable c 1), 0),
    (farTable c 2, 5 * farTable c 3), (-farTable c 3, 0), (farTable c 4 / 32, 0)]

theorem farPair_eq (c : Fin 16) (j : Fin 5) :
    farCoef 32 c j = (farPair c j).1 + (farPair c j).2 * log 2 := by
  have h : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; norm_num
  fin_cases j <;> simp [farCoef, farPair, h] <;> ring

/-- The exponents of the leading terms as integers. -/
def farExp : Fin 5 → ℤ × ℕ := ![(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)]

theorem farExp_eq (j : Fin 5) : farTerm j = (((farExp j).1 : ℝ), (farExp j).2) := by
  fin_cases j <;> simp [farTerm, farExp]

theorem farExp_iff (j : Fin 5) (a : ℤ × ℕ) : farTerm j = ((a.1 : ℝ), a.2) ↔ farExp j = a := by
  rw [farExp_eq, Prod.mk.injEq, Int.cast_inj, ← Prod.ext_iff]

/-- The known coefficient with the exponent `a`, as `x + y log 2`. -/
def known (c : Fin 16) (a : ℤ × ℕ) : ℚ × ℚ :=
  (∑ j, if farExp j = a then (farPair c j).1 else 0,
    ∑ j, if farExp j = a then (farPair c j).2 else 0)

/-- The coordinates at infinity: the integer left inverse applied to the known coefficients. -/
def farGam (hn : d.n = 16) (hr : ∀ t < d.n, (eqn c t).1 < d.n) (i : Fin d.n) : ℚ × ℚ :=
  (∑ t : Fin d.n, invQ d c i t *
      (known (Fin.cast hn ⟨_, hr t t.2⟩) (exEq d (eqn c t))).1,
    ∑ t : Fin d.n, invQ d c i t *
      (known (Fin.cast hn ⟨_, hr t t.2⟩) (exEq d (eqn c t))).2)

/-- **The sixteen functions at `t = 32`.** All data are rational. `B` bounds the coordinates and
`ε` their error. -/
theorem far_start (hl : l.Near) (hn : d.n = 16) (hr₁ : d.r = 1) (h : Passed d)
    (hs : d.testSystem farDen farNum = true) (h' : PassedLead d c)
    (hr : ∀ t < d.n, (eqn c t).1 < d.n) {lo top : ℕ} {μ : ℝ} {B H ε : ℚ}
    (hf : ∀ i < d.n, lo ≤ nth 0 d.f i ∧ nth 0 d.f i ≤ top) (hg : c.T ≤ d.g)
    (hμ : μ = d.k - d.r - d.p - ((top : ℝ) - lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : 3 / 2 ≤ μ + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : 3 / 2 ≤ c.T + ((lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (ha : ∀ t : Fin d.n, ((exEq d (eqn c t)).1 : ℚ) < farOrder (Fin.cast hn ⟨_, hr t t.2⟩))
    (hB : ∀ i, |(farGam hn hr i).1 + (farGam hn hr i).2 * l.two| +
      |(farGam hn hr i).2| * l.errTwo ≤ d.wn i * B) (hB₀ : 0 ≤ B)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : 6 * H ≤ μ)
    (hε : ∀ i : Fin d.n, |gamQ d σ i - ((farGam hn hr i).1 + (farGam hn hr i).2 * l.two)| +
      |(farGam hn hr i).2| * l.errTwo ≤ d.wn i * ε) (i : Fin d.n) :
    |state 32 (Fin.cast hn i) - zr d σ i| ≤
      d.rv i * ((1 - 1 / 2 ^ d.tG)⁻¹ * (6 * B * H / μ + ε)) := by
  set γ : Fin d.n → ℝ := fun i => (farGam hn hr i).1 + (farGam hn hr i).2 * log 2 with hγ
  have hlog := hl.two
  have near (i : Fin d.n) :
      |γ i - (((farGam hn hr i).1 + (farGam hn hr i).2 * l.two : ℚ) : ℝ)| ≤
        ((|(farGam hn hr i).2| * l.errTwo : ℚ) : ℝ) := by
    have e : γ i - (((farGam hn hr i).1 + (farGam hn hr i).2 * l.two : ℚ) : ℝ) =
        (farGam hn hr i).2 * (log 2 - l.two) := by
      simp only [hγ]; push_cast; ring
    rw [e, abs_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  have order (c : Fin 16) : (farOrder c : ℝ) ≤ 3 / 2 := by
    have : farOrder c ≤ 3 / 2 := by revert c; decide +kernel
    have := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at this; exact this
  choose C hC using fun c => far_leading (T := 32) (by norm_num) c
  have key := start_value (κι := Fin 5) h h' hr (Z := fun x i => state (32 / x) (Fin.cast hn i))
    (J := fun _ => Finset.univ) (P := fun _ => farTerm)
    (ζ := fun i => farCoef 32 (Fin.cast hn i)) (C := fun i => C (Fin.cast hn i))
    (σ := fun i => (farOrder (Fin.cast hn i) : ℝ)) (γ := γ) (b := B) (H := H)
    (far_solution hn hr₁ h hs) hf hg (fun i => hC _) hμ hμ₀ (fun i => (order _).trans h₁)
    (fun i => (order _).trans h₂) (fun t => ?_) (fun i => ?_) (fun i => ?_)
    (by exact_mod_cast hB₀) hH hH'
  · have e₁ := value_near h (z := fun i => state (32 / 1) (Fin.cast hn i)) (P := zr d σ)
      (ε' := ε) key (fun i => ?_) i
    · simpa using e₁
    · have e₂ := (Rat.cast_le (K := ℝ)).mpr (hε i)
      have e₃ : (d.mS 1 *ᵥ zr d σ) i = gamQ d σ i := gam_eq h i
      have e₄ : ((d.wn i * ε : ℚ) : ℝ) = d.rw' i * ε := by push_cast; rfl
      rw [e₄, Rat.cast_add, Rat.cast_abs, Rat.cast_sub] at e₂
      rw [e₃]
      have e₅ := abs_sub_le (gamQ d σ i : ℝ)
        (((farGam hn hr i).1 + (farGam hn hr i).2 * l.two : ℚ) : ℝ) (γ i)
      have e₆ := near i
      rw [abs_sub_comm] at e₆
      exact e₅.trans ((add_le_add le_rfl e₆).trans e₂)
  · exact_mod_cast ha t
  · simp only [hγ, farGam]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter, mul_assoc, ← mul_add]
    congr 1
    simp only [known]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [farExp_iff]
    split_ifs
    · exact farPair_eq _ _
    · simp
  · have e₂ := (Rat.cast_le (K := ℝ)).mpr (hB i)
    have e₄ : ((d.wn i * B : ℚ) : ℝ) = d.rw' i * B := by push_cast; rfl
    rw [e₄, Rat.cast_add, Rat.cast_abs] at e₂
    have e₅ := abs_sub_abs_le_abs_sub (γ i)
      (((farGam hn hr i).1 + (farGam hn hr i).2 * l.two : ℚ) : ℝ)
    linarith [near i]

/-! ### The functions at `t = s` -/

/-- **Five of the seven functions at `t = s`**: `x₂, x₃, y₁, y₂, z`, for `k = 1, ..., 5`. -/
theorem near_edge (hn : d.n = 16) (hr : d.r = 0) (h : Passed d)
    (hs : d.testSystem nearDen nearNum = true) (hσ : d.testStart ρ σ = true)
    (h' : d.testPow c = true)
    (hz : ∀ j : Fin d.n, |state (5 / 3) (Fin.cast hn j) - zr d σ j| ≤
      (nth 0 σ.del j : ℕ) / 2 ^ σ.P) (hg : c.T ≤ d.g) {μ : ℝ} {κ H : ℚ}
    (hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : 1 ≤ μ + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : 1 ≤ c.T + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ) (k : Fin 6)
    (hq : d.testEq (rimIndex k, d.h, 0) = true) :
    |Edge.edge (k.castLE (by norm_num)) base - (leadQ d c σ (rimIndex k, d.h, 0) : ℝ)| ≤
      ((leadE d c (rimIndex k, d.h, 0) * (1 / 2 ^ σ.tS + κ) : ℚ) : ℝ) := by
  have e₁ : base + 1 / 3 * 1 = 5 / 3 := by rw [base]; norm_num
  obtain ⟨C, hC⟩ := near_leading (b := 1 / 3) (by norm_num) k
  have e₂ : exEq d ((rimIndex k : ℕ), d.h, 0) = (0, 0) := by simp [exEq]
  have key := lead_near (J := (Finset.univ : Finset (Fin 1))) (P := fun _ => (0, 0))
    (ζ := fun _ => Edge.edge (k.castLE (by norm_num)) base) h hσ h' hq
    (by rw [hn]; exact (rimIndex k).2) (near_solution hn hr h hs) hg
    (fun j => by rw [e₁]; exact hz j) hC hμ hμ₀ h₁ h₂ (by rw [e₂]; norm_num) hH hH' hκ
  simpa [e₂] using key

/-- **The last of the seven functions at `t = s`**, from two leading coefficients of `x₁`. -/
theorem near_last (hl : l.Near) (hn : d.n = 16) (hr : d.r = 0) (h : Passed d)
    (hs : d.testSystem nearDen nearNum = true) (hσ : d.testStart ρ σ = true)
    (h' : d.testPow c = true)
    (hz : ∀ j : Fin d.n, |state (5 / 3) (Fin.cast hn j) - zr d σ j| ≤
      (nth 0 σ.del j : ℕ) / 2 ^ σ.P) (hg : c.T ≤ d.g) {μ : ℝ} {κ H : ℚ}
    (hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (h₁ : 5 / 2 ≤ μ + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (h₂ : 5 / 2 ≤ c.T + ((σ.lo : ℝ) - d.h) / 2 - 2 * d.theta)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ)
    (hq₀ : d.testEq (4, d.h + 4, 0) = true) (hq₁ : d.testEq (4, d.h + 4, 1) = true) :
    |Edge.edge 6 base - ((9 * (leadQ d c σ (4, d.h + 4, 0) +
      l.three * leadQ d c σ (4, d.h + 4, 1)) : ℚ) : ℝ)| ≤
      ((9 * (leadE d c (4, d.h + 4, 0) * (1 / 2 ^ σ.tS + κ) +
        2 * (leadE d c (4, d.h + 4, 1) * (1 / 2 ^ σ.tS + κ)) +
          l.errThree * |leadQ d c σ (4, d.h + 4, 1)|) : ℚ) : ℝ) := by
  have e₁ : base + 1 / 3 * 1 = 5 / 3 := by rw [base]; norm_num
  obtain ⟨C, hC⟩ := near_second (b := 1 / 3) (by norm_num)
  have ex (k : ℕ) : exEq d (4, d.h + 4, k) = (2, k) := by simp [exEq]
  have hi : 4 < d.n := by rw [hn]; norm_num
  have key (k : ℕ) (hq : d.testEq (4, d.h + 4, k) = true) :=
    lead_near (J := (Finset.univ : Finset (Fin 4))) (P := secondTerm) (ζ := secondCoef (1 / 3))
      h hσ h' hq hi (near_solution hn hr h hs) hg (fun j => by rw [e₁]; exact hz j) hC hμ hμ₀ h₁ h₂
      (by rw [ex]; norm_num) hH hH' hκ
  have k₀ := key 0 hq₀
  have k₁ := key 1 hq₁
  rw [ex, Finset.sum_filter] at k₀ k₁
  simp only [Fin.sum_univ_four, secondTerm, secondCoef, Matrix.cons_val, Prod.mk.injEq] at k₀ k₁
  norm_num at k₀ k₁
  have hlog : log (1 / 3) = -log 3 := by rw [one_div, log_inv]
  have h₃ := hl.three
  have h₄ := hl.log_three_le
  have h₅ : (1 : ℝ) / 2 ^ σ.tS = (2 ^ σ.tS)⁻¹ := one_div _
  push_cast
  rw [hlog] at k₀
  rw [h₅]
  set V := Edge.gamma base / (2 * base) * (1 / 9)
  set a := (leadQ d c σ (4, d.h + 4, 0) : ℝ)
  set b := (leadQ d c σ (4, d.h + 4, 1) : ℝ)
  have h₆ : |log 3 * (V - b)| ≤ 2 * (leadE d c (4, d.h + 4, 1) * ((2 ^ σ.tS)⁻¹ + κ)) := by
    rw [abs_mul]; exact mul_le_mul h₄ k₁ (abs_nonneg _) (by norm_num)
  have h₇ : |(log 3 - l.three) * b| ≤ l.errThree * |b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)
  have h₈ : Edge.edge 6 base - 9 * (a + l.three * b) =
      9 * ((Edge.edge 6 base * (1 / 9) + V * -log 3 - a) + log 3 * (V - b) +
        (log 3 - l.three) * b) := by ring
  rw [h₈, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
  exact mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans
    (add_le_add (add_le_add k₀ h₆) h₇)) (by norm_num)

end
end QED.ChainPilot.Twin.Space.Start
end
