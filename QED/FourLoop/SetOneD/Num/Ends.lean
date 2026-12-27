/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.SystemData
public import QED.Quadrature.RegularEndLists
public import QED.Quadrature.RegularEndMatch
public import QED.Quadrature.ResidualShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The system of thirty functions near its two end points

* `IsSol G`: the thirty functions `G` solve the system in `y` for `0 < y < 1`.
* `systemDen_pos`: the common denominator does not vanish there.
* `endVar`: the variable near an end point, `y = A + H x / 2 ^ s` with `A = 0` or `A = 1`.
* `testEnd`: the data of an end point belong to the system in `y`.
* `end_solution`: the functions in the variable `x` solve the system of the data of an end point.
-/

@[expose] public section

open Set Matrix
namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual (lval lval_cons lval_nil shift lval_shift gmat scaled lval_scaled nil
  times lval_times)
open QED.Quadrature.RegularEnd.Check (Data nth agree agree_eval)
open QED.Quadrature.RegularEnd.Check.Data (Passed)

/-- The functions `G` solve the system in `y` for `0 < y < 1`. -/
def IsSol (G : ℝ → Fin 30 → ℝ) : Prop := ∀ y ∈ Ioo (0 : ℝ) 1,
  HasDerivAt G (fun i => ∑ j, gmat systemDen systemNum y i j * G y j) y

theorem systemDen_eq (y : ℝ) : lval systemDen y = 144 * y * (1 - y) * (2 - y) *
    (y ^ 2 - y + 1) * (y ^ 2 - 2 * y + 2) * (y ^ 2 - 16 * y + 16) := by
  simp only [systemDen, lval_cons, lval_nil]
  push_cast
  ring

theorem systemDen_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < lval systemDen y := by
  obtain ⟨h₀, h₁⟩ := hy
  rw [systemDen_eq]
  have a₁ : 0 < 1 - y := by linarith
  have a₂ : 0 < 2 - y := by linarith
  have a₃ : 0 < y ^ 2 - y + 1 := by nlinarith
  have a₄ : 0 < y ^ 2 - 2 * y + 2 := by nlinarith
  have a₅ : 0 < y ^ 2 - 16 * y + 16 := by nlinarith
  positivity

/-- The numerator with the numbers `i`, `j`. -/
def cell (i j : ℕ) : List ℤ := (systemNum.getD i []).getD j []

/-- The variable near an end point: `x = 0` is the point `A`, and `H = 1` or `H = -1` is the
direction. -/
def endVar (A H : ℤ) (s : ℕ) (x : ℝ) : ℝ := A + H * (x / 2 ^ s)

/-- A polynomial in the variable `u` with `y = A + H u`, times the polynomial `q`. -/
def endList (A H : ℤ) (q l : List ℤ) : List ℤ := times q (shift A H 1 l)

theorem endList_eq (A H : ℤ) (q l : List ℤ) (s : ℕ) (x : ℝ) : lval (endList A H q l) (x / 2 ^ s) =
    lval q (x / 2 ^ s) * lval l (endVar A H s x) := by
  have h := lval_shift (A := A) (H := H) (m := 1) one_pos (x / 2 ^ s) l
  rw [endList, lval_times]
  simp only [Nat.cast_one, one_mul, one_pow, div_one] at h
  rw [h, endVar]

/-- **The data of an end point belong to the system in `y`**, up to the common factor `q`. -/
def testEnd (d : Data) (A H : ℤ) (s : ℕ) (q : List ℤ) : Bool :=
  and (agree d.b 1 1 s d.D (endList A H q systemDen) 1)
    ((List.range 30).all fun i => (List.range 30).all fun j =>
      agree d.b 1 1 s (nth nil (nth [] d.N j) i) (endList A H (scaled H q) (cell i j)) 0)

variable {d : Data}

/-- The matrix of the data is the matrix of the system in `y`. -/
theorem end_entry {A H : ℤ} {s : ℕ} {q : List ℤ} (hd : Passed d) (hn : d.n = 30) (hr : d.r = 0)
    (h : testEnd d A H s q = true) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hy : endVar A H s x ∈ Ioo (0 : ℝ) 1) (i j : Fin d.n) :
    d.mA x i j = x * (H / 2 ^ s *
      gmat systemDen systemNum (endVar A H s x) (Fin.cast hn i) (Fin.cast hn j)) := by
  rw [testEnd, Bool.and_eq_true] at h
  have hx₀ : x ≠ 0 := hx.1.ne'
  have e : x = 2 ^ s * (x / 2 ^ s) := by field_simp
  have h₁ := agree_eval h.1 e
  have h₂ := agree_eval (List.all_eq_true.mp (List.all_eq_true.mp h.2 i
    (List.mem_range.mpr (hn ▸ i.2))) j (List.mem_range.mpr (hn ▸ j.2))) e
  rw [endList_eq] at h₁ h₂
  rw [lval_scaled] at h₂
  simp only [Nat.cast_one, one_mul, pow_one, pow_zero] at h₁ h₂
  have hD := (systemDen_pos hy).ne'
  have hD' : d.den x ≠ 0 := abs_pos.mp (hd.normal.de_pos.trans_le (hd.normal.bound_D x hx))
  rw [← Data.den] at h₁
  have hq : lval q (x / 2 ^ s) ≠ 0 := by
    intro h₀
    rw [h₀, zero_mul] at h₁
    exact mul_ne_zero (div_ne_zero hx₀ (by positivity)) hD' h₁.symm
  have e₁ : gmat systemDen systemNum (endVar A H s x) (Fin.cast hn i) (Fin.cast hn j) =
    lval (cell i j) (endVar A H s x) / lval systemDen (endVar A H s x) := rfl
  have e₂ : d.den x = lval q (x / 2 ^ s) * lval systemDen (endVar A H s x) / (x / 2 ^ s) := by
    rw [h₁]; field_simp
  rw [Data.mA, Matrix.smul_apply, smul_eq_mul, Data.mN, of_apply, ← h₂, hr, pow_zero, mul_one, e₁,
    e₂]
  field_simp

/-- The thirty functions in the variable of an end point. -/
def endFun (G : ℝ → Fin 30 → ℝ) (A H : ℤ) (s : ℕ) (hn : d.n = 30) (x : ℝ) (i : Fin d.n) : ℝ :=
  G (endVar A H s x) (Fin.cast hn i)

/-- **The functions near an end point solve the system of the data.** -/
theorem end_solution {G : ℝ → Fin 30 → ℝ} (hG : IsSol G) {A H : ℤ} {s : ℕ} {q : List ℤ}
    (hy : ∀ x ∈ Ioc (0 : ℝ) 1, endVar A H s x ∈ Ioo (0 : ℝ) 1)
    (hn : d.n = 30) (hr : d.r = 0) (hd : Passed d) (h : testEnd d A H s q = true) :
    ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (endFun G A H s hn)
      (x⁻¹ • (d.mA x *ᵥ endFun G A H s hn x)) (Ioc 0 1) x := by
  intro x hx
  have h₁ : HasDerivAt (endVar A H s) (H / 2 ^ s) x := by
    have := (((hasDerivAt_id x).div_const (2 ^ s : ℝ)).const_mul (H : ℝ)).const_add (A : ℝ)
    rw [mul_one_div] at this
    exact this
  have h₂ := (hG _ (hy x hx)).scomp x h₁
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  refine ((hasDerivAt_pi.mp h₂ (Fin.cast hn i)).hasDerivWithinAt).congr_deriv ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hx.1.ne',
    Finset.mul_sum, Finset.mul_sum]
  refine ((finCongr hn).sum_comp fun j => x * (H / 2 ^ s * (gmat systemDen systemNum
    (endVar A H s x) (Fin.cast hn i) j * G (endVar A H s x) j))).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = d.mA x i j * G (endVar A H s x) (Fin.cast hn j)
  rw [end_entry hd hn hr h hx (hy x hx)]
  simp only [finCongr_apply]
  ring

end
end QED.FourLoop.QuenchedLoop.Num
end
