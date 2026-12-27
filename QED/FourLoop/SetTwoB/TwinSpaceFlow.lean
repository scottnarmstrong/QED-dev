/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceFlowBase
public import QED.FourLoop.SetTwoB.TwinSpaceFlowData
public import QED.FourLoop.SetTwoB.TwinSpaceRowsCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The linear system for the averages

For fixed `s` the averages of `1/C`, `1/C²`, `A/C`, `B/C`, `1/(A C)`, `1/(B C)`, `1/(A B C)`
satisfy a linear system of differential equations in `t` on both sides of `t = s`. The
coefficients are rational functions of `s, t`; the inhomogeneous part consists of the elementary
averages. The derivatives in `s` follow by exchanging the two momenta.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Flow

/-! ### The seven certificates -/

theorem certOne : Certificate termsOne coefsOne rowsOne :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 0, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certTwo : Certificate termsTwo coefsTwo rowsTwo :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 0, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certLeft : Certificate termsLeft coefsLeft rowsLeft :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 0, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certRight : Certificate termsRight coefsRight rowsRight :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 0, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certFirst : Certificate termsFirst coefsFirst rowsFirst :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 1, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certSecond : Certificate termsSecond coefsSecond rowsSecond :=
  Rows.certificate (n := 2) (m := ![0, 0, 0, 1, 0, 2, 0]) (by decide +kernel) (by decide +kernel)
theorem certKite : Certificate termsKite coefsKite rowsKite :=
  Rows.certificate (n := 2) (m := ![1, 0, 0, 1, 1, 2, 0]) (by decide +kernel) (by decide +kernel)

/-! ### The system -/

/-- A positive polynomial in the denominators of the equation of `1/C²`. -/
def quad (s t : ℝ) : ℝ := (s - t) ^ 2 + 8 * (s + t) + 16

theorem quad_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < quad s t := by
  unfold quad
  positivity

/-- The exponents of the seven averages. -/
def label : Fin 7 → ℤ × ℤ × ℤ :=
  ![(0, 0, 1), (0, 0, 2), (-1, 0, 1), (0, -1, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]

/-- The seven averages. -/
def entry (n : Fin 7) (s t : ℝ) : ℝ := average (label n).1 (label n).2.1 (label n).2.2 s t

/-- The numerators of the logarithmic derivatives. -/
def terms : Fin 7 → List Term :=
  ![termsOne, termsTwo, termsLeft, termsRight, termsFirst, termsSecond, termsKite]

/-- The coefficients of the system. -/
def coefs : Fin 7 → List ((ℤ × ℤ × ℤ) × Ratio) :=
  ![coefsOne, coefsTwo, coefsLeft, coefsRight, coefsFirst, coefsSecond, coefsKite]

/-- The multipliers of the rotations. -/
def rows : Fin 7 → List Row :=
  ![rowsOne, rowsTwo, rowsLeft, rowsRight, rowsFirst, rowsSecond, rowsKite]

/-- The additional denominator of the coefficients. -/
def scale (n : Fin 7) (s t : ℝ) : ℝ := ![1, quad s t, 1, 1, 1, 1, 1] n

/-- The right side of the system. -/
def speed (n : Fin 7) (s t : ℝ) : ℝ := reduced (coefs n) average s t / scale n s t / t

theorem certificates (n : Fin 7) : Certificate (terms n) (coefs n) (rows n) := by
  fin_cases n
  exacts [certOne, certTwo, certLeft, certRight, certFirst, certSecond, certKite]

theorem scale_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : Fin 7) : 0 < scale n s t := by
  have h := quad_pos hs ht
  fin_cases n <;> simp [scale, h]

/-- The listed terms are the logarithmic derivatives. -/
theorem terms_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (n : Fin 7) (w : ℝ × ℝ × ℝ) :
    amp (terms n) (point s t w) = (scale n s t : ℂ) *
      drift (label n).1 (label n).2.1 (label n).2.2 (point s t w) := by
  have hA := lineA_ne hs t w
  have hB := lineB_ne ht s w
  have hC := lineC_ne hs ht h w
  have e₀ := point_zero s t w
  have e₁ := point_one s t w
  have hq : (quad s t : ℂ) = (point s t w 0 - point s t w 1) ^ 2 +
      8 * (point s t w 0 + point s t w 1) + 16 := by
    rw [e₀, e₁, quad]
    push_cast
    ring
  have eA : point s t w 0 + point s t w 3 = lineA (point s t w) := rfl
  have eB : point s t w 1 + point s t w 4 = lineB (point s t w) := rfl
  generalize point s t w = x at *
  fin_cases n <;>
    simp [terms, termsOne, termsTwo, termsLeft, termsRight, termsFirst, termsSecond, termsKite,
      amp, mono, Term.den, scale, label, drift, power, hq, zpow_neg, zpow_ofNat] <;>
    simp only [← eA, ← eB] at * <;> field_simp <;> ring

/-- **The system in the second square**, on both sides of the diagonal. -/
theorem flow_second {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (n : Fin 7) :
    HasDerivAt (fun t => entry n s t) (speed n s t) t := by
  refine (average_deriv hs ht h (label n).1 (label n).2.1 (label n).2.2).congr_deriv ?_
  have hc := certified rotations (certificates n) hs ht h
  have hm : mean (amp (terms n)) s t = (scale n s t : ℂ) *
      mean (drift (label n).1 (label n).2.1 (label n).2.2) s t := by
    rw [← mean_mul]
    exact mean_congr (terms_eq hs ht h n)
  rw [level, hm, Complex.re_ofReal_mul] at hc
  rw [speed, ← hc, mul_div_cancel_left₀ _ (scale_pos hs ht n).ne']

/-- The exchange of the two momenta on the seven averages. -/
def mirror : Fin 7 → Fin 7 := ![0, 1, 3, 2, 5, 4, 6]

theorem entry_mirror {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : Fin 7) :
    entry n s t = entry (mirror n) t s := by
  have h : label (mirror n) = ((label n).2.1, (label n).1, (label n).2.2) := by
    fin_cases n <;> rfl
  rw [entry, entry, h, averages.swap _ _ _ s t hs ht]

/-- **The system in the first square**, on both sides of the diagonal. -/
theorem flow_first {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (n : Fin 7) :
    HasDerivAt (fun s => entry n s t) (speed (mirror n) t s) s :=
  (flow_second ht hs h.symm (mirror n)).congr_of_eventuallyEq
    ((eventually_gt_nhds hs).mono fun _ hx => entry_mirror hx ht n)

end Flow
end
end QED.ChainPilot.Twin.Space
end
