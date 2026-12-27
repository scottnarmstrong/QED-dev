/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartEnds
public import QED.FourLoop.SetTwoB.TwinSpaceStartRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The start values at `s = 4/3`: from the ends to the panels and back

* `panel_enter`: from the functions at `t = 32` to the right end of the first panel.
* `panel_leave`: from the left end of the last panel to the start value of the end `t = s`.
* `panel_middle`: the integrals from `5/3` to `32` from the left end of the last panel.
-/

@[expose] public section

open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open QED.Quadrature.RegularEnd.Check QED.Quadrature.RegularEnd.Check.Data
open QED.Quadrature.Residual (Code nil codeVal val_int)

variable {d : Data} {σ : StartData} {a p : ℕ} {P : List Code} {w : List ℕ}

/-- The approximate start value as a rational number. -/
def startQ (σ : StartData) (j : ℕ) : ℚ := (nth zero σ.z j).z / 2 ^ σ.P

/-- The value of a packed polynomial at an integer as a rational number. -/
def endQ (a p : ℕ) (P : List Code) (u : ℤ) (i : ℕ) : ℚ := codeVal a u (P.getD i nil) / 2 ^ p

theorem endQ_eq (u : ℤ) (i : ℕ) :
    Quadrature.Residual.val a p (P.getD i nil) u = (endQ a p P u i : ℝ) := by
  rw [val_int, endQ]; push_cast; rfl

/-- **From `t = 32` to the first panel.** The tests are inequalities between rational numbers. -/
theorem panel_enter (hn : d.n = 16) {η : ℝ} {η' ε : ℚ} (hη : η ≤ η')
    (h : ∀ i : Fin d.n, |state 32 (Fin.cast hn i) - zr d σ i| ≤ d.rv i * η)
    (h₁ : ∀ i : Fin 16, |startQ σ i - endQ a p P 1 i| + d.vn i * η' ≤ w.getD i 0 * ε)
    (h₂ : ∀ k : Fin 40, |endQ a p P 1 (16 + k)| ≤ w.getD (16 + k) 0 * ε) (i : Fin 56) :
    |wide 32 32 i - Quadrature.Residual.val a p (P.getD i nil) 1| ≤ (w.getD i 0 : ℝ) * ε := by
  have e (i : ℕ) := endQ_eq (a := a) (p := p) (P := P) 1 i
  simp only [Int.cast_one] at e
  rw [e]
  refine Fin.addCases (m := 16) (n := 40) (fun j => ?_) (fun k => ?_) i
  · have k₁ := (Rat.cast_le (K := ℝ)).mpr (h₁ j)
    have k₂ := h (Fin.cast hn.symm j)
    have k₃ : zr d σ (Fin.cast hn.symm j) = (startQ σ j : ℝ) := by
      simp [zr, startQ]
    have k₄ : d.rv (Fin.cast hn.symm j) = (d.vn j : ℝ) := rfl
    rw [k₃, k₄] at k₂
    push_cast at k₁
    rw [wide_state, Fin.val_castAdd]
    have k₅ := abs_sub_le (state 32 j) (startQ σ j : ℝ) (endQ a p P 1 j)
    have k₆ : (d.vn j : ℝ) * η ≤ d.vn j * η' := mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
    have k₇ : state 32 (Fin.cast hn (Fin.cast hn.symm j)) = state 32 j := rfl
    rw [k₇] at k₂
    linarith
  · have k₁ := (Rat.cast_le (K := ℝ)).mpr (h₂ k)
    push_cast at k₁
    rw [wide_start, zero_sub, abs_neg]
    exact k₁

/-- **From the last panel to the end `t = s`.** -/
theorem panel_leave (hn : d.n = 16) {e : ℝ} {ε : ℚ} (he : e ≤ ε)
    (h : ∀ i : Fin 56, |wide 32 (5 / 3) i - Quadrature.Residual.val a p (P.getD i nil) (-1)| ≤
      (w.getD i 0 : ℝ) * e)
    (h₁ : ∀ i : Fin 16, |endQ a p P (-1) i - startQ σ i| + w.getD i 0 * ε ≤
      (nth 0 σ.del i : ℕ) / 2 ^ σ.P) (j : Fin d.n) :
    |state (5 / 3) (Fin.cast hn j) - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P := by
  have k₀ := endQ_eq (a := a) (p := p) (P := P) (-1) j
  have k₁ := (Rat.cast_le (K := ℝ)).mpr (h₁ (Fin.cast hn j))
  have k₂ := h (Fin.castAdd 40 (Fin.cast hn j))
  have k₃ : zr d σ j = (startQ σ j : ℝ) := by simp [zr, startQ]
  rw [wide_state] at k₂
  simp only [Fin.val_castAdd, Fin.val_cast] at k₁ k₂
  push_cast at k₀ k₁
  rw [k₀] at k₂
  rw [k₃]
  have k₅ := abs_sub_le (state (5 / 3) (Fin.cast hn j)) (endQ a p P (-1) j : ℝ) (startQ σ j)
  have k₆ : (w.getD j 0 : ℝ) * e ≤ w.getD j 0 * ε :=
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  linarith

/-- **The integrals from `5/3` to `32`** from the left end of the last panel. -/
theorem panel_middle {e : ℝ} {ε : ℚ} (he : e ≤ ε)
    (h : ∀ i : Fin 56, |wide 32 (5 / 3) i - Quadrature.Residual.val a p (P.getD i nil) (-1)| ≤
      (w.getD i 0 : ℝ) * e) (k : Fin 40) :
    |(∫ t in (5 / 3)..32, Tele.form k base t) - ((-endQ a p P (-1) (16 + k) : ℚ) : ℝ)| ≤
      ((w.getD (16 + k) 0 * ε : ℚ) : ℝ) := by
  have k₀ := endQ_eq (a := a) (p := p) (P := P) (-1) (16 + k)
  have k₂ := h (Fin.natAdd 16 k)
  rw [Fin.val_natAdd] at k₂
  push_cast at k₀
  rw [k₀] at k₂
  push_cast
  exact middle (k₂.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

end
end QED.ChainPilot.Twin.Space.Start
end
