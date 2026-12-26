/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.ChordConvergence
public import QED.DimReg.IBP
public import QED.DimReg.ThreeLoopLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual integration-by-parts identities on the chord convergence line

Any finite list of integer shifts and dimension offsets works sufficiently
far to the right on the same line. This part does not require a continuation
or a sector decomposition.
-/

@[expose] public section

open Filter MvPolynomial QED.DimReg QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)

namespace QED.OpenPilot

variable {L E : ℕ} {B : Incidence E L}

/-- Every fixed affine shift enters the open tube. -/
theorem eventually_chord (c : Cover B) (hN : 0 < L + E)
    (n : Fin (L+E) → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, LPConvergent (graph B).toFamily.lpPoly
      (lineNu (weight c) n l) (lineD (3*(L+E)) d₀ l) := by
  let D := d₀.re / (6 * ((L+E:ℕ):ℝ))
  have h : ∀ᶠ l in atRe, ∀ i : Fin (L+E),
      |(n i:ℝ) - D * (weight c i:ℝ)| < (l.re + D)/2 := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_re_gt (2*|(n i:ℝ) - D * (weight c i:ℝ)| - D)] with l hl
    linarith
  filter_upwards [eventually_re_gt (-D), h] with l hl h
  refine chord_converges c _ _ (show 0 < l.re + D by linarith) ?_ ?_
  · have hpos : (0:ℝ) < ↑(L+E:ℕ) := by exact_mod_cast hN
    simp only [lineD, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero]
    dsimp only [D]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  · intro i
    simp only [lineNu, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, zero_mul, sub_zero]
    convert h i using 2
    ring

/-- The actual LP equation for one parameter, before analytic continuation. -/
def IBPAt (B : Incidence E L) (ν : Fin (L+E) → ℂ) (d : ℂ) (i : Fin (L+E)) : Prop :=
    let G := (graph B).toFamily.lpPoly
    let P := (graph B).symU + (graph B).symF
    let R := X i * pderiv i P
    ν i * lpIntegral G ν d =
      d / 2 * ∑ α ∈ R.support, (R.coeff α : ℂ) * lpIntegral G (shiftExp ν α) (d+2)

/-- All parameter derivatives hold on one right half-plane per base label. -/
theorem eventually_ibp (c : Cover B) (hN : 0 < L + E)
    (n : Fin (L+E) → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, ∀ i, IBPAt B (lineNu (weight c) n l) (lineD (3*(L+E)) d₀ l) i := by
  refine eventually_all.2 fun i => ?_
  let P := (graph B).symU + (graph B).symF
  let R := X i * pderiv i P
  have h : ∀ᶠ l in atRe, ∀ α : ↥R.support, LPConvergent (graph B).toFamily.lpPoly
      (shiftExp (lineNu (weight c) n l) α.val) (lineD (3*(L+E)) d₀ l + 2) := by
    refine eventually_all.2 fun α => ?_
    filter_upwards [eventually_chord c hN (fun j => n j + (α.val j : ℤ)) (d₀+2)] with l hl
    have hν : shiftExp (lineNu (weight c) n l) α.val =
        lineNu (weight c) (fun j => n j + (α.val j : ℤ)) l := by
      ext1 j
      simp only [shiftExp,lineNu,Int.cast_add,Int.cast_natCast]
      ring
    rw [hν, show lineD (3*(L+E)) d₀ l + 2 = lineD (3*(L+E)) (d₀+2) l by unfold lineD; ring]
    exact hl
  filter_upwards [eventually_chord c hN n d₀, h] with l hl h
  exact lpIntegral_ibp (P := P)
    (fun _ hx => (graph B).lpPoly_toFamily_pos (routing B).spans hx)
    i _ _ hl fun α hα => h ⟨α,hα⟩

end QED.OpenPilot
end
