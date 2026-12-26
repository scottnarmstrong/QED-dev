/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPReplace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One common half-plane for the regulated dispersion atoms
-/

@[expose] public section
open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.ChainPilot.Spectral QED.OrderNine
namespace QED.ChainPilot.Dispersion.Continuation
noncomputable section
variable {P : Params} {D : Ct} {m M x ε s : ℝ} {z : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
open QFT.Fold.Extension (height)

def region (m : ℝ) := {z : ℂ | -(m^2) < height z}

theorem opened (m : ℝ) : IsOpen (region m) :=
  isOpen_lt continuous_const (by unfold height; fun_prop)

theorem real {s : ℝ} (hs : -(m^2) < s) : (s:ℂ) ∈ region m := by
  change -(m^2) < height _
  simpa only [height,ofReal_re,ofReal_im,mul_zero,sub_zero] using hs

def pole (M x ε : ℝ) (z : ℂ) := (M:ℂ)^2 + (B x:ℂ)*z - ε*I

theorem at_real (M x ε s : ℝ) : pole M x ε s = den M x ε s := by
  simp [pole,den,B,vacuumPolarizationFeynmanMass]

theorem project (M x ε : ℝ) (z : ℂ) :
    height (pole M x ε z) = M^2 + B x * height z + 2*ε := by
  simp [pole,height,pow_two]
  ring

theorem quarter (_hx : x ∈ Ioo (0:ℝ) 1) : B x ≤ 1/4 := by
  unfold B
  nlinarith [sq_nonneg (x-1/2)]

theorem large (hm : 0 < m) (hM : m ≤ M) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 0 ≤ ε) (hz : z ∈ region m) :
    m^2/4 ≤ ‖pole M x ε z‖ := by
  have h (a : ℂ) : height a ≤ 3*‖a‖ := by
    unfold height
    linarith [re_le_norm a,neg_le_abs a.im,abs_im_le_norm a]
  have hg := h (pole M x ε z)
  rw [project] at hg
  have hh : -(m^2) < height z := hz
  have ht := mul_le_mul_of_nonneg_left hh.le (b_pos hx).le
  have hu := mul_le_mul_of_nonneg_right (quarter hx) (sq_nonneg m)
  linarith [pow_le_pow_left₀ hm.le hM 2]

theorem nz (hm : 0 < m) (hM : m ≤ M) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 0 ≤ ε) (hz : z ∈ region m) : pole M x ε z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (large hm hM hx he hz))

theorem reciprocal (hm : 0 < m) (hM : m ≤ M) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 0 ≤ ε) (hz : z ∈ region m) :
    ‖(pole M x ε z)⁻¹‖ ≤ (m^2/4)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by positivity) (large hm hM hx he hz)
end
end QED.ChainPilot.Dispersion.Continuation
end
