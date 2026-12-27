/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProfile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integrable majorant for the product of two signed densities
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
abbrev Kernel := ℝ × ℝ → ℝ
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}

structure Bound (K : Kernel) (B : ℝ) : Prop where
  pos : 0 ≤ B
  meas : AEStronglyMeasurable K square
  bound : ∀ᵐ v ∂square, |K v| ≤ B

def test (f g : ℝ → ℝ) (K : Kernel) (v : ℝ × ℝ) := f v.1 * g v.2 * K v

def envelope (f g : ℝ → ℝ) (B : ℝ) (v : ℝ × ℝ) := |f v.1| * |g v.2| * B

theorem envelope_int (hf : Integrable f μ) (hg : Integrable g μ) (B : ℝ) :
    Integrable (envelope f g B) square := (hf.abs.mul_prod hg.abs).mul_const B

theorem Bound.estimate (h : Bound K B) (f g : ℝ → ℝ) :
    ∀ᵐ v ∂square, ‖test f g K v‖ ≤ envelope f g B v := by
  filter_upwards [h.bound] with z hz
  rw [test,envelope,Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem Bound.product (h : Bound K B) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (test f g K) square :=
  (envelope_int hf hg B).mono' ((hf.mul_prod hg).aestronglyMeasurable.mul h.meas) (h.estimate f g)

theorem Bound.cost (h : Bound K B) (hf : Integrable f μ) (hg : Integrable g μ) :
    |∫ v, test f g K v ∂square| ≤ size f * size g * B := by
  have hu : (∫ v, envelope f g B v ∂square) = size f * size g * B := by
    unfold envelope size
    rw [integral_mul_const,integral_prod_mul (fun w => |f w|) (fun w => |g w|)]
  rw [←Real.norm_eq_abs,←hu]
  exact norm_integral_le_of_norm_le (envelope_int hf hg B) (h.estimate f g)
end
end QED.ChainPilot.Twin
end
