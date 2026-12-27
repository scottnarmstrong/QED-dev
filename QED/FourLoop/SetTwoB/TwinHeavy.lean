/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A simultaneous heavy-mass error bound with unrestricted Pauli–Villars coefficients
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
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}

def against (f : ℝ → ℝ) (K : Kernel) := ∫ v, test f f K v ∂square

def target (K : Kernel) := against (profile 1) K

theorem expand (h : Bound K B) (R : PV) :
    against (mixed R) K - target K =
      (∫ v, test (error R) (mixed R) K v ∂square) +
        ∫ v, test (profile 1) (error R) K v ∂square := by
  have hm := mixed_int R
  have he := error_int R
  have hp := finite (a:=1) le_rfl
  rw [target,against,against,← integral_sub (h.product hm hm) (h.product hp hp),
    ← integral_add (h.product he hm) (h.product hp he)]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  unfold test error
  ring

theorem size_pos (f : ℝ → ℝ) : 0 ≤ size f := integral_nonneg fun _ => abs_nonneg _

theorem heavy (h : Bound K B) (R : PV) (hl : 0 < L) (ha : L^4 ≤ R.a) (hb : L^4 ≤ R.b) :
    |against (mixed R) K - target K| ≤ 8*B/L := by
  have he := error_int R
  have hi := escape R hl ha hb
  rw [expand h R]
  refine (abs_add_le _ _).trans ((add_le_add (h.cost he (mixed_int R))
    (h.cost (finite le_rfl) he)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul hi (mixed_size R) (size_pos _) (by positivity)) h.pos
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul unit_size hi (size_pos _) zero_le_one) h.pos
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem heavy_tolerance (h : Bound K B) {η : ℝ} (hη : 0 < η) :
    ∃ L > (0:ℝ), ∀ R : PV, L^4 ≤ R.a → L^4 ≤ R.b → |against (mixed R) K - target K| < η := by
  let L := max 1 (8*B/η+1)
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L,hl,fun R ha hb => (heavy h R hl ha hb).trans_lt ?_⟩
  rw [div_lt_iff₀ hl,mul_comm η,← div_lt_iff₀ hη]
  exact lt_max_of_lt_right (lt_add_one _)
end
end QED.ChainPilot.Twin
end
