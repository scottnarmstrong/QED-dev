/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureMesh
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite center using only polynomial coefficients, rational nodes and endpoint moments
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def upperValue (q : Terms n) (S : Box n) := (read q S.hi).re

def localTerms (m : ℕ) (p q : Terms n) (S : Box n) :=
  partialSum m (upperValue q S) p q

/-- All operations in the center are finite. The bit count m controls
truncation and leaves the input polynomials unchanged. -/
def center (d k m : ℕ) (p q : Terms n) :=
  output (tile (n:=n) (d:=d) (k:=k) (m:=m)) fun i => localTerms m p q (tile i)

theorem center_bound (m : ℕ) (hk : 0 < k) (he : Edge (pull k f) B)
    (hf : IntegrableOn f (simplexSet n)) (hg : Denominator d g)
    (hp : Identity e g f p) (hq : DenIdentity d g q) (hd : d = e+(n+1)) :
    ‖(∫ x in simplexSet n, f x) - center d k m p q‖ ≤ (1/2:ℝ)^m * B := by
  have hu (S : Box n) : upperValue q S = raw d g (aug S.hi) := by
    rw [upperValue,read,hq _ (aug_pos S.top),Complex.ofReal_re]
  simp only [center,localTerms,hu]
  exact (certificate k m hg).result hk (by positivity) he hf hg hp hq hd

theorem fits_tolerance {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ m : ℕ, (1/2:ℝ)^m * B < η := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_const B
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds hη)).exists

theorem with_rounding {z w : ℂ} {r : ℝ} (m : ℕ)
    (hv : ‖z-w‖ ≤ (1/2:ℝ)^m * B) {v : ℂ} (hr : ‖w-v‖ ≤ r) :
    ‖z-v‖ ≤ (1/2:ℝ)^m * B + r :=
  (norm_sub_le_norm_sub_add_norm_sub z w v).trans (add_le_add hv hr)

end
end QFT.Cubature
end
