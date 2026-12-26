/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.AdaptiveBisect

/-!
# Rational certificates for complex integrals in any finite dimension
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
namespace Adaptive
open Complex
variable {f : Point n → ℂ}

structure Disc where
  a : ℚ
  b : ℚ
  r : ℚ
  deriving Repr, DecidableEq

namespace Disc
def center (d : Disc) : ℂ := d.a + d.b * I
def Covers (d : Disc) (z : ℂ) := ‖z - center d‖ ≤ (d.r:ℝ)
def mid (d e : Disc) : Disc :=
  ⟨(d.a + e.a)/2,(d.b + e.b)/2,(d.r + e.r)/2⟩

variable {d e : Disc} {z w : ℂ}
theorem nonneg (h : d.Covers z) : 0 ≤ (d.r:ℝ) := (norm_nonneg _).trans h
theorem center_mid (d e : Disc) : (d.mid e).center = (d.center + e.center)/2 := by
  simp only [mid,center]
  push_cast
  ring
theorem rad_mid (d e : Disc) : ((d.mid e).r:ℝ) = ((d.r:ℝ) + e.r)/2 := by
  simp [mid]

theorem average (h : d.Covers z) (g : e.Covers w) : (d.mid e).Covers ((z+w)/2) := by
  rw [Covers,rad_mid,center_mid,← sub_div]
  rw [show z + w - (d.center + e.center) = z-d.center + (w-e.center) by abel,norm_div]
  norm_num
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h g)) (by norm_num)

theorem box (hf : ContinuousOn f (cube n))
    (hg : ∀ x ∈ cube n, d.Covers (f x)) : d.Covers (mean f) := by
  have hu : IsFiniteMeasure (volume.restrict (cube n)) :=
    isFiniteMeasure_restrict.mpr compact.measure_lt_top.ne
  have hh := norm_integral_le_of_norm_le_const
    (f:=fun x => f x - d.center) (C:=(d.r:ℝ))
    (μ:=volume.restrict (cube n)) ((ae_restrict_mem compact.measurableSet).mono hg)
  rw [integral_sub (hf.integrableOn_compact compact) (integrable_const _),setIntegral_const,
    square_volume,one_smul,Measure.real,Measure.restrict_apply_univ,← Measure.real,square_volume,mul_one] at hh
  exact hh
end Disc

inductive Tree (n : ℕ) where
  | leaf (value : Disc)
  | cut (axis : Fin n) (lo hi : Tree n)
  deriving Repr

namespace Tree

def result : Tree n → Disc
  | .leaf v => v
  | .cut _ l h => l.result.mid h.result

/-- Each terminal box needs only a uniform bound on the values in that box. -/
def Valid : Tree n → (Point n → ℂ) → Prop
  | .leaf v, g => ∀ x ∈ cube n, v.Covers (g x)
  | .cut i l h, g => l.Valid (g ∘ piece i false) ∧ h.Valid (g ∘ piece i true)

theorem sound {T : Tree n} (hf : ContinuousOn f (cube n)) (h : T.Valid f) :
    T.result.Covers (mean f) := by
  induction T generalizing f with
  | leaf v => exact Disc.box hf h
  | cut i l u a b =>
    rw [result,split_mean i hf]
    exact Disc.average (a (half_continuous _ _ hf) h.1) (b (half_continuous _ _ hf) h.2)

end Tree
end Adaptive

end
end QFT.PowerSimplex
end
