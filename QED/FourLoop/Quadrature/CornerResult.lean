/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerQuickCheck
public import QED.FourLoop.Quadrature.CornerQuote
public import QED.FourLoop.Quadrature.CornerPhysical
public import QED.FourLoop.Quadrature.CornerMatchA0
public import QED.FourLoop.Quadrature.CornerMatchA1
public import QED.FourLoop.Quadrature.CornerMatchB0
public import QED.FourLoop.Quadrature.CornerMatchB1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rigorous interval for the Källén–Sabry insertion in the massive vertex
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem ax_covers : Covers AX A :=
  ⟨ax_fits,a_meas,by intro i;cases i;exact a0_controls;exact a1_controls⟩
theorem bx_covers : Covers BX B :=
  ⟨bx_fits,b_meas,by intro i;cases i;exact b0_controls;exact b1_controls⟩

theorem scale_pos (m : ℕ) : 0 < (scale m:ℝ) := by
  rw [scale]
  push_cast
  have := Upos
  positivity

def result := valueOf A B

theorem within :
    |result - ((mix AX BX 159:ℝ)/scale 159)| ≤ totalCost :=
  quoted_error ax_covers bx_covers (quoted_integral ax_fits bx_fits)

theorem scaled_cert {x d : ℤ}
    (h : -4204822625089622765274703338386680*d < 10^34*x ∧ 10^34*x < -4204822625089622765274703338386679*d) :
    -4204822625089622765274703338386680*(d:ℝ) < 10^34*x ∧ 10^34*(x:ℝ) < -4204822625089622765274703338386679*d := by
  exact_mod_cast h

theorem enclosure :
    -0.420482262508962276527470333839 < result ∧ result < -0.420482262508962276527470333838 := by
  let x := (mix AX BX 159:ℝ)
  let d := (scale 159:ℝ)
  have num := numeric
  rw [Table.total_eq] at num
  obtain ⟨h₀,h₁⟩ := scaled_cert num
  have hd : 0 < d := scale_pos _
  have hb : -0.4204822625089622765274703338386680 < x/d := (lt_div_iff₀ hd).mpr (by linarith only [h₀])
  have ht : x/d < -0.4204822625089622765274703338386679 := (div_lt_iff₀ hd).mpr (by linarith only [h₁])
  have he : |result - x/d| ≤ totalCost := within
  have hc : totalCost < 2/10^31 := by norm_num [totalCost,regCost,smoothCost,triCost,fee]
  constructor <;> linarith only [hb,ht,(abs_le.mp he).1,(abs_le.mp he).2,hc]

theorem representation : Has μ euclidean result ∧ Has μ spectral result :=
  two_forms (coupled ax_covers bx_covers)

theorem scalar :
    IntegrableOn euclidean J ∧ IntegrableOn spectral J ∧
    (∫ x in J, euclidean x) = ∫ d in J, spectral d ∧
    -0.420482262508962276527470333839 < (∫ x in J, euclidean x) ∧
    (∫ x in J, euclidean x) < -0.420482262508962276527470333838 := by
  obtain ⟨h,g⟩ := representation
  refine ⟨h.1,g.1,h.2.trans g.2.symm,?_⟩
  have he : (∫ x in J, euclidean x) = result := h.2
  rw [he]
  exact enclosure

end
end QFT.Corner
end
