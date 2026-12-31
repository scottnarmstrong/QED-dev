module

public import QED.FourLoop.MuonTau.Algebra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Interval goals and the signed conversion of the twelve rows. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

/-- Independent numerical obligations over the complete closed input intervals. -/
structure Bounds : Prop where
  Ia_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    singleIa yμ ∈ Set.Ioo (2.264474347e-7 : ℝ) 2.264474556e-7
  Ia_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    singleIa yτ ∈ Set.Ioo (8.0232e-10 : ℝ) 8.0254e-10
  Ia_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    mixedIa yμ yτ ∈ Set.Ioo (1.199341e-12 : ℝ) 1.199660e-12
  Ib_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    singleIb yμ ∈ Set.Ioo (0.00000170415318 : ℝ) 0.00000170415334
  Ib_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    singleIb yτ ∈ Set.Ioo (6.02822e-9 : ℝ) 6.02982e-9
  Ib_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    mixedIb yμ yτ ∈ Set.Ioo (1.40972e-12 : ℝ) 1.41010e-12
  IIa_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    singleIIa yμ ∈ Set.Ioo (-0.00008645051961 : ℝ) (-0.00008645051242)
  IIa_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    singleIIa yτ ∈ Set.Ioo (-4.56716e-7 : ℝ) (-4.56600e-7)
  IIc_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    singleIIc yμ ∈ Set.Ioo (-0.00009510125070 : ℝ) (-0.00009510124343)
  IIc_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    singleIIc yτ ∈ Set.Ioo (-7.17758e-7 : ℝ) (-7.17588e-7)
  IIc_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    mixedIIc yμ yτ ∈ Set.Ioo (-1.18849e-7 : ℝ) (-1.18825e-7)

private theorem coefficient_bounds (b : Bounds) {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    let row := fun G : Family => G.single yμ + G.single yτ + G.mixed yμ yτ
    row .Ia + row .Ib + row .IIa + row .IIc ∈
      Set.Ioo (-0.000180907659546239 : ℝ) (-0.00018090733308464) := by
  simp only [Family.single, Family.mixed, mixedIIa_zero, Set.mem_Ioo]
  obtain ⟨l0, u0⟩ := b.Ia_muon hμ
  obtain ⟨l1, u1⟩ := b.Ia_tau hτ
  obtain ⟨l2, u2⟩ := b.Ia_both hμ hτ
  obtain ⟨l3, u3⟩ := b.Ib_muon hμ
  obtain ⟨l4, u4⟩ := b.Ib_tau hτ
  obtain ⟨l5, u5⟩ := b.Ib_both hμ hτ
  obtain ⟨l6, u6⟩ := b.IIa_muon hμ
  obtain ⟨l7, u7⟩ := b.IIa_tau hτ
  obtain ⟨l8, u8⟩ := b.IIc_muon hμ
  obtain ⟨l9, u9⟩ := b.IIc_tau hτ
  obtain ⟨l10, u10⟩ := b.IIc_both hμ hτ
  constructor
  · linarith only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]

/-- The negative coefficient reverses the endpoint used for the reciprocal fourth power. -/
theorem convert_bounds {a c : ℝ}
    (ha : a ∈ Set.Icc (137.035999156 : ℝ) 137.035999198)
    (hc : c ∈ Set.Ioo (-0.000180907659546239 : ℝ) (-0.00018090733308464)) :
    (1 / (a * Real.pi)) ^ 4 * c ∈ Set.Ioo (-5.266460e-15 : ℝ) (-5.266450e-15) := by
  have ha₀ : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hl : (137.035999156 * 3.14159265358979323846 : ℝ) ^ 4 ≤ (a * Real.pi) ^ 4 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul ha.1 Real.pi_gt_d20.le (by positivity) ha₀.le) _
  have hu : (a * Real.pi) ^ 4 ≤ (137.035999198 * 3.14159265358979323847 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul ha.2 Real.pi_lt_d20.le Real.pi_pos.le (by positivity)) _
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, Set.mem_Ioo,
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · linarith only [hl, hc.1]
  · linarith only [hu, hc.2]

/-- The eleven open intervals and the exact zero suffice even with the full coupling range. -/
theorem Bounds.subtotal_mem (b : Bounds) {yμ yτ aInv : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604)
    (ha : aInv ∈ Set.Icc (137.035999156 : ℝ) 137.035999198) :
    subtotal yμ yτ aInv ∈ Set.Ioo (-5.266460e-15 : ℝ) (-5.266450e-15) :=
  convert_bounds ha (coefficient_bounds b hμ hτ)

end QED.FourLoop.MuonTau

end
