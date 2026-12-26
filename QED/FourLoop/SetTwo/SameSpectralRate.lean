/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralEighth

/-!
# A common rate for the three marked propagators, without a mass-separation condition
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QFT.Corner (J lambdaRoot inside)
open QED.ChainPilot.Insert (vertex_size ratio_half)

namespace Spectral
variable {z w a b : ℝ}

open QED.Chain.ChainB QED.TwoLoop.UnitVPLink
variable {q : ℝ}

theorem root_ratio (hq : 0 ≤ q) (ha : 0 < a) :
    q / (q + a^2) ≤ √q/a := by
  simpa [Real.sqrt_sq ha.le] using ratio_half hq (sq_pos_of_pos ha) one_pos

theorem quarter_ratio (hq : 0 ≤ q) (ha : 0 < a) :
    q / (q + a^2) ≤ fourth q / √a := by
  have hn : 0 ≤ q / (q+a^2) := by positivity
  have hh : q / (q+a^2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hp := fourth_nn q
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow (fourth q),fourth_sq,sq_sqrt ha.le]
  exact (sq_le hn hh).trans (root_ratio hq ha)

theorem ir (hx : x ∈ J) (ha : 0 < a) :
    setCDeltaAlpha x ^ 2 * (a^2 / (setCKQ x+a^2)) ≤ √(setCKQ x) * (16*a) := by
  have hq := qnn hx
  refine (mul_le_mul_of_nonneg_right (lower_sq hx) (by positivity :
    0 ≤ a^2 / (setCKQ x+a^2))).trans ?_
  rw [show 16*setCKQ x*(a^2/(setCKQ x+a^2)) =
    16*a^2*(setCKQ x/(setCKQ x+a^2)) by ring]
  refine (mul_le_mul_of_nonneg_left (root_ratio hq ha) (by positivity : 0 ≤ 16*a^2)).trans_eq ?_
  field_simp

theorem uv (hx : x ∈ J) (hb : 0 < b) :
    setCDeltaAlpha x ^ 2 * (setCKQ x / (setCKQ x+b^2)) ≤ √(setCKQ x) * (64/√b) := by
  have hq := qnn hx
  refine (mul_le_mul (upper_sq hx) (quarter_ratio hq hb) (by positivity)
    (mul_nonneg (by norm_num) (fourth_nn _))).trans_eq ?_
  rw [← fourth_sq (setCKQ x)]
  ring

theorem cube_loss {r : ℝ} (hr : 0 ≤ r)   :
    1-r^3 ≤ 3*(1-r) := by
  nlinarith only [mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ r+2 by linarith)]

theorem loss (hx : x ∈ J) (ha : 0 < a) (hab : a ≤ b) :
    setCDeltaAlpha x ^ 2 * (1-dressing a b x) ≤
      √(setCKQ x) * (3 * (16*a + 64/√b)) := by
  have hq := qnn hx
  have hb := ha.trans_le hab
  obtain ⟨h0,_⟩ := photonD_bounds ha hab hq
  have he : 1-setCKQ x*photonD a b (setCKQ x) =
      a^2 / (setCKQ x+a^2) + setCKQ x/(setCKQ x+b^2) := by
    rw [photonD]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (cube_loss h0) (sq_nonneg _)).trans ?_
  rw [he]
  linarith only [ir hx ha,uv hx hb]

theorem point_rate (hx : x ∈ J) (ha : 0 < a) (hab : a ≤ b) :
    ‖scalar x * dressing a b x - scalar x‖ ≤ lambdaRoot x * (3 * (16*a + 64/√b)) := by
  have hn := sub_nonneg.mpr (dressing_bounds ha hab hx).2
  rw [norm_sub_rev]
  rw [show scalar x - scalar x * dressing a b x = scalar x * (1-dressing a b x) by ring,
    scalar,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (setCDeltaAlpha x)),abs_of_nonneg hn,
    mul_assoc,lambdaRoot,mul_assoc]
  exact mul_le_mul_of_nonneg_left (loss hx ha hab) (abs_nonneg _)

theorem photon_rate (ha : 0 < a) (hab : a ≤ b) :
    |(∫ x, scalar x * dressing a b x ∂μ) - value| ≤ 1224 * (16*a + 64/√b) := by
  rw [← scalar_formula.2,← integral_sub (dressed_int scalar_formula.1 ha hab) scalar_formula.1,
      ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (vertex_size.1.mul_const (3 * (16*a + 64/√b)))
    (inside.mono fun _ hx => point_rate hx ha hab)).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right vertex_size.2 (by positivity :
    0 ≤ 3 * (16*a + 64/√b))).trans_eq (by ring)

def radius (R : PV) (a b : ℝ) :=
  2 * (6528 / fourth R.a + 6528 / fourth R.b) + 1224 * (16*a + 64/√b)

theorem simultaneous (R : PV) (ha : 0 < a) (hab : a ≤ b) :
    |R.marked a b - value| ≤ radius R a b :=
  (abs_sub_le _ _ _).trans (add_le_add (uniform_mass R ha hab) (photon_rate ha hab))


end Spectral

end
end QED.ChainPilot.Same
end
