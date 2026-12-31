module

public import QED.Polylog.Basic
public import QED.Polylog.LiN
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-! # The dilogarithm in the complex open unit disc -/

@[expose] public section

open Complex Set Metric QED.Polylog

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The complex dilogarithm defined by its absolutely convergent power series. -/
def complexDilog (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1)^2

private theorem dilogMajorant_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  simpa using (summable_Li (k := 2) (by norm_num) (x := 1) (by norm_num))

private theorem dilogTerm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ (n + 1) / ((n : ℂ) + 1)^2‖ ≤ 1 / ((n : ℝ) + 1)^2 := by
  rw [norm_div, norm_pow, norm_pow]
  have e : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

/-- Holomorphy of the dilogarithm on the unit disc. -/
theorem complexDilog_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ complexDilog z := by
  have h := differentiableOn_tsum_of_summable_norm (U := ball (0 : ℂ) 1)
    (F := fun n : ℕ => fun w : ℂ => w ^ (n + 1) / ((n : ℂ) + 1)^2)
    dilogMajorant_summable (fun n => by fun_prop) isOpen_ball
    (fun n w hw => dilogTerm_le (show ‖w‖ ≤ 1 from (show ‖w‖ < 1 by simpa [mem_ball, dist_zero_right] using hw).le) n)
  have hm : z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hz
  exact h.differentiableAt (isOpen_ball.mem_nhds hm)

/-- The power series majorant is at most two on the closed unit disc. -/
theorem complexDilog_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖complexDilog z‖ ≤ 2 := by
  have h := tsum_of_norm_bounded dilogMajorant_summable.hasSum (dilogTerm_le hz)
  have e : (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2) = Real.pi^2/6 := by
    have h := Li₂_one
    change (∑' n : ℕ, (1 : ℝ) ^ (n+1) / ((n:ℝ)+1)^2) = _ at h
    simpa using h
  unfold complexDilog
  rw [e] at h
  exact h.trans (by nlinarith [Real.pi_lt_d4, Real.pi_pos])

/-- On the real diameter the complex series equals the frozen real polylogarithm. -/
theorem complexDilog_real (x : ℝ) : complexDilog (x : ℂ) = (Li 2 x : ℂ) := by
  unfold complexDilog Li
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  push_cast
  rfl

end
end QED.FourLoop.MuonTau
end
