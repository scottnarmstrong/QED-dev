module

public import QED.Numerics.Interval
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Certified exponential step ratios for the two trapezoid grids -/

@[expose] public section

open QED.Numerics

namespace QED.FourLoop.MuonTau

/-- The scale used to generate logistic-grid exponentials. -/
def gridScale : ℕ := 2 ^ 256 * 2 ^ 256

instance : NeZero gridScale := ⟨by unfold gridScale; positivity⟩

abbrev GridInterval := Interval gridScale
deriving instance DecidableEq for Interval

/-- An outward-rounded enclosure of the exponential step of size `1/7`. -/
def expStep7 : GridInterval := ⟨15466777886258817278526580133785776751253353815484072627431859414275385989317490660455687255860500511827535408623469643410866237667974471945373871588239329, 15466777886258817278526580133785776751253353815484072627431859414275385989317490660455687255860500511827535408623469643410866237667974471945373871588239330, true⟩

/-- The Taylor bound proves the step enclosure. -/
theorem expStep7_mem : Real.exp (1 / 7) ∈ expStep7 := by
  have h := Real.exp_bound (x := (1 / 7 : ℝ)) (n := 80) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  intro _
  change (15466777886258817278526580133785776751253353815484072627431859414275385989317490660455687255860500511827535408623469643410866237667974471945373871588239329 : ℝ) / (gridScale : ℝ) ≤ Real.exp (1 / 7) ∧
    Real.exp (1 / 7) ≤ (15466777886258817278526580133785776751253353815484072627431859414275385989317490660455687255860500511827535408623469643410866237667974471945373871588239330 : ℝ) / (gridScale : ℝ)
  norm_num [gridScale]
  constructor <;> linarith [h.1, h.2]

/-- An outward-rounded enclosure of the exponential step of size `1/11`. -/
def expStep11 : GridInterval := ⟨14683821500582316099595033565850977603511507094955930895882767484891066173425938336143526026017988082151802267926876612984261508072519864841466338503340563, 14683821500582316099595033565850977603511507094955930895882767484891066173425938336143526026017988082151802267926876612984261508072519864841466338503340564, true⟩

/-- The Taylor bound proves the step enclosure. -/
theorem expStep11_mem : Real.exp (1 / 11) ∈ expStep11 := by
  have h := Real.exp_bound (x := (1 / 11 : ℝ)) (n := 80) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  intro _
  change (14683821500582316099595033565850977603511507094955930895882767484891066173425938336143526026017988082151802267926876612984261508072519864841466338503340563 : ℝ) / (gridScale : ℝ) ≤ Real.exp (1 / 11) ∧
    Real.exp (1 / 11) ≤ (14683821500582316099595033565850977603511507094955930895882767484891066173425938336143526026017988082151802267926876612984261508072519864841466338503340564 : ℝ) / (gridScale : ℝ)
  norm_num [gridScale]
  constructor <;> linarith [h.1, h.2]

end QED.FourLoop.MuonTau
end
