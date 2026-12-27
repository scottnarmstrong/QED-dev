/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceAverages
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Differentiation of the averages in the second square

At fixed angles the letters are explicit functions of the two squares. Away from `s = t` the three
lines do not vanish, so the average of `A⁻ⁱ B⁻ʲ C⁻ᵏ` may be differentiated under the integral.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Flow

/-- The derivative of `A⁻ⁱ B⁻ʲ C⁻ᵏ` in `t` at fixed angles, multiplied by `t`. -/
def drift (i j k : ℤ) (x : Letters) : ℂ :=
  -(j : ℂ) * (x 1 + x 4 / 2) * power i (j + 1) k x -
    (k : ℂ) * (x 1 + (x 2 + x 4) / 2) * power i j (k + 1) x

variable {s t : ℝ}

theorem inner_moves (ht : 0 < t) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t => point s t w 2) (point s t w 2 / 2 / (t : ℂ)) t := by
  have h := ((((hasDerivAt_sqrt ht.ne').const_mul (√s)).const_mul 2).mul_const
    (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2)).ofReal_comp
  refine h.congr_deriv ?_
  simp only [point, Fin.isValue, Matrix.cons_val]
  norm_cast
  have h₁ := sq_sqrt ht.le
  have h₂ := (sqrt_pos.mpr ht).ne'
  field_simp
  linear_combination
    -(√s * (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2)) * h₁

theorem side_moves (ht : 0 < t) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t => point s t w 4) (point s t w 4 / 2 / (t : ℂ)) t := by
  have h := (((hasDerivAt_sqrt ht.ne').mul_const (cos w.2.1)).ofReal_comp).const_mul
    (2 * Complex.I)
  refine h.congr_deriv ?_
  simp only [point, Fin.isValue, Matrix.cons_val]
  have h₁ : (√t : ℂ) ^ 2 = t := by exact_mod_cast sq_sqrt ht.le
  have h₂ : (√t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr ht).ne'
  have h₃ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp
  linear_combination -Complex.cos w.2.1 * h₁

theorem square_moves (t : ℝ) (w : ℝ × ℝ × ℝ) : HasDerivAt (fun t => point s t w 1) 1 t := by
  exact ((hasDerivAt_id t).ofReal_comp).congr_deriv Complex.ofReal_one

/-- The derivative at fixed angles. -/
theorem power_moves (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t => power i j k (point s t w)) (drift i j k (point s t w) / (t : ℂ)) t := by
  have h₃ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have d₁ := square_moves (s := s) t w
  have d₂ := inner_moves (s := s) ht w
  have d₄ := side_moves (s := s) ht w
  have hB : HasDerivAt (fun t => lineB (point s t w))
      ((point s t w 1 + point s t w 4 / 2) / (t : ℂ)) t := by
    refine (d₁.fun_add d₄).congr_deriv ?_
    rw [point_one]
    field_simp
  have hC : HasDerivAt (fun t => lineC (point s t w))
      ((point s t w 1 + (point s t w 2 + point s t w 4) / 2) / (t : ℂ)) t := by
    refine ((((d₁.const_add (s : ℂ)).fun_add d₂).add_const (point s t w 3)).fun_add
      d₄).congr_deriv ?_
    rw [point_one]
    field_simp
    ring
  have pB := RotMean.zpow_neg_deriv hB (lineB_ne ht s w) j
  have pC := RotMean.zpow_neg_deriv hC (lineC_ne hs ht h w) k
  refine ((pB.const_mul (lineA (point s t w) ^ (-i))).fun_mul pC).congr_deriv ?_
  simp only [drift, power]
  ring

/-- The squares `t` at which no line vanishes. -/
def away (s : ℝ) : Set ℝ := {t | 0 < t ∧ s ≠ t}

theorem away_open (s : ℝ) : IsOpen (away s) :=
  (isOpen_lt continuous_const continuous_id).inter (isOpen_ne_fun continuous_const continuous_id)

theorem joint_point (s : ℝ) (i : Fin 5) :
    Continuous fun z : ℝ × ℝ × ℝ × ℝ => point s z.1 z.2 i := by
  fin_cases i <;> simp only [point, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem joint_power (hs : 0 < s) (i j k : ℤ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => power i j k (point s z.1 z.2)) (away s ×ˢ univ) := by
  have h := joint_point s
  have hA : Continuous fun z : ℝ × ℝ × ℝ × ℝ => lineA (point s z.1 z.2) := (h 0).add (h 3)
  have hB : Continuous fun z : ℝ × ℝ × ℝ × ℝ => lineB (point s z.1 z.2) := (h 1).add (h 4)
  have hC : Continuous fun z : ℝ × ℝ × ℝ × ℝ => lineC (point s z.1 z.2) :=
    ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)
  exact ((hA.continuousOn.zpow₀ _ fun z _ => .inl (lineA_ne hs _ _)).mul
    (hB.continuousOn.zpow₀ _ fun z hz => .inl (lineB_ne hz.1.1 _ _))).mul
      (hC.continuousOn.zpow₀ _ fun z hz => .inl (lineC_ne hs hz.1.1 hz.1.2 _))

theorem joint_drift (hs : 0 < s) (i j k : ℤ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => drift i j k (point s z.1 z.2)) (away s ×ˢ univ) := by
  have h₁ := joint_point s 1
  have h₂ := joint_point s 2
  have h₄ := joint_point s 4
  have c₁ : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
      -(j : ℂ) * (point s z.1 z.2 1 + point s z.1 z.2 4 / 2) := by fun_prop
  have c₂ : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
      (k : ℂ) * (point s z.1 z.2 1 + (point s z.1 z.2 2 + point s z.1 z.2 4) / 2) := by fun_prop
  exact (c₁.continuousOn.mul (joint_power hs i (j + 1) k)).sub
    (c₂.continuousOn.mul (joint_power hs i j (k + 1)))

theorem drift_cont (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) :
    Continuous fun w => drift i j k (point s t w) :=
  (joint_drift hs i j k).comp_continuous (f := fun w => (t, w)) (by fun_prop)
    fun _ => ⟨⟨ht, h⟩, trivial⟩

/-- Differentiation of the complex average under the integral. -/
theorem mean_deriv (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) :
    HasDerivAt (fun t => mean (power i j k) s t) (mean (drift i j k) s t / (t : ℂ)) t := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((away_open s).mem_nhds (show t ∈ away s from ⟨ht, h⟩))
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => (jacobian z.2 : ℂ) *
      (drift i j k (point s z.1 z.2) / (z.1 : ℂ))) (Metric.closedBall t ε ×ˢ angles) := by
    have hj : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (jacobian z.2 : ℂ) :=
      Complex.continuous_ofReal.comp (jacobian_cont.comp continuous_snd)
    have hz : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1 : ℂ) := by fun_prop
    exact hj.continuousOn.mul (((joint_drift hs i j k).mono fun z hz => ⟨hb hz.1, trivial⟩).div
      hz.continuousOn fun z hz => Complex.ofReal_ne_zero.mpr (hb hz.1).1.ne')
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t ε).prod angles_compact).exists_bound_of_continuousOn hc
  have ma : MeasurableSet angles := angles_compact.measurableSet
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict angles) (F := fun t w => (jacobian w : ℂ) * power i j k (point s t w))
    (F' := fun t w => (jacobian w : ℂ) * (drift i j k (point s t w) / (t : ℂ)))
    (bound := fun _ => M) (Metric.closedBall_mem_nhds t hε)
    (((away_open s).eventually_mem (show t ∈ away s from ⟨ht, h⟩)).mono fun x hx =>
      (mean_int (power_cont hs hx.1 hx.2 i j k)).aestronglyMeasurable)
    (mean_int (power_cont hs ht h i j k))
    ((Complex.continuous_ofReal.comp jacobian_cont).mul
      ((drift_cont hs ht h i j k).div_const _)).aestronglyMeasurable
    (ae_restrict_of_forall_mem ma fun w hw x hx => hM (x, w) ⟨hx, hw⟩)
    (integrableOn_const angles_compact.measure_lt_top.ne)
    (Eventually.of_forall fun w x hx =>
      (power_moves hs (hb hx).1 (hb hx).2 i j k w).const_mul _)).2
  refine (hd.const_mul (((2 / π ^ 2 : ℝ) : ℂ))).congr_deriv ?_
  have e (w : ℝ × ℝ × ℝ) : (jacobian w : ℂ) * (drift i j k (point s t w) / (t : ℂ)) =
      (jacobian w : ℂ) * drift i j k (point s t w) * (t : ℂ)⁻¹ := by ring
  simp only [e, mean]
  rw [integral_mul_const]
  ring

/-- **The derivative of an average in the second square.** -/
theorem average_deriv (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) :
    HasDerivAt (fun t => average i j k s t) ((mean (drift i j k) s t).re / t) t := by
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (mean_deriv hs ht h i j k))
  refine hd.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.div_ofReal_re]

end Flow
end
end QED.ChainPilot.Twin.Space
end
