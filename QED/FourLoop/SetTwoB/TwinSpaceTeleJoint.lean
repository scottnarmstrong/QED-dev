/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTeleComp
import QED.FourLoop.SetTwoB.TwinSpaceFlowBase
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases

/-!
# The averages as functions of both photon squares

Away from the diagonal the averages and their two partial derivatives are continuous in the pair
`s, t`. Therefore they are differentiable along the lines on which `t - s` is constant, and the
derivative there is the sum of the two partial derivatives.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Tele
noncomputable section
open Flow

variable {s t d : ℝ}

/-- The pairs of different positive numbers. -/
def region : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2}

theorem region_open : IsOpen region :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))

/-- An average is continuous in both squares if its integrand is. -/
theorem mean_joint {F : Letters → ℂ}
    (hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => F (point z.1.1 z.1.2 z.2))
      (region ×ˢ univ)) : ContinuousOn (fun z : ℝ × ℝ => mean F z.1 z.2) region := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (region_open.mem_nhds hz)
  have hj : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (jacobian z.2 : ℂ) :=
    Complex.continuous_ofReal.comp (jacobian_cont.comp continuous_snd)
  have hc := (hj.continuousOn (s := Metric.closedBall z ε ×ˢ angles)).mul
    (hF.mono fun x hx => ⟨hb hx.1, trivial⟩)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z ε).prod angles_compact).exists_bound_of_continuousOn hc
  have ma : MeasurableSet angles := angles_compact.measurableSet
  have hw (x : ℝ × ℝ) (hx : x ∈ region) : Continuous fun w => F (point x.1 x.2 w) :=
    hF.comp_continuous (f := fun w => (x, w)) (by fun_prop) fun _ => ⟨hx, trivial⟩
  refine continuousAt_const.mul (continuousAt_of_dominated
    (F := fun (x : ℝ × ℝ) w => (jacobian w : ℂ) * F (point x.1 x.2 w))
    (μ := volume.restrict angles) (bound := fun _ => M) ?_ ?_ ?_ ?_)
  · filter_upwards [region_open.mem_nhds hz] with x hx
    exact ((Complex.continuous_ofReal.comp jacobian_cont).mul (hw x hx)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds z hε] with x hx
    exact ae_restrict_of_forall_mem ma fun w hw => hM (x, w) ⟨hx, hw⟩
  · exact integrableOn_const angles_compact.measure_lt_top.ne
  · refine ae_restrict_of_forall_mem ma fun w _ => continuousAt_const.mul ?_
    have h := (hF.continuousAt ((region_open.prod isOpen_univ).mem_nhds
      (show (z, w) ∈ region ×ˢ univ from ⟨hz, trivial⟩)))
    exact ContinuousAt.comp (f := fun x : ℝ × ℝ => (x, w)) h (by fun_prop)

theorem point_joint (i : Fin 5) :
    Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => point z.1.1 z.1.2 z.2 i := by
  fin_cases i <;> simp only [point, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem power_joint (i j k : ℤ) : ContinuousOn
    (fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => power i j k (point z.1.1 z.1.2 z.2)) (region ×ˢ univ) := by
  have h := point_joint
  have hA : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => lineA (point z.1.1 z.1.2 z.2) :=
    (h 0).add (h 3)
  have hB : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => lineB (point z.1.1 z.1.2 z.2) :=
    (h 1).add (h 4)
  have hC : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => lineC (point z.1.1 z.1.2 z.2) :=
    ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)
  exact ((hA.continuousOn.zpow₀ _ fun z hz => .inl (lineA_ne hz.1.1 _ _)).mul
    (hB.continuousOn.zpow₀ _ fun z hz => .inl (lineB_ne hz.1.2.1 _ _))).mul
      (hC.continuousOn.zpow₀ _ fun z hz => .inl (lineC_ne hz.1.1 hz.1.2.1 hz.1.2.2 _))

theorem drift_joint (i j k : ℤ) : ContinuousOn
    (fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => drift i j k (point z.1.1 z.1.2 z.2)) (region ×ˢ univ) := by
  have h₁ := point_joint 1
  have h₂ := point_joint 2
  have h₄ := point_joint 4
  have c₁ : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      -(j : ℂ) * (point z.1.1 z.1.2 z.2 1 + point z.1.1 z.1.2 z.2 4 / 2) := by fun_prop
  have c₂ : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (k : ℂ) * (point z.1.1 z.1.2 z.2 1 +
      (point z.1.1 z.1.2 z.2 2 + point z.1.1 z.1.2 z.2 4) / 2) := by fun_prop
  exact (c₁.continuousOn.mul (power_joint i (j + 1) k)).sub
    (c₂.continuousOn.mul (power_joint i j (k + 1)))

/-- The averages are continuous in both squares away from the diagonal. -/
theorem entry_joint (n : Fin 7) : ContinuousOn (fun z : ℝ × ℝ => entry n z.1 z.2) region :=
  Complex.continuous_re.comp_continuousOn (mean_joint (power_joint _ _ _))

/-- The derivatives in the second square are continuous in both squares. -/
theorem speed_joint (n : Fin 7) : ContinuousOn (fun z : ℝ × ℝ => speed n z.1 z.2) region := by
  have h := (Complex.continuous_re.comp_continuousOn (mean_joint
    (drift_joint (label n).1 (label n).2.1 (label n).2.2))).div continuous_snd.continuousOn
    (fun z hz => hz.2.1.ne')
  exact h.congr fun z hz => (flow_second hz.1 hz.2.1 hz.2.2 n).unique
    (average_deriv hz.1 hz.2.1 hz.2.2 _ _ _)

theorem speed_swap (n : Fin 7) : ContinuousOn (fun z : ℝ × ℝ => speed n z.2 z.1) region := by
  have m : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) region region := fun _ hz =>
    ⟨hz.2.1, hz.1, hz.2.2.symm⟩
  have h : ContinuousOn ((fun z : ℝ × ℝ => speed n z.1 z.2) ∘ Prod.swap) region :=
    (speed_joint n).comp continuous_swap.continuousOn m
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h

/-- A function with continuous partial derivatives, along a line of constant difference. -/
theorem line_deriv {f f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ z ∈ region, HasDerivAt (fun s => f s z.2) (f₁ z.1 z.2) z.1)
    (h₂ : ∀ z ∈ region, HasDerivAt (fun t => f z.1 t) (f₂ z.1 z.2) z.2)
    (c₁ : ContinuousOn (fun z : ℝ × ℝ => f₁ z.1 z.2) region)
    (c₂ : ContinuousOn (fun z : ℝ × ℝ => f₂ z.1 z.2) region) (hz : (s, s + d) ∈ region) :
    HasDerivAt (fun s => f s (s + d)) (f₁ s (s + d) + f₂ s (s + d)) s := by
  have hn := region_open.mem_nhds hz
  have hL := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, s + d)) (f := f)
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (f₁ a b))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (f₂ a b))
    (by filter_upwards [hn] with z hz using (h₁ z hz).hasFDerivAt)
    (by filter_upwards [hn] with z hz using (h₂ z hz).hasFDerivAt)
    (hL.continuousAt.comp (f := fun z : ℝ × ℝ => f₁ z.1 z.2) (c₁.continuousAt hn))
    (hL.continuousAt.comp (f := fun z : ℝ × ℝ => f₂ z.1 z.2) (c₂.continuousAt hn))
  have hc : HasDerivAt (fun s : ℝ => (s, s + d)) (1, 1) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).add_const d)
  refine (h.hasFDerivAt.comp_hasDerivAt s hc).congr_deriv ?_
  simp [Function.HasUncurry.uncurry, ContinuousLinearMap.toSpanSingleton_apply]

/-- The derivative of an average along a line of constant difference. -/
theorem entry_line (hs : 0 < s) (hd : 0 < d) (n : Fin 7) :
    HasDerivAt (fun s => entry n s (s + d))
      (speed (mirror n) (s + d) s + speed n s (s + d)) s :=
  line_deriv (f₁ := fun s t => speed (mirror n) t s) (f₂ := fun s t => speed n s t)
    (fun _ hz => flow_first hz.1 hz.2.1 hz.2.2 n) (fun _ hz => flow_second hz.1 hz.2.1 hz.2.2 n)
    (speed_swap _) (speed_joint n) ⟨hs, by change 0 < s + d; positivity, by simp [hd.ne']⟩

/-- **The derivatives of the sixteen functions along a line of constant difference.** -/
theorem comp_line (hs : 0 < s) (hd : 0 < d) (c : Fin 16) :
    HasDerivAt (fun s => comp c s (s + d)) (compFirst c s (s + d) + compSecond c s (s + d)) s := by
  have ht : 0 < s + d := by positivity
  have e (n : Fin 7) := entry_line hs hd n
  have a := (arc_deriv ht).comp_add_const s d
  have z (v : ℝ) : v = 0 + v := (zero_add v).symm
  have p (n : Fin 7) := ((e n).fun_mul a).congr_deriv (show _ =
    speed (mirror n) (s + d) s * arc (s + d) + (speed n s (s + d) * arc (s + d) +
      entry n s (s + d) * (1 + slope (s + d) * arc (s + d))) by ring)
  fin_cases c
  · exact (hasDerivAt_const s 1).congr_deriv (z _)
  · exact ((disc_deriv ht).comp_add_const s d).congr_deriv (z _)
  · exact ((angle_deriv ht).comp_add_const s d).congr_deriv (z _)
  · exact a.congr_deriv (z _)
  · exact e 0
  · exact e 1
  · exact e 3
  · exact e 4
  · exact e 5
  · exact e 6
  · exact p 0
  · exact p 1
  · exact p 3
  · exact p 4
  · exact p 5
  · exact p 6

end
end QED.ChainPilot.Twin.Space.Tele
end
