/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointDirectional
public import QED.FourLoop.Passage.RowFiniteLegs
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The directional test at a singular cut

Only one Taylor coefficient of the contracted equation can enter the
jump. In particular an identity at points accumulating at the cut
makes its cost zero. This needs no equation for an individual function.
-/

open Finset Filter Topology Matrix QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Cut

variable {n : ℕ} {G u b : ℝ → Fin n → ℝ} {p : ℝ} {K : ℕ}

/-- The signed error of the contracted equation, in the sign used in the jump. -/
noncomputable def defect (G u b : ℝ → Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, b x i * G x i - ∑ i, u x i * deriv (fun t => G t i) x

/-- The adjoint applied to one direction. The common pole is cleared. -/
noncomputable def adj (p : ℝ) (K : ℕ) (u b : ℝ → Fin n → ℝ) (x : ℝ) (i : Fin n) : ℝ :=
  (x - p) * (deriv (fun t => u t i) x + b x i) - K * u x i

/-- The only number needed from the contracted equation at a singular point. -/
noncomputable def loss (p : ℝ) (K : ℕ) (G u b : ℝ → Fin n → ℝ) : ℝ :=
  tcoef p K (fun x => (x - p) * defect G u b x)

/-- Analyticity is preserved under contraction and differentiation. -/
theorem analytic_defect (hG : AnalyticAt ℝ G p) (hu : AnalyticAt ℝ u p)
    (hb : AnalyticAt ℝ b p) : AnalyticAt ℝ (defect G u b) p :=
  (analyticAt_dot hb hG).fun_sub (Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.1 hu i).mul (analyticAt_pi_iff.1 hG i).deriv)

/-- At pole order zero there is no test of the equation. -/
theorem loss_zero : loss p 0 G u b = 0 := by
  rw [loss, tcoef_zero, sub_self, zero_mul]

/-- Otherwise only the coefficient one order below the common pole order matters. -/
theorem loss_succ (hG : AnalyticAt ℝ G p) (hu : AnalyticAt ℝ u p)
    (hb : AnalyticAt ℝ b p) :
    loss p (K + 1) G u b = tcoef p K (defect G u b) :=
  tcoef_succ_mul (analytic_defect hG hu hb)

/-- An exact directional identity need hold only along a sequence tending to the cut. -/
theorem loss_of_action (hG : AnalyticAt ℝ G p) (hu : AnalyticAt ℝ u p)
    (hb : AnalyticAt ℝ b p) (h : ∃ᶠ x in 𝓝[≠] p, Action G x (u x) (b x) 0) :
    loss p K G u b = 0 := by
  have he : ∀ᶠ x in 𝓝 p, defect G u b x = 0 :=
    (analytic_defect hG hu hb).frequently_zero_iff_eventually_zero.1 (h.mono fun x hx => by
      rw [defect, sub_eq_zero]
      exact (sub_eq_zero.1 (abs_nonpos_iff.1 hx)).symm)
  have hz := tcoef_deriv (p := p) (n := K) (f := fun _ => 0) analyticAt_const
  rw [loss, ← hz]
  refine tcoef_congr ?_
  filter_upwards [he] with x hx
  simp [hx]

/-- The product rule extracts the defect before applying the Taylor functional. -/
theorem tcoef_adj (hG : AnalyticAt ℝ G p) (hu : AnalyticAt ℝ u p)
    (hb : AnalyticAt ℝ b p) :
    tcoef p K (fun x => adj p K u b x ⬝ᵥ G x) = loss p K G u b := by
  have ha := analyticAt_dot hu hG
  have h₁ : AnalyticAt ℝ
      (fun x => (x - p) * deriv (fun t => u t ⬝ᵥ G t) x - K * (u x ⬝ᵥ G x)) p :=
    ((analyticAt_id.sub analyticAt_const).mul ha.deriv).fun_sub (analyticAt_const.mul ha)
  have h₂ : AnalyticAt ℝ (fun x => (x - p) * defect G u b x) p :=
    (analyticAt_id.sub analyticAt_const).mul (analytic_defect hG hu hb)
  rw [← zero_add (loss p K G u b), loss, ← tcoef_deriv (n := K) ha, ← tcoef_add h₁ h₂]
  refine tcoef_congr ?_
  filter_upwards [hu.eventually_analyticAt, hG.eventually_analyticAt] with x hx hg
  have hd : HasDerivAt (fun t => u t ⬝ᵥ G t) (∑ i, (deriv (fun t => u t i) x * G x i +
      u x i * deriv (fun t => G t i) x)) x :=
    HasDerivAt.fun_sum fun i _ => (analyticAt_pi_iff.1 hx i).differentiableAt.hasDerivAt.mul
      (analyticAt_pi_iff.1 hg i).differentiableAt.hasDerivAt
  rw [hd.deriv, defect, sum_add_distrib]
  simp only [adj, dotProduct, sub_mul, add_mul, mul_assoc, sum_sub_distrib,
    ← mul_sum, sum_add_distrib]
  ring

/-- The jump of the two scalar limits. The same data for poles,
logarithms and roots are used as in `Passage.jump_eq_tcoef`. The only
extra cost is the coefficient of the contracted defect. -/
theorem jump {κ κ' : Type*} [Fintype κ] [Fintype κ'] (hG : AnalyticAt ℝ G p)
    {Q : κ → Term (Fin n)} {Q' : κ' → Term (Fin n)} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ')
    {f f' rho rho' : ℝ → Fin n → ℝ} (hrho : Tendsto rho (𝓝[<] p) (𝓝 0))
    (hrho' : Tendsto rho' (𝓝[>] p) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝[<] p, f x = rho x + ∑ t, (Q t).val ρ p x)
    (hf' : ∀ᶠ x in 𝓝[>] p, f' x = rho' x + ∑ t, (Q' t).val ρ' p x)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p) (hQ' : ∀ t, AnalyticAt ℝ (Q' t).q p)
    (hs : ∀ t, (Q t).s ≤ 1) (hs' : ∀ t, (Q' t).s ≤ 1)
    (hK : ∀ t, (Q t).s = 0 → (Q t).b = 0 → (Q t).a ≤ K)
    (hK' : ∀ t, (Q' t).s = 0 → (Q' t).b = 0 → (Q' t).a ≤ K)
    (hu : AnalyticAt ℝ u p) (hb : AnalyticAt ℝ b p) {w : ℝ → Fin n → ℝ}
    (hw : AnalyticAt ℝ w p)
    (hD : ∀ᶠ x in 𝓝 p, ∀ i, finPart Q p K x i - finPart Q' p K x i =
      adj p K u b x i + w x i) {L L' : ℝ}
    (hL : Tendsto (fun x => f x ⬝ᵥ G x) (𝓝[<] p) (𝓝 L))
    (hL' : Tendsto (fun x => f' x ⬝ᵥ G x) (𝓝[>] p) (𝓝 L')) : L - L' =
        loss p K G u b + tcoef p K (fun x => w x ⬝ᵥ G x) := by
  have e1 := limit_side (σ := -1) (by simp) hρ hG hQ hs (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ).mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ * y := mul_pos hρ hy
      simpa using this⟩) nhdsWithin_le_nhds hf hrho hL
  have e2 := limit_side (σ := 1) (by simp) hρ' hG hQ' hs' (tendsto_nhdsWithin_iff.2
    ⟨(tendsto_side (by simp) hρ').mono_right nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < ρ' * y := mul_pos hρ' hy
      simpa using this⟩) nhdsWithin_le_nhds hf' hrho' hL'
  obtain ⟨a1, f1⟩ := coef_eq_tcoef hG hQ hK
  obtain ⟨a2, f2⟩ := coef_eq_tcoef hG hQ' hK'
  have hA := analyticAt_dot hw hG
  rw [e1, e2, f1, f2, ← tcoef_sub a1 a2, ← sub_eq_iff_eq_add,
    ← tcoef_sub (a1.fun_sub a2) hA, ← tcoef_adj hG hu hb]
  refine tcoef_congr ?_
  filter_upwards [hD] with x hx
  rw [← sub_dotProduct, ← sub_dotProduct]
  exact congrArg (· ⬝ᵥ G x) (funext fun i => by
    rw [Pi.sub_apply, Pi.sub_apply, hx i, add_sub_cancel_right])

end QED.FourLoop.GroupV.OtherFive.Cut
