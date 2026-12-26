/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameResolvent

/-!
# A divided difference of the two-loop vertex, regular across coincident spectral masses
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

def divided (s t : ℝ) : ℝ :=
  if s = t then deriv lift s else (lift s - lift t)/(s-t)

theorem divided_eq (hs : 0 < s) (ht : 0 < t) :
    divided s t = ∫ x, triple s t x ∂μ := by
  by_cases he : s = t
  · subst s
    rw [divided,ite_eq_left rfl]
    exact (lift_deriv ht).deriv
  rw [divided,ite_eq_right he,lift_eq hs,lift_eq ht,← integral_sub (scaled_int hs) (scaled_int ht),
    ← integral_div]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
  have hm := sub_ne_zero.mpr he
  have ha := add_pos_of_nonneg_of_pos (qnn hx) hs
  have hb := add_pos_of_nonneg_of_pos (qnn hx) ht
  unfold triple scaled weight
  field_simp
  ring

theorem symmetric (hs : 0 < s) (ht : 0 < t) : divided s t = divided t s := by
  rw [divided_eq hs ht,divided_eq ht hs]
  exact integral_congr_ae (.of_forall fun x => by simp only [triple,mul_comm (weight s x)])

theorem uniform_kernel {a : ℝ} (ha : 0 < a) (has : a ≤ s) (ht : 0 < t)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖triple s t x‖ ≤ ‖setCLambda x * weight a x‖ := by
  refine (triple_le ht hx).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs (weight _ _),abs_of_nonneg (wt (ha.trans_le has) hx).1]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_left (qnn hx) (add_pos_of_nonneg_of_pos (qnn hx) ha)
      (add_le_add_right has _)).trans (le_abs_self _)) (norm_nonneg _)

theorem continuous_kernel (hs : 0 < s) (ht : 0 < t) :
    ContinuousAt (Function.uncurry divided) (s,t) := by
  let F (p : ℝ × ℝ) := triple p.1 p.2
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), s/2 < p.1 ∧ 0 < p.2 :=
    (continuous_fst.continuousAt.eventually (eventually_gt_nhds (half_lt_self hs))).and
      (continuous_snd.continuousAt.eventually (eventually_gt_nhds ht))
  have hg : ContinuousAt (fun p => ∫ x, F p x ∂μ) (s,t) := by
    refine continuousAt_of_dominated (F:=F) (.of_forall fun _ => triple_meas _ _)
      (ha.mono fun p hp => (ae_restrict_mem measurableSet_Ioo).mono
        fun x hx => uniform_kernel (half_pos hs) hp.1.le hp.2 hx)
      (integrableOn_setCLambda_mul (half_pos hs)).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h₁ := add_pos_of_nonneg_of_pos (qnn hx) hs
    have h₂ := add_pos_of_nonneg_of_pos (qnn hx) ht
    exact continuousAt_const.mul ((continuousAt_const.div
      (continuousAt_const.add continuousAt_fst) h₁.ne').mul
      (continuousAt_const.div (continuousAt_const.add continuousAt_snd) h₂.ne'))
  exact hg.congr (ha.mono fun p hp =>
    (divided_eq ((half_pos hs).trans hp.1) hp.2).symm)

end
end QED.ChainPilot.Same
end
