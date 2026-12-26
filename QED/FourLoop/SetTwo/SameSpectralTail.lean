/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralSquare

/-!
# Explicit tails on either side of the spectral square and at the simultaneous endpoint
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

variable {r d : ℝ} (R : PV)

def keep (r d : ℝ) : Set (ℝ × ℝ) := Ioi r ×ˢ Ioi d
def truncated (a b r d : ℝ) := ∫ p in keep r d, response R a b p ∂ν

theorem size (hr : 0 ≤ r) : μ.real (Iic r) ≤ r := by
  rw [Measure.real_def,μ,Measure.restrict_apply measurableSet_Iic,← Measure.real_def]
  refine (measureReal_mono (show Iic r ∩ Ioo (0:ℝ) 1 ⊆ Ioc 0 r from
    fun _ h => ⟨h.2.1,h.1⟩) (by simp)).trans_eq ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left hr]

theorem total : μ.real univ = 1 := by simp [μ]

theorem volume_bound (hr : 0 ≤ r) (hd : 0 ≤ d) : ν.real (keep r d)ᶜ ≤ r+d := by
  have hh : (keep r d)ᶜ ⊆ ((Iic r ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ Iic d)) := by
    intro p hp
    rcases le_or_gt p.1 r with h|h
    · exact .inl ⟨h,mem_univ _⟩
    exact .inr ⟨mem_univ _,le_of_not_gt fun hk => hp ⟨h,hk⟩⟩
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans ?_)
  rw [ν,measureReal_prod_prod,measureReal_prod_prod,total,mul_one,one_mul]
  exact add_le_add (size hr) (size hd)

theorem over_set (ha : 0 < a) (hab : a ≤ b) (S : Set (ℝ × ℝ)) :
    ‖∫ p in S, response R a b p ∂ν‖ ≤ 6528 * ν.real S :=
  norm_setIntegral_le_of_norm_le_const_ae (by finiteness)
    (ae_restrict_of_ae (ae_square.mono fun _ hp => response_bound R ha hab hp))

theorem corner (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ‖∫ p in Iic r ×ˢ Iic d, response R a b p ∂ν‖ ≤ 6528 * (r*d) := by
  refine (over_set R ha hab _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [ν,measureReal_prod_prod]
  exact mul_le_mul (size hr) (size hd) measureReal_nonneg hr

/-- Simultaneous truncation, valid uniformly in all admissible squared masses
and in both photon cutoffs. Setting one cutoff at zero controls the other strip. -/
theorem difference (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    |R.marked a b - truncated R a b r d| ≤ 6528 * (r+d) := by
  have hi := formula R ha hab
  have hk : MeasurableSet (keep r d) := measurableSet_Ioi.prod measurableSet_Ioi
  rw [← hi.2,truncated,← setIntegral_compl hk hi.1,← Real.norm_eq_abs]
  exact (over_set R ha hab _).trans (mul_le_mul_of_nonneg_left
    (volume_bound hr hd) (by norm_num))

theorem tolerance (ha : 0 < a) (hab : a ≤ b) {η : ℝ} (he : 0 < η) :
    |R.marked a b - truncated R a b (η/13056) (η/13056)| ≤ η :=
  (difference R ha hab (by positivity) (by positivity)).trans_eq (by ring)


end Spectral

end
end QED.ChainPilot.Same
end
