/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralLine

/-!
# Two complementary bounds on the bubble for explicit removal of both photon cutoffs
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

def faster (x z : ℝ) := 2*z * oneLine 1 x (z^2)

theorem jac (hx : x ∈ J) (hz : z ∈ J) :
    oneLine 1 x z ≤ 4/z := by
  have hp := hz.1
  rw [oneLine,line,← mul_assoc]
  have hi := setCKSpecRho_nonneg (mapped hz)
  have hh : 4*z^3*setCKSpecRho (change z) ≤ 4/z := by
    refine (mul_le_mul_of_nonneg_left (scale hz).1 (by positivity : 0 ≤ 4*z^3)).trans_eq ?_
    field_simp
  exact (mul_le_of_le_one_right (by positivity) (wt
    (mul_pos one_pos (setCKSpecMass_pos (mapped hz))) hx).2).trans hh

theorem sq_mem (hz : z ∈ J) : z^2 ∈ J :=
  ⟨pow_pos hz.1 _,pow_lt_one₀ hz.1.le hz.2 (by decide : 2 ≠ 0)⟩

theorem faster_bound (hx : x ∈ J) (hz : z ∈ J) :
    ‖faster x z‖ ≤ 8 * √(fourth (setCKQ x)) := by
  have hp := hz.1
  have hn := mul_nonneg (by positivity : 0 ≤ 2*z) (single_nn one_pos hx (sq_mem hz))
  have ht := mul_le_mul (jac hx (sq_mem hz)) (single one_pos hx (sq_mem hz))
    (single_nn one_pos hx (sq_mem hz)) (by positivity)
  rw [faster,Real.norm_of_nonneg hn]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (8:ℝ),Real.sq_sqrt (fourth_nn _),sq (oneLine _ _ _)]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  rw [show fourth 1 = 1 by simp [fourth]]
  field_simp
  ring

theorem upper_sq (hx : x ∈ J) : setCDeltaAlpha x ^ 2 ≤ 64 * fourth (setCKQ x) := by
  have hd : ∀ z ∈ J, HasDerivWithinAt (fun t : ℝ => t^2) (2*z) J z :=
    fun z _ => by simpa using! (hasDerivAt_pow 2 z).hasDerivWithinAt (s:=J)
  have hi : InjOn (fun t : ℝ => t^2) J := by
    intro z hz w hw h
    exact (pow_left_inj₀ hz.1.le hw.1.le (by decide : 2 ≠ 0)).mp h
  have hs : (fun t : ℝ => t^2) '' J = J := by
    refine Subset.antisymm (image_subset_iff.mpr fun z hz => sq_mem hz) ?_
    intro z hz
    exact ⟨√z,⟨Real.sqrt_pos.mpr hz.1,by nlinarith [Real.sq_sqrt hz.1.le,hz.2]⟩,
      Real.sq_sqrt hz.1.le⟩
  have hm : Measurable (faster x) := by
    unfold faster oneLine line weight change setCKSpecMass setCKSpecRho
    fun_prop
  have hg := (integrable_const (μ:=μ) (8 * √(fourth (setCKQ x)))).mono'
    hm.aestronglyMeasurable (inside.mono fun _ hz => faster_bound hx hz)
  have hv := QFT.Corner.reparam (f:=oneLine 1 x) (g:=faster x) hd hi hs
    (fun z hz => by rw [abs_of_nonneg (mul_nonneg (by norm_num) hz.1.le)]; rfl) hg
  have hn : ‖∫ t, faster x t ∂μ‖ ≤ 8 * √(fourth (setCKQ x)) := by
    refine (norm_integral_le_of_norm_le (integrable_const _) (inside.mono
      fun _ hz => faster_bound hx hz)).trans_eq ?_
    simp [QFT.Corner.μ]
  rw [show setCDeltaAlpha x = bubble 1 x by simp [bubble,setCDeltaAlpha,setCKQ],
    line_value one_pos hx,hv.2.1]
  rw [Real.norm_eq_abs] at hn
  have hh := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs,mul_pow,sq_sqrt (fourth_nn _)] at hh
  norm_num at hh
  exact hh

theorem lower_sq (hx : x ∈ J) : setCDeltaAlpha x ^ 2 ≤ 16 * setCKQ x := by
  have hq := qnn hx
  have hh : setCDeltaAlpha x = piHat (setCKQ x) := rfl
  have hu : setCDeltaAlpha x ≤ 4 * √(setCKQ x) := by
    rcases le_total (setCKQ x) 1 with hk|hk
    · rw [hh]
      refine (piHat_le_quarter hq).trans ?_
      nlinarith [Real.sqrt_nonneg (setCKQ x),Real.sq_sqrt hq]
    refine (delta_bound hx).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg (setCKQ x),Real.sq_sqrt hq])
  have hv := pow_le_pow_left₀ (hh.symm ▸ piHat_nonneg_spec hq) hu 2
  rw [mul_pow,sq_sqrt hq] at hv
  norm_num at hv
  exact hv


end Spectral

end
end QED.ChainPilot.Same
end
