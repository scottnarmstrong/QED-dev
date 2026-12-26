/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsMoments
public import QED.Polylog.Landen
public import QED.Polylog.Reflection
import Mathlib.Tactic.Positivity

/-!
# The logarithmic Stieltjes integral at reciprocal arguments

The primitive only uses the dilogarithm in the interval [0,1].
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

def st (t : ℝ) := Li₂ (1/(t+1)) + log (1+1/t)^2/2
def anti (t y : ℝ) := -log y * log (1+y/t) + Li₂ (y/(t+y)) + log (1+y/t)^2/2

theorem ratio_mem {t y : ℝ} (ht : 0 < t) (hy : 0 < y) : y/(t+y) ∈ Ioo (0:ℝ) 1 :=
  ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem anti_deriv {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (anti t) (-log y/(t+y)) y := by
  have hh : 0 < t+y := by positivity
  have hi := hasDerivAt_id' y
  have ha := (hi.div (hi.const_add t) hh.ne')
  have hl := (hasDerivAt_Li₂' (ratio_mem ht hy)).comp y ha
  have hg := ((hi.div_const t).const_add 1).log (by positivity)
  have h1 := (((hasDerivAt_log hy.ne').neg.mul hg).add hl).add ((hg.pow 2).div_const 2)
  have he : log (1-y/(t+y)) = -log (1+y/t) := by
    rw [show 1-y/(t+y) = (1+y/t)⁻¹ by field_simp;ring,log_inv]
  apply h1.congr_deriv
  simp only [he,Pi.neg_apply]
  field_simp
  ring

theorem anti_lim {t : ℝ} (ht : 0 < t) : Tendsto (anti t) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun x => x/t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.div_const t,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_pos hy ht
  have hq : Tendsto (fun x => x/(t+x)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc := hi.div (hi.const_add t) (by simpa using ht.ne')
      rw [zero_div] at hc
      exact hc
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact (ratio_mem ht hy).1
  have hL : Tendsto (fun y => -log y * log (1+y/t)) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((tendsto_mul_log_zero.mul (tendsto_log_one_add_div_zero.comp hs)).div_const t).neg
    simp only [zero_mul,zero_div,neg_zero] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [Function.comp_apply]
    field_simp
  have hh := (hL.add (tendsto_Li₂_zero_right.comp hq)).add
    (((tendsto_log_one_add_zero.comp hs).pow 2).div_const 2)
  rw [zero_add,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add] at hh
  exact hh

theorem value_st {t : ℝ} (ht : 0 < t) : Value (fun y => -log y/(t+y)) (st t) := by
  have h1 : Tendsto (anti t) (𝓝[<] 1) (𝓝 (st t)) := by
    have hx : ContinuousAt Li₂ (1/(t+1)) :=
      (hasDerivAt_Li₂' (ratio_mem ht one_pos)).continuousAt
    have hq : ContinuousAt (fun y => y/(t+y)) 1 := by fun_prop (disch:=positivity)
    have hz : ContinuousAt (fun y => Li₂ (y/(t+y))) 1 := hx.comp (f:=fun y => y/(t+y)) hq
    have hc : ContinuousAt (anti t) 1 := by unfold anti;fun_prop (disch:=positivity)
    simpa [anti,st] using hc.continuousWithinAt (s:=Iio 1) |>.tendsto
  have hn : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ -log y/(t+y) := fun _ hy =>
    div_nonneg (neg_nonneg.mpr (log_nonpos hy.1.le hy.2.le)) (add_pos ht hy.1).le
  simpa [Value] using intervalIntegrable_and_integral_eq_of_nonneg
    (fun _ hy => anti_deriv ht hy.1) hn (anti_lim ht) h1

theorem st_pair {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    st u = π^2/6 + log u^2/2 + Li₂ (-u) ∧ st u⁻¹ = -Li₂ (-u) := by
  have hp : 0 < u+1 := by linarith [hu.1]
  have hm := hu.1
  have hw := (ratio_mem hm one_pos).2
  have hh : 1/2 ≤ 1/(u+1) := by rw [div_le_div_iff₀ (by norm_num) hp];linarith [hu.2]
  have hr := Li₂_add_Li₂_one_sub (by positivity : 0 ≤ 1/(u+1)) hw.le
  have hl := Li₂_one_sub_inv_add_Li₂_one_sub hh hw.le
  have hlog : log (1 - 1/(u+1)) = log u - log (u+1) := by
    rw [show 1 - 1/(u+1) = u/(u+1) by field_simp;ring,log_div hm.ne' hp.ne']
  have hg : log (1+1/u) = log (u+1)-log u := by
    rw [show 1+1/u = (u+1)/u by field_simp,log_div hp.ne' hm.ne']
  rw [hlog,one_div,log_inv] at hr
  rw [show 1-(1/(u+1))⁻¹ = -u by simp,one_div,log_inv] at hl
  unfold st
  rw [hg,show 1/(u⁻¹+1) = 1-1/(u+1) by field_simp;ring,one_div,one_div,inv_inv,add_comm 1 u]
  constructor <;> linarith

end
end QED.ChainPilot.KS
end
