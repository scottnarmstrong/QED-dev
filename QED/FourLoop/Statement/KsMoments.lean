/-
Released under Apache 2.0.
-/
module

public import QED.Chain.SetASubst
public import QED.Chain.VPChainPiHat
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a one-loop polarization in the presence of a spectral mass

The mixed chain uses six elementary moments and a logarithmic Stieltjes
integral. All moments are separately integrable.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

def Value (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ ∫ x in (0 : ℝ)..1, f x = a

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Value.add (h : Value f a) (k : Value g b) : Value (fun t => f t + g t) (a+b) :=
  ⟨h.1.add k.1,by rw [intervalIntegral.integral_add h.1 k.1,h.2,k.2]⟩

theorem Value.sub (h : Value f a) (k : Value g b) : Value (fun t => f t - g t) (a-b) :=
  ⟨h.1.sub k.1,by rw [intervalIntegral.integral_sub h.1 k.1,h.2,k.2]⟩

theorem Value.times (h : Value f a) (c : ℝ) : Value (fun t => c * f t) (c*a) :=
  ⟨h.1.const_mul c,by rw [intervalIntegral.integral_const_mul,h.2]⟩

theorem Value.reflect (h : Value f a) : Value (fun t => f (1-t)) a :=
  ⟨by simpa using (h.1.comp_sub_left 1).symm,
   by rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,h.2]⟩

theorem Value.congr (h : Value f a) (he : ∀ x ∈ Ioo (0:ℝ) 1, f x = g x) (h' : a = b) :
    Value g b := by
  refine ⟨h.1.congr_ae ?_,?_⟩
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_mem_Ioo_Ioc] with x hx using he x hx
  · rw [← h',← h.2,interval_eq_Ioo,interval_eq_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => (he x hx).symm

theorem value_const (a : ℝ) : Value (fun _ => a) a :=
  ⟨intervalIntegrable_const,by simp⟩

theorem value_id : Value (fun t => t) (1/2) :=
  ⟨continuous_id.intervalIntegrable _ _,by rw [integral_id];norm_num⟩

theorem value_log : Value (fun t => -log t) 1 := by
  refine ⟨intervalIntegral.intervalIntegrable_log'.neg,?_⟩
  rw [intervalIntegral.integral_neg,integral_log]
  simp

theorem value_log_div : Value (fun t => -log t / (1-t)) (π^2/6) := by
  have h : Value (fun x => log (1-x) / x) (-(π^2/6)) :=
    intervalIntegrable_and_integral_log_one_sub_div
  apply (h.reflect.times (-1)).congr
  · intro y _
    rw [sub_sub_cancel]
    ring
  · ring

theorem value_ylog : Value (fun t => t * -log t) (1/4) := by
  let F : ℝ → ℝ := fun y => y^2/4 - y*(y*log y)/2
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [F] using ((hi.pow 2).div_const 4).sub ((hi.mul tendsto_mul_log_zero).div_const 2)
  have h1 : Tendsto F (𝓝[<] 1) (𝓝 (1/4)) := by
    have hc : ContinuousAt F 1 := by unfold F;fun_prop (disch:=norm_num)
    simpa [F] using hc.continuousWithinAt (s:=Iio 1) |>.tendsto
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (t * -log t) t := by
    intro t ht
    have hi := hasDerivAt_id' t
    have hx := ht.1.ne'
    apply (((hi.pow 2).div_const 4).sub ((hi.mul (hi.mul (hasDerivAt_log hx))).div_const 2)).congr_deriv
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hb : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ t * -log t :=
    fun _ ht => mul_nonneg ht.1.le (neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le))
  simpa [Value] using intervalIntegrable_and_integral_eq_of_nonneg hd hb h0 h1

theorem value_resolvent {t : ℝ} (ht : 0 < t) :
    Value (fun y => 1/(t+y)) (log (1+t)-log t) := by
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt (fun z => log (t+z)) (1/(t+y)) y := by
    intro y hy
    simpa [one_div] using ((hasDerivAt_id' y).const_add t).log (by linarith [hy.1])
  have h0 : Tendsto (fun z => log (t+z)) (𝓝[>] 0) (𝓝 (log t)) := by
    have hh : ContinuousAt (fun z => log (t+z)) 0 := by fun_prop (disch:=linarith)
    simpa using hh.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have h1 : Tendsto (fun z => log (t+z)) (𝓝[<] 1) (𝓝 (log (1+t))) := by
    have hh : ContinuousAt (fun z => log (t+z)) 1 := by fun_prop (disch:=linarith)
    simpa [add_comm t] using hh.continuousWithinAt (s:=Iio 1) |>.tendsto
  exact intervalIntegrable_and_integral_eq_of_nonneg hd
    (fun y hy => div_nonneg zero_le_one (by linarith [hy.1])) h0 h1

end
end QED.ChainPilot.KS
end
