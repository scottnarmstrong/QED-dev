/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralLine
public import QED.FourLoop.Quadrature.FoldIdentity

/-!
# Uniform dilation bounds for an electron bubble at every heavy mass
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_sq fourth_nn)
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold
namespace Folded
variable {q r u z s v : ℝ}
def speed (s r : ℝ) := √(1-s*r^4)
def slow (v : ℝ) := v * (1-v^2/3) / 2
def profile (s r : ℝ) := slow (speed s r)
def mixed (R : PV) (r : ℝ) :=
  profile 1 r + (R.c*profile R.a r + R.d*profile R.b r)

theorem speed_range (hs : 0 ≤ s) (r : ℝ) :
    0 ≤ speed s r ∧ speed s r ≤ 1 :=
  ⟨sqrt_nonneg _,Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg hs (by positivity)))⟩

theorem above (hu : 1 ≤ s*u^4) : profile s u = 0 := by
  simp [profile,slow,speed,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hu)]

theorem slow_delta (hv : 0 ≤ v ∧ v ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    |slow v - slow u| ≤ |v-u|/2 := by
  have he : slow v - slow u = (v-u)/2 * (1-(v^2+v*u+u^2)/3) := by unfold slow; ring
  have ha : 0 ≤ 1-(v^2+v*u+u^2)/3 := by
    nlinarith [hv.1,hv.2,hu.1,hu.2,sq_nonneg (v-u)]
  have hb : 1-(v^2+v*u+u^2)/3 ≤ 1 := by nlinarith [mul_nonneg hv.1 hu.1]
  rw [he,abs_mul,abs_of_nonneg ha,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) hb

theorem root_change (hs : 0 ≤ s) (r : ℝ) (ht : t ∈ J) :
    |speed s r - speed s (r*t^2)| ≤ 2*√(1-t^4) := by
  have hk := gaps ht
  have hg := hk.1.trans_le hk.2.1
  have hf : (1-t^8) ≤ 4*(1-t^4) := by
    nlinarith [show t^8=(t^4)^2 by ring,sq_nonneg (1-t^4)]
  have h₁ := speed_range hs r
  have h₂ := speed_range hs (r*t^2)
  have he : s*(r*t^2)^4 = s*r^4*t^8 := by ring
  have hp := pow_le_one₀ ht.1.le ht.2.le (n:=8)
  have hm : 0 ≤ s*r^4 := by positivity
  have ha : speed s r ≤ speed s (r*t^2) := by
    unfold speed
    exact Real.sqrt_le_sqrt (sub_le_sub_left (he.trans_le (mul_le_of_le_one_right hm hp)) _)
  suffices hh : speed s (r*t^2)^2 - speed s r ^2 ≤ 4*(1-t^4) by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hg.le]
    nlinarith [mul_le_mul_of_nonneg_left ha h₁.1]
  rcases le_total (s*r^4) 1 with h|h
  · have hl := (mul_le_of_le_one_right hm hp).trans h
    rw [speed,speed,he,Real.sq_sqrt (sub_nonneg.mpr hl),Real.sq_sqrt (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hp)]
  rw [speed,speed,he,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
  rcases le_total (s*r^4*t^8) 1 with hl|hl
  · rw [Real.sq_sqrt (sub_nonneg.mpr hl)]
    nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg ht.1.le 8)]
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem profile_suitable (hs : 1 ≤ s) : Suitable (profile s) 1 where
  positive := zero_le_one
  measurable := by unfold profile slow speed; fun_prop
  vanish r hr := above (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hr))
  bound r _ := by
    have h := speed_range (zero_le_one.trans hs) r
    have hh := slow_delta h (show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 from ⟨le_rfl,zero_le_one⟩)
    simp only [slow,zero_mul,zero_div,sub_zero,abs_of_nonneg h.1] at hh
    unfold profile slow
    linarith [h.2]
  scale r _ t ht := by
    have hp := zero_le_one.trans hs
    refine (slow_delta (speed_range hp _) (speed_range hp _)).trans ?_
    linarith [root_change hp r ht]

theorem signed_profile (R : PV) :
    Suitable (mixed R) (1 + (|R.c| * 1 + |R.d| * 1)) :=
  (profile_suitable le_rfl).add
    (((profile_suitable R.ha).mul R.c).add ((profile_suitable R.hb).mul R.d))

end Folded

end
end QED.ChainPilot.Same
end
