/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFoldProfile

/-!
# Change from spectral velocity to inverse fourth root of mass squared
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
def pull (s v : ℝ) := fourth ((1-v^2)/s)
def cap (s : ℝ) := fourth (1/s)
def slope (s v : ℝ) := -(v/(2*s*pull s v ^ 3))

theorem fourth_power (hq : 0 ≤ q) : fourth q ^ 4 = q := by
  rw [show 4=2*2 from rfl,pow_mul,fourth_sq,sq_sqrt hq]

theorem base_pos (hs : 0 < s) (hv : v ∈ J) : 0 < (1-v^2)/s :=
  div_pos (by nlinarith [hv.1,hv.2]) hs

theorem pull_pos (hs : 0 < s) (hv : v ∈ J) : 0 < pull s v :=
  fourth_pos (base_pos hs hv)

theorem inversion (hs : 0 < s) (hv : v ∈ J) : speed s (pull s v) = v := by
  rw [speed,pull,fourth_power (base_pos hs hv).le,mul_div_cancel₀ _ hs.ne',
    sub_sub_cancel,Real.sqrt_sq hv.1.le]

theorem image (hs : 0 < s) : pull s '' J = Ioo 0 (cap s) := by
  ext r
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨pull_pos hs hv,?_⟩
    exact Real.sqrt_lt_sqrt (sqrt_nonneg _) (Real.sqrt_lt_sqrt (base_pos hs hv).le
      (div_lt_div_of_pos_right (sub_lt_self _ (pow_pos hv.1 2)) hs))
  intro hr
  have hlt := pow_lt_pow_left₀ hr.2 hr.1.le (by decide : (4:ℕ) ≠ 0)
  rw [cap,fourth_power (one_div_pos.mpr hs).le] at hlt
  have hk : s*r^4 < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hs).mp hlt
  have hm := sub_pos.mpr hk
  have hv : speed s r ∈ J := ⟨sqrt_pos.mpr hm, by
    have := mul_pos hs (pow_pos hr.1 4)
    unfold speed
    nlinarith [sq_sqrt hm.le]⟩
  refine ⟨speed s r,hv,?_⟩
  apply (pow_left_inj₀ (pull_pos hs hv).le hr.1.le (by decide : (4:ℕ) ≠ 0)).mp
  rw [pull,fourth_power (base_pos hs hv).le,speed,sq_sqrt hm.le,sub_sub_cancel,
    mul_div_cancel_left₀ _ hs.ne']

theorem derivative (hs : 0 < s) (hv : v ∈ J) :
    HasDerivWithinAt (pull s) (slope s v) J v := by
  have hp := base_pos hs hv
  have ht := sqrt_pos.mpr hp
  have hu := pull_pos hs hv
  have hd : HasDerivAt (fun r : ℝ => (1-r^2)/s) (-(2*v)/s) v := by
    simpa using! (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_pow 2 v)).div_const s)
  refine HasDerivAt.hasDerivWithinAt (((hd.sqrt hp.ne').sqrt ht.ne').congr_deriv ?_)
  change (-(2*v)/s)/(2*√((1-v^2)/s))/(2*pull s v) = slope s v
  have he : pull s v ^ 2 = √((1-v^2)/s) := fourth_sq _
  rw [← he,slope]
  field_simp

theorem reduced (hs : 1 ≤ s) : cap s ≤ 1 := by
  have h := one_div_le_one_div_of_le one_pos hs
  simpa [fourth,cap] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem cutoff (hs : 1 ≤ s) (h : cap s ≤ r) :
    integrand (profile s) q r = 0 := by
  have hp := zero_lt_one.trans_le hs
  have hh := pow_le_pow_left₀ (show 0 ≤ cap s from fourth_nn _) h 4
  rw [cap,fourth_power (one_div_pos.mpr hp).le] at hh
  have hk : 1 ≤ s*r^4 := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hh
  simp [integrand,above hk]

end Folded

end
end QED.ChainPilot.Same
end
