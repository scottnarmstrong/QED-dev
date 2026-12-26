/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameMarked
public import QED.FourLoop.SetOne.InsertCut

/-!
# A fourth-power change of variable for the two spectral endpoints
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

def change (z : ℝ) := 1-z^4
def oneLine (s x z : ℝ) := (4*z^3) * line s x (change z)
def fourth (q : ℝ) := √(√q)

theorem fourth_sq (q : ℝ) : fourth q ^ 2 = √q := Real.sq_sqrt (sqrt_nonneg _)
theorem fourth_pos {q : ℝ} (hq : 0 < q) : 0 < fourth q :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)
theorem fourth_nn (q : ℝ) : 0 ≤ fourth q := sqrt_nonneg _

theorem mapped (hz : z ∈ J) : change z ∈ J := by
  have hp := pow_pos hz.1 4
  have hh : z^4 < 1 := pow_lt_one₀ hz.1.le hz.2 (by norm_num)
  exact ⟨sub_pos.mpr hh,sub_lt_self _ hp⟩

theorem injective : InjOn change J := by
  intro x hx y hy hh
  have he : x^4 = y^4 := by unfold change at hh; linarith
  exact (pow_left_inj₀ hx.1.le hy.1.le (by decide : (4:ℕ) ≠ 0)).mp he

theorem onto : change '' J = J := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact mapped hz
  intro z hz
  have hp := sub_pos.mpr hz.2
  have hh : fourth (1-z)^4 = 1-z := by
    rw [show 4=2*2 from rfl,pow_mul,fourth_sq,Real.sq_sqrt hp.le]
  refine ⟨fourth (1-z),⟨fourth_pos hp,?_⟩,by rw [change,hh,sub_sub_cancel]⟩
  by_contra! hn
  linarith [one_le_pow₀ hn (n:=4),hz.1]

theorem derivative (z : ℝ) : HasDerivWithinAt change (-(4*z^3)) J z := by
  simpa [change] using! ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 4 z)).hasDerivWithinAt (s:=J)

theorem scale (hz : z ∈ J) :
    setCKSpecRho (change z) ≤ (1:ℝ)/z^4 ∧ 1 ≤ z^2 * √(setCKSpecMass (change z)) := by
  have hv := mapped hz
  have hD : 0 < 1-change z^2 := by nlinarith [hv.1,hv.2]
  have hy : z^4 ≤ 1-change z^2 := by
    have hh : change z = 1-z^4 := rfl
    nlinarith [hv.1,hv.2]
  constructor
  · rw [setCKSpecRho]
    have hw : change z ^ 2 * (1-change z^2/3) ≤ 1 := by
      nlinarith [sq_nonneg (change z ^ 2)]
    exact (div_le_div_of_nonneg_right hw hD.le).trans
      (div_le_div_of_nonneg_left one_pos.le (pow_pos hz.1 _) hy)
  have hm := setCKSpecMass_pos hv
  have hh : 1 ≤ (z^2 * √(setCKSpecMass (change z)))^2 := by
    rw [mul_pow,sq_sqrt hm.le,setCKSpecMass,← mul_div_assoc,le_div_iff₀ hD]
    unfold change
    nlinarith [pow_nonneg hz.1.le 4,sq_nonneg (z^4)]
  nlinarith [show 0 ≤ z^2 * √(setCKSpecMass (change z)) by positivity]

theorem single_nn (hs : 0 < s) (hx : x ∈ J) (hz : z ∈ J) : 0 ≤ oneLine s x z :=
  mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1.le 3))
    (line_nn hs hx (mapped hz))

theorem single_sq (hs : 0 < s) (hx : x ∈ J) (hz : z ∈ J) :
    oneLine s x z ^ 2 ≤ 16 * √(setCKQ x) / √s := by
  have hq := qnn hx
  have hv := mapped hz
  have hm := setCKSpecMass_pos hv
  have hw := wt (mul_pos hs hm) hx
  have hp := hz.1
  have hh : 4*z^3*setCKSpecRho (change z) ≤ 4/z := by
    refine (mul_le_mul_of_nonneg_left (scale hz).1 (by positivity : 0 ≤ 4*z^3)).trans_eq ?_
    field_simp
  have hh' : 0 ≤ 4*z^3*setCKSpecRho (change z) :=
    mul_nonneg (by positivity) (setCKSpecRho_nonneg hv)
  have hv' : weight (s * setCKSpecMass (change z)) x ^ 2 ≤
      √(setCKQ x) / (√s * √(setCKSpecMass (change z))) :=
    (sq_le hw.1 hw.2).trans (ratio_half hq hs hm)
  rw [oneLine,line,← mul_assoc,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ hh' hh 2) hv' (sq_nonneg _) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left (scale hz).2 (by positivity : 0 ≤ √(setCKQ x))
  field_simp
  nlinarith only [h]

theorem single (hs : 0 < s) (hx : x ∈ J) (hz : z ∈ J) :
    oneLine s x z ≤ 4 * fourth (setCKQ x) / fourth s := by
  have h := single_sq hs hx hz
  have hp := fourth_pos hs
  have hq := fourth_nn (setCKQ x)
  have hh : (4 * fourth (setCKQ x) / fourth s) ^ 2 = 16 * √(setCKQ x) / √s := by
    rw [div_pow,mul_pow,fourth_sq,fourth_sq]
    norm_num
  exact le_of_sq_le_sq (h.trans_eq hh.symm) (by positivity)


end Spectral

end
end QED.ChainPilot.Same
end
