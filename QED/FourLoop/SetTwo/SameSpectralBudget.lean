/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralRate
public import QED.FourLoop.SetTwo.SameSpectralCriterion

/-!
# A fully explicit regulator region and spectral window to meet any prescribed II(c) scalar error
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

open QED.WickModel (Params)

variable {L r d : ℝ}

theorem lower {q : ℝ} (hl : 0 < L) (hq : L^4 ≤ q) : L ≤ fourth q := by
  have hh : L^2 ≤ √q :=
    le_of_sq_le_sq (by rw [sq_sqrt ((pow_pos hl 4).le.trans hq), ← pow_mul]; exact hq)
      (by positivity)
  exact le_of_sq_le_sq (by rw [fourth_sq]; exact hh) (fourth_nn _)

theorem budget (R : PV) (hL : 1 ≤ L) (hu : L^4 ≤ R.a) (hv : L^4 ≤ R.b)
    (ha : 0 < a) (hi : a ≤ 1/L) (hb : L^2 ≤ b) :
    |R.marked a b - value| ≤ 124032/L := by
  have hl := zero_lt_one.trans_le hL
  have h₁ := lower hl hu
  have h₂ := lower hl hv
  have h₃ : L ≤ √b := le_of_sq_le_sq (by rw [Real.sq_sqrt ((sq_nonneg _).trans hb)]; exact hb)
    (by positivity)
  have hab : a ≤ b := hi.trans ((one_div_le_one_div_of_le one_pos hL).trans
    ((show (1:ℝ)/1 ≤ L^2 by simpa using one_le_pow₀ hL (n:=2)).trans hb))
  apply (simultaneous R ha hab).trans
  have h₄ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6528) hl h₁
  have h₅ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6528) hl h₂
  have h₆ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 64) hl h₃
  unfold radius
  simp only [div_eq_mul_inv] at hi h₄ h₅ h₆ ⊢
  linarith only [hi,h₄,h₅,h₆]

theorem budget_cut (R : PV) (hL : 1 ≤ L) (hu : L^4 ≤ R.a) (hv : L^4 ≤ R.b)
    (ha : 0 < a) (hi : a ≤ 1/L) (hb : L^2 ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    |truncated R a b r d - value| ≤ 6528*(r+d) + 124032/L := by
  have hab : a ≤ b := hi.trans ((one_div_le_one_div_of_le one_pos hL).trans
    ((show (1:ℝ)/1 ≤ L^2 by simpa using one_le_pow₀ hL (n:=2)).trans hb))
  apply (abs_sub_le _ (R.marked a b) _).trans
  rw [abs_sub_comm (truncated _ _ _ _ _)]
  exact add_le_add (difference R ha hab hr hd) (budget R hL hu hv ha hi hb)

/-- Physical units for a and b in the dressing, squared ratios for the PV fields.
The bounds are conservative and require no lower bound on |M₁ − M₂|. -/
theorem finite_cutoffs (P : Params) (hm : 0 < P.m) (hL : 1 ≤ L)
    (h₁ : L^2 * P.m ≤ P.M₁) (h₂ : L^2 * P.m ≤ P.M₂)
    (hc : 1 + P.c₁ + P.c₂ = 0) (hd : P.m^2 + P.c₁*P.M₁^2 + P.c₂*P.M₂^2 = 0)
    (hg : 0 < P.mγ) (hi : P.mγ ≤ P.m / L) (hb : L^2 * P.m ≤ P.Λ) :
    |markedValue P - value| ≤ 124032/L := by
  have hl := zero_lt_one.trans_le hL
  have hi' := (div_le_iff₀ hm).mpr (show P.mγ ≤ (1/L)*P.m by rwa [one_div,inv_mul_eq_div])
  have he : 1+P.c₁*(P.M₁^2/P.m^2)+P.c₂*(P.M₂^2/P.m^2) = 0 := by field_simp; linarith
  have H (M : ℝ) (h : L^2*P.m ≤ M) : L^4 ≤ M^2/P.m^2 := by
    rw [← div_pow,show 4 = 2 * 2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ((le_div_iff₀ hm).mpr h) _
  let R : PV := ⟨_,_,_,_,(one_le_pow₀ hL).trans (H _ h₁),(one_le_pow₀ hL).trans (H _ h₂),hc,he⟩
  have hx : markedDensity P = fun x => R.physical x * dressing (P.mγ/P.m) (P.Λ/P.m) x := by
    funext x
    rw [PV.physical,R.pol_eq]
    rfl
  rw [markedValue,hx]
  exact budget R hL (H _ h₁) (H _ h₂) (div_pos hg hm) hi' ((le_div_iff₀ hm).mpr hb)


end Spectral

end
end QED.ChainPilot.Same
end
