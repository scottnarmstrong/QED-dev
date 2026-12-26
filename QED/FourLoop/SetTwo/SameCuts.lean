/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameJoint

/-!
# A third numerical component and the comparison still needed for it
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section

open QED.WickModel (Params)
open QED.OrderNine

def insertion (P : Params) (x : ℝ) :=
  setCDeltaAlpha x + (P.c₁ * bubble (P.M₁^2/P.m^2) x + P.c₂ * bubble (P.M₂^2/P.m^2) x)

def markedDensity (P : Params) (x : ℝ) :=
  setCLambda x * insertion P x ^ 2 * dressing (P.mγ/P.m) (P.Λ/P.m) x
def markedValue (P : Params) := ∫ x, markedDensity P x ∂μ

theorem marked_cutoffs {P : Params} (hm : 0 < P.m) {ε : ℝ} (he : 0 < ε) :
    Cutoffs P (fun X => Integrable (markedDensity X) μ ∧ |markedValue X - value| < ε) := by
  obtain ⟨K,hK,δ,hδ,B,h⟩ := PV.joint he
  have hh (M) (hM : K*P.m < M) : K ≤ M^2/P.m^2 := by
    have hg : K < M/P.m := (lt_div_iff₀ hm).mpr hM
    rw [← div_pow]
    nlinarith
  refine ⟨K*P.m,fun M N c d _ _ hM hN hc hd => ?_⟩
  have hg : 1+c*(M^2/P.m^2)+d*(N^2/P.m^2) = 0 := by
    field_simp
    linarith
  let R : PV := ⟨M^2/P.m^2,N^2/P.m^2,c,d,hK.trans (hh M hM),hK.trans (hh N hN),hc,hg⟩
  refine ⟨δ*P.m,mul_pos hδ hm,B*P.m,fun a b ha _ ha' hb => ?_⟩
  let X := { P with M₁:=M,M₂:=N,c₁:=c,c₂:=d,mγ:=a,Λ:=b }
  have hv := h R (hh M hM) (hh N hN) (a/P.m) (b/P.m) (div_pos ha hm)
    ((div_lt_iff₀ hm).mpr ha') ((lt_div_iff₀ hm).mpr hb)
  have hx : markedDensity X = fun x => R.physical x * dressing (a/P.m) (b/P.m) x := by
    funext x
    rw [PV.physical,R.pol_eq]
    rfl
  change Integrable (markedDensity X) μ ∧ |markedValue X - value| < ε
  rw [markedValue,hx]
  exact hv

/-- This comparison includes all effects from the second photon and the signed
renormalization terms. It is a condition on the original vertex family. -/
def Comparison (Y : Amplitude) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Small P fun X D p' p => Estimate Y (markedValue X) η X D p' p

theorem block_of_comparison {Y : Amplitude} (h : Comparison Y) : Block Y value := by
  intro P he hm η hη
  apply Cutoffs.zip (marked_cutoffs hm (half_pos hη)) (h P he hm _ (half_pos hη))
  intro X _ _ hx hu D hd
  obtain ⟨δ,hδ,hh⟩ := hu D hd
  refine ⟨δ,hδ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hv,hf,ht⟩ := hh _ _ hp
  refine ⟨V,F,hv,hf,(norm_sub_le_norm_sub_add_norm_sub _ (markedValue X:ℂ) _).trans_lt ?_⟩
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith [hx.2]

end
end QED.ChainPilot.Same
end
