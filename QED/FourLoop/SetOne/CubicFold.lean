/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicKernel
public import QED.FourLoop.SetTwo.SameFoldCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered regulator limit of the scalar model with three adjacent photon propagators
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.Chain QED.ChainPilot.Same QED.ChainPilot.Same.Folded
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold

def stage (P : Params) (p : Cut) := factor (kernel P p.1 p.2)
def test (P : Params) (R : PV) (p : Cut) := applyTo (mixed R) (stage P p)
def number (P : Params) (R : PV) (p : Cut) := fold (mixed R) (stage P p)

/-- The fixed-heavy-mass limit follows by uniform domination of the
three-propagator kernel after the two-variable change of variables. -/
theorem limit {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) (R : PV) :
    (∀ᶠ p in photon, Integrable (test P R p) ν) ∧ Tendsto (number P R) photon (𝓝 R.full) := by
  have h := spectral P he hm
  obtain ⟨B,_,hb⟩ := rescale h
  have ht : ∀ᵐ u ∂μ, Tendsto (fun p => stage P p u) photon
      (𝓝 (factor setCKKernelPairSum u)) := inside.mono fun u hu =>
    (h.lim _ (supported hu)).div_const (u^2)
  rw [← (representation R).2]
  exact QFT.Fold.convergence (signed_profile R) (hb.mono fun _ hh => hh.1)
    (hb.mono fun _ hh => hh.2) ht


def effective (P X : Params) := applyTo (profileAt X) (stage P (X.mγ,X.Λ))
def readout (P X : Params) := ∫ u, effective P X u ∂ν

variable {P : Params} {η : ℝ}

theorem ordered (he : P.e ≠ 0) (hm : 0 < P.m) (hη : 0 < η) :
    Cutoffs P fun X => Integrable (effective P X) ν ∧ |readout P X - value| < η := by
  obtain ⟨K,hK,hv⟩ := PV.decoupling (half_pos hη)
  have hM (M : ℝ) (h : K*P.m < M) : K ≤ M^2/P.m^2 := by
    have hg := (lt_div_iff₀ hm).mpr h
    rw [← div_pow]
    nlinarith
  refine ⟨K*P.m,fun M N c d _ _ h₁ h₂ hc hd => ?_⟩
  have hg : 1+c*(M^2/P.m^2)+d*(N^2/P.m^2) = 0 := by
    field_simp
    linarith
  let R : PV := ⟨_,_,_,_,hK.trans (hM M h₁),hK.trans (hM N h₂),hc,hg⟩
  have hh := hv R (hM M h₁) (hM N h₂)
  obtain ⟨hi,ht⟩ := limit he hm R
  obtain ⟨δ,hδ,L,hL⟩ := exists_of_eventually_regRange
    (hi.and (ht.eventually (Metric.ball_mem_nhds _ (half_pos hη))))
  refine ⟨δ,hδ,L,fun a b ha _ ha' hb => ?_⟩
  obtain ⟨hI,hN⟩ := hL a b ha ha' hb
  rw [Real.dist_eq] at hN
  exact ⟨hI,(abs_sub_le (number P R (a,b)) R.full _).trans_lt
    ((add_lt_add hN hh).trans_eq (add_halves η))⟩

theorem agreement (he : P.e ≠ 0) (hm : 0 < P.m) (hη : 0 < η) :
    Cutoffs P fun X => Integrable (effective P X) ν ∧ Integrable (markedDensity X) μ ∧
      |readout P X - markedValue X| < η := by
  apply Cutoffs.zip (ordered he hm (half_pos hη)) (marked_cutoffs hm (half_pos hη))
  intro X _ _ hh hv
  refine ⟨hh.1,hv.1,(abs_sub_le _ value _).trans_lt ?_⟩
  rw [abs_sub_comm value]
  exact (add_lt_add hh.2 hv.2).trans_eq (add_halves η)

/-- Compare the Wick selection at small transfer to the three-propagator
radial functional, including charge, mass and both shell shares. -/
def Test (Y : Amplitude) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Small P (fun X D p' p => Estimate Y (readout P X) η X D p' p)

theorem equivalent {Y : Amplitude} : Test Y ↔ Comparison Y := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (agreement he hm (half_pos hη)) (h P he hm _ (half_pos hη))
    intro X _ _ ha hh D hd
    obtain ⟨Q,hQ,hq⟩ := hh D hd
    refine ⟨Q,hQ,fun p' p hp => ?_⟩
    obtain ⟨V,F,hv,hf,ht⟩ := hq p' p hp
    refine ⟨V,F,hv,hf,(norm_sub_le_norm_sub_add_norm_sub _ (readout P X:ℂ) _).trans_lt ?_⟩
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (add_lt_add ht ha.2.2).trans_eq (add_halves η)
  intro h P he hm η hη
  apply Cutoffs.zip (agreement he hm (half_pos hη)) (h P he hm _ (half_pos hη))
  intro X _ _ ha hh D hd
  obtain ⟨Q,hQ,hq⟩ := hh D hd
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hv,hf,ht⟩ := hq p' p hp
  refine ⟨V,F,hv,hf,(norm_sub_le_norm_sub_add_norm_sub _ (markedValue X:ℂ) _).trans_lt ?_⟩
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact (add_lt_add ht ha.2.2).trans_eq (add_halves η)

theorem physical {Y : Amplitude} (h : Test Y) : Block Y value :=
  block_of_comparison (equivalent.mp h)

end
end QED.ChainPilot.Cubic
end
