/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFoldMatch

/-!
# The almost-everywhere Set C bound suffices for a squared bubble at fixed heavy masses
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
open QED.WickModel (Params)
open QED.ChainPilot.Insert (Cut photon Kernel)

/-- Inverse to the fourth-power mass map on its open image. -/
def back (T : ℝ) := fourth (4/T)

theorem inverse (hu : u ∈ J) : back (mass u) = u := by
  have ht := mass_pos hu
  apply (pow_left_inj₀ (show 0 ≤ back (mass u) from fourth_nn _) hu.1.le
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [back,fourth_power (by positivity)]
  unfold mass
  field_simp

theorem pull_null {P : ℝ → Prop} (h : ∀ᵐ T ∂volume.restrict (Ici (4:ℝ)), P T) :
    ∀ᵐ u ∂μ, P (mass u) := by
  let E := {T | ¬ P T} ∩ Ici 4
  have hn : volume E = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ici).mp h))
    exact fun _ ht hh => ht.1 (hh ht.2)
  have hd : DifferentiableOn ℝ back E := by
    intro T hT
    have ht : 4 ≤ T := hT.2
    have hp : 0 < T := by linarith
    have hh : 0 < 4/T := by positivity
    exact ((((differentiableAt_const (4:ℝ)).div differentiableAt_id hp.ne').sqrt
      hh.ne').sqrt (sqrt_pos.mpr hh).ne').differentiableWithinAt
  have he := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hn
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with u hu hx
  by_contra hc
  exact hu ⟨mass u,⟨hc,supported hx⟩,inverse hx⟩

theorem rescale {a : Kernel} (h : IsRegPieceAE a setCKKernelPairSum) :
    ∃ B ≥ (0:ℝ), ∀ᶠ p : Cut in photon, AEStronglyMeasurable (factor (a p.1 p.2)) μ ∧
      ∀ᵐ u ∂μ, |factor (a p.1 p.2) u| ≤ B := by
  obtain ⟨C,δ,L,hδ,hC⟩ := h.bound
  refine ⟨|C|/2,by positivity,?_⟩
  filter_upwards [h.meas,eventually_regRange hδ L] with p hm hp
  constructor
  · have hg : Measurable (fun u => a p.1 p.2 (max (mass u) 4) / u^2) := by
      have hm' : Measurable mass := by unfold mass;fun_prop
      exact (hm.comp hm').div (measurable_id.pow_const 2)
    refine hg.aestronglyMeasurable.congr (inside.mono fun u hu => ?_)
    dsimp
    rw [max_eq_left (supported hu)]
    rfl
  filter_upwards [inside,pull_null (hC p.1 p.2 hp.1 hp.2.1 hp.2.2)] with u hu hh
  have hu' := hu.1
  have hm' : √(mass u) = 2/u^2 := by
    rw [mass,Real.sqrt_div (by norm_num),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)],
      show u^4=(u^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rw [factor,abs_div,abs_of_pos (sq_pos_of_pos hu')]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [hm']
  field_simp
  exact le_abs_self C

def stage (P : Params) (p : Cut) := factor (Insert.outer P p.1 p.2)
def test (P : Params) (R : PV) (p : Cut) := applyTo (mixed R) (stage P p)
def number (P : Params) (R : PV) (p : Cut) := fold (mixed R) (stage P p)

/-- The kernel here includes the actual fixed counterterm and VP share
kernels of the pinned three-loop result. A pointwise bound is unnecessary. -/
theorem limit {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) (R : PV) :
    (∀ᶠ p in photon, Integrable (test P R p) ν) ∧ Tendsto (number P R) photon (𝓝 R.full) := by
  have h := isRegPieceAE_setCKerRe P he hm
  obtain ⟨B,_,hb⟩ := rescale h
  have ht : ∀ᵐ u ∂μ, Tendsto (fun p => stage P p u) photon
      (𝓝 (factor setCKKernelPairSum u)) := inside.mono fun u hu =>
    (h.lim _ (supported hu)).div_const (u^2)
  rw [← (representation R).2]
  exact QFT.Fold.convergence (signed_profile R) (hb.mono fun _ hh => hh.1)
    (hb.mono fun _ hh => hh.2) ht

end Folded

end
end QED.ChainPilot.Same
end
