/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispPauli

/-!
# Projecting finite spectral combinations
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


variable {m lo : ℝ} {k j : ℕ} {Ms : Fin (k+2) → ℝ} {N : Vec → ℂ} {p' p : Vec} {α : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {e s : ℝ} {F G : Scalar}

theorem output_pow (hs : 0 ≤ s) (hlo : 0 < lo) (hMs : ∀ i, lo ≤ Ms i)
    (hj : j ≤ k) (F : Scalar) :
    output m s Ms 0 (power F j) =ᵐ[feynmanMeasure] output m s Ms j F := by
  filter_upwards [ae_feynmanMeasure_ne_one] with z hz
  have hk := vpK_nonneg (m:=m) hs ⟨Ioc_subset_Icc_self hz.1.1,Ioc_subset_Icc_self hz.1.2⟩
  have hy : 1-z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
  have hd (i) : vpK m s z + Ms i ^ 2 ≠ 0 := by have := hlo.trans_le (hMs i); positivity
  unfold output power
  rw [kernG_photon_eq _ (by omega : 0 ≤ k+1) _ hy hd,
    kernG_photon_eq _ (by omega : j ≤ k+1) _ hy hd]
  simp only [ofReal_mul,ofReal_pow,pow_zero,ofReal_one]
  ring

theorem Computes.congr (hs : IsPairQ m p' p) (h : Computes e m Ms p' p j F) (he : Same F G) :
    Computes e m Ms p' p j G := by
  have hq : 0 ≤ qsq p' p := hs.2.2.2.2.le
  have heq : output m (qsq p' p) Ms j F =ᵐ[feynmanMeasure] output m (qsq p' p) Ms j G := by
    filter_upwards [QED.OneLoop.VertexLimit.ae_feynmanMeasure_mem_Icc] with z hz
    rw [output,output,he.2 _ (vpK_nonneg hq hz)]
  refine ⟨h.1.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact h.2.congr (ev_pos_le_one.mono fun ε hε => funext fun ℓ => by
    rw [term,term,he.1 ε hε.1 hε.2])

theorem Series.computes (e : ℝ) (hm : 0 < m) (hlo : 0 < lo)
    (hs : IsPairQ m p' p) (hMs : ∀ i, lo ≤ Ms i) (h : Series lo k F) :
    Computes e m Ms p' p 0 F := by
  induction h with
  | @atom Ω inst μ fin d r j hj =>
    have hv := compute_atom e hm hlo hs hMs hj d r
    have he := output_pow (s:=qsq p' p) hs.2.2.2.2.le hlo hMs hj (d.val r) (m:=m)
    unfold Computes
    rw [term_pow,integral_congr_ae he]
    exact ⟨hv.1.congr he.symm,hv.2⟩
  | @add F G _ _ i l =>
    have he : output m (qsq p' p) Ms 0 (fun ε s => F ε s + G ε s) =
        fun z => output m (qsq p' p) Ms 0 F z + output m (qsq p' p) Ms 0 G z :=
      funext fun _ => mul_add _ _ _
    unfold Computes
    rw [he,integral_add i.1 l.1,mul_add]
    exact ⟨i.1.add l.1,(i.2.add l.2).congr (.of_forall fun ε => funext fun ℓ => (mul_add _ _ _).symm)⟩
  | @scale F c hc _ i =>
    have he : output m (qsq p' p) Ms 0 (fun ε s => c ε * F ε s) =
        fun z => c 0 * output m (qsq p' p) Ms 0 F z := funext fun _ => mul_left_comm _ _ _
    unfold Computes
    rw [he,integral_const_mul,mul_left_comm]
    exact ⟨i.1.const_mul _,(i.2.scale hc).congr (.of_forall fun ε => funext fun ℓ => mul_left_comm _ _ _)⟩
  | congr _ he i => exact i.congr hs he
end
end QED.ChainPilot.Dispersion
end
