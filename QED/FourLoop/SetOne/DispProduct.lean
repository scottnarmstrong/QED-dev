/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispBlend

/-!
# Closure under inserting a simple pole

Products on independent parameter spaces become a single density of
one higher power. This avoids any separation requirement on the two
masses or on the locations of their poles.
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


variable {m : ℝ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {μ : Measure Ω} {σ : Measure Ψ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
variable (d : Density m μ) (f : Density m σ) (r : ℕ)

omit [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem prod_ae {p : Ω → Prop} {q : Ψ → Prop} {b : ℝ → Prop}
    (hp : ∀ᵐ t ∂μ, p t) (hq : ∀ᵐ t ∂σ, q t) (hb : ∀ᵐ t ∂Spectral.ν, b t) :
    ∀ᵐ z ∂(μ.prod σ).prod Spectral.ν, p z.1.1 ∧ q z.1.2 ∧ b z.2 := by
  have h1 : ∀ᵐ z ∂(μ.prod σ), p z.1 ∧ q z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hq)
  exact ((Measure.quasiMeasurePreserving_fst.ae h1).and
    (Measure.quasiMeasurePreserving_snd.ae hb)).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩

def Density.fuse : Density m ((μ.prod σ).prod Spectral.ν) where
  M z := Real.sqrt (mix r z.2 ((d.M z.1.1)^2) ((f.M z.1.2)^2))
  x z := decode (mix r z.2 (B (d.x z.1.1)) (B (f.x z.1.2)))
  w ε z := (d.w ε z.1.1 * f.w ε z.1.2) * beta r z.2
  mass := by
    have := d.mass
    have := f.mass
    unfold mix
    by_cases he : r = 0 <;> simp only [he,↓reduceIte] <;> fun_prop
  arg := by
    have := d.arg
    have := f.arg
    unfold decode mix B
    by_cases he : r = 0 <;> simp only [he,↓reduceIte] <;> fun_prop
  lo := by
    filter_upwards [prod_ae d.lo f.lo ae_interval] with z hz
    by_cases hm : 0 ≤ m
    · exact (le_abs_self _).trans (Real.abs_le_sqrt
        (mix_bound r hz.2.2 (pow_le_pow_left₀ hm hz.1 2) (pow_le_pow_left₀ hm hz.2.1 2)))
    exact (le_of_not_ge hm).trans (Real.sqrt_nonneg _)
  mem := by
    filter_upwards [prod_ae d.mem f.mem ae_interval] with z hz
    exact (decode_ok (mix_argument r hz.2.2 hz.1 hz.2.1)).1
  majorant := by
    obtain ⟨a,ha,hu⟩ := d.majorant
    obtain ⟨b,hb,hv⟩ := f.majorant
    refine ⟨_,(ha.mul_prod hb).mul_prod (integrable_beta r).norm,?_⟩
    intro ε hε h1
    exact ⟨(((d.weight_integrable hε h1).mul_prod (f.weight_integrable hε h1)).mul_prod
      (integrable_beta r)).aestronglyMeasurable,by
      filter_upwards [prod_ae (hu _ hε h1).2 (hv _ hε h1).2 ae_interval] with z hz
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hz.1 hz.2.1 (norm_nonneg _) ((norm_nonneg _).trans hz.1)) (norm_nonneg _)⟩
  lim := by
    filter_upwards [prod_ae d.lim f.lim ae_interval] with z hz
    exact (hz.1.mul hz.2.1).mul_const _

theorem Density.product {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (s : ℝ) :
    (d.fuse f r).val (r+1) ε s = d.val r ε s * f.val 1 ε s := by
  unfold val
  rw [integral_prod _ ((d.fuse f r).line_integrable (r+1) hε h1 s),← integral_prod_mul]
  apply integral_congr_ae
  have hp : ∀ᵐ z ∂μ.prod σ, d.x z.1 ∈ Ioo (0:ℝ) 1 ∧ f.x z.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae d.mem).and (Measure.quasiMeasurePreserving_snd.ae f.mem)
  filter_upwards [hp] with z hz
  let L := den (d.M z.1) (d.x z.1) ε s
  let c := den (f.M z.2) (f.x z.2) ε s
  have ht := beta_identity r (L:=L) (c:=c) (den_im _ _ s hε) (den_im _ _ s hε)
  change _ = (d.w ε z.1 * (L^r)⁻¹) * (f.w ε z.2 * (c^1)⁻¹)
  rw [mul_mul_mul_comm,← ht,← integral_const_mul]
  refine integral_congr_ae (ae_interval.mono fun t ht => ?_)
  simp only [line,fuse,den_mix r ht hz.1 hz.2,L,c,mul_assoc]

theorem Density.val_mul (hm : 0 < m) {s : ℝ} (hs : 0 ≤ s) :
    (d.fuse f r).val (r+1) 0 s = d.val r 0 s * f.val 1 0 s :=
  tendsto_nhds_unique ((d.fuse f r).tendsto (r+1) hm hs)
    (((d.tendsto r hm hs).mul (f.tendsto 1 hm hs)).congr'
      (ev_pos_le_one.mono fun _ h => (d.product f r h.1 h.2 s).symm))
end
end QED.ChainPilot.Dispersion
end
