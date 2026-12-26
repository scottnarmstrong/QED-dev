/-
Adapted from QED/ChainProof/SetANestedAtValEngine.lean.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispCovariance

/-!
# The Pauli projection for a density with any number of poles

The limit is integrated on the Euclidean Feynman square. Interchange
of parameters follows from a product majorant independent of the
spectral mass above a positive lower bound.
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

open QED.ChainProof.SetANestedAt

variable {s e : ℝ} {F : Scalar}

def output (m s : ℝ) (Ms : Fin (k+2) → ℝ) (j : ℕ) (F : Scalar) (z : Z) :=
  (kernG m s j Ms z : ℂ) * F 0 (vpK m s z)

def Computes (e m : ℝ) (Ms : Fin (k+2) → ℝ) (p' p : Vec) (j : ℕ) (F : Scalar) :=
  Integrable (output m (qsq p' p) Ms j F) feynmanMeasure ∧
  HasValue (term m Ms (pauliChain e m p' p) p' p j F)
    (pauliK e m (qsq p' p) * ∫ z, output m (qsq p' p) Ms j F z ∂feynmanMeasure)

def joint (m s : ℝ) (Ms : Fin (k+2) → ℝ) (j : ℕ) (d : Density lo μ) (r : ℕ)
    (t : Ω) (z : Z) : ℂ := d.w 0 t * ((sf m s (d.M t) (d.x t) z ^ r * kernG m s j Ms z:ℝ):ℂ)

theorem joint_integrable [IsFiniteMeasure μ] (hm : 0 < m) (hlo : 0 < lo) (hs : 0 ≤ s)
    (hMs : ∀ i, lo ≤ Ms i) (hj : j ≤ k) (d : Density lo μ) (r : ℕ) :
    Integrable (Function.uncurry (joint m s Ms j d r)) (μ.prod feynmanMeasure) := by
  have hsf : Measurable fun q : Ω × Z => sf m s (d.M q.1) (d.x q.1) q.2 := by
    have := d.mass
    have := d.arg
    unfold sf kDen specMu kC
    fun_prop
  let C := (1 / lo ^ 2) ^ r * (2 / (lo ^ 2) ^ (k + 1 - j))
  refine Integrable.mono' (d.int_zero.norm.mul_prod (integrable_const C)) ?_ ?_
  · exact d.int_zero.aestronglyMeasurable.comp_fst.mul
      (measurable_ofReal.comp ((hsf.pow_const r).mul
        ((measurable_kernG m s j Ms).comp measurable_snd))).aestronglyMeasurable
  have hX := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := feynmanMeasure)).ae (d.lo.and d.mem)
  have hZ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := feynmanMeasure)).ae
    QED.OneLoop.VertexLimit.ae_feynmanMeasure
  filter_upwards [hX,hZ] with q hx hz
  have s0 := sf_nonneg (M:=d.M q.1) hm hs hz hx.2
  have s1 := sf_le hm hs hz hx.2 (hlo.trans_le hx.1)
  have s2 : 1 / (d.M q.1)^2 ≤ 1 / lo^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlo.le hx.1 2)
  have k0 := kernG_nonneg hm hs hz j Ms
  have k1 := kernG_le hm hs hz hlo j (by omega) hMs
  dsimp only [Function.uncurry,joint]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg s0 _) k0)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ s0 (s1.trans s2) _) k1 k0 (by positivity)) (norm_nonneg _)

theorem joint_output (hm : 0 < m) (hlo : 0 < lo) (hs : 0 ≤ s) (Ms : Fin (k+2) → ℝ)
    (j : ℕ) (d : Density lo μ) (r : ℕ) :
    (fun z => ∫ t, joint m s Ms j d r t z ∂μ) =ᵐ[feynmanMeasure] output m s Ms j (d.val r) := by
  filter_upwards [ae_feynmanMeasure_ne_one] with z hz
  rw [output,Density.val,← integral_const_mul]
  refine integral_congr_ae ((d.lo.and d.mem).mono fun t ht => ?_)
  have hsf := sf_eq hm hs hz.1 hz.2 ht.2 (hlo.trans_le ht.1)
  simp only [joint,hsf,Density.line,den,vacuumPolarizationFeynmanMass,ofReal_zero,zero_mul,
    sub_zero,one_div,inv_pow]
  push_cast
  ring

theorem compute_atom [IsFiniteMeasure μ] (e : ℝ) (hm : 0 < m) (hlo : 0 < lo)
    (hs : IsPairQ m p' p) (hMs : ∀ i, lo ≤ Ms i) (hj : j ≤ k) (d : Density lo μ) (r : ℕ) :
    Computes e m Ms p' p j (d.val r) := by
  have hn : QuadN (pauliChain e m p' p) :=
    ⟨continuous_pauliChain ..,pauliChain_quadratic ..,pauliChain_bound ..⟩
  obtain ⟨α,ha⟩ := hn.quad
  have hv := (limit hm hlo hs hn ha hMs hj d r).2
  have hq : 0 ≤ qsq p' p := hs.2.2.2.2.le
  have hi := joint_integrable hm hlo hq hMs hj d r
  have he := joint_output hm hlo hq Ms j d r
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_integral_swap hi,← integral_const_mul]
  have hh : (∫ t, result m Ms (pauliChain e m p' p) p' p j d r α t ∂μ) =
      ∫ t, pauliK e m (qsq p' p) *
        (∫ z, joint m (qsq p' p) Ms j d r t z ∂feynmanMeasure) ∂μ := by
    refine integral_congr_ae ((d.lo.and d.mem).mono fun t ht => ?_)
    simp only [result,joint,integral_const_mul,integral_complex_ofReal]
    rw [specLimit_pauliChain_const hm hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 ha j
      (hlo.trans_le ht.1) ht.2 r Ms hj (fun i => hlo.trans_le (hMs i))]
    unfold qsq pauliK
    push_cast
    ring
  rw [← hh]
  exact hv
end
end QED.ChainPilot.Dispersion
end
