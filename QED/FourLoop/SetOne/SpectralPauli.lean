/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralPauliKernel

/-!
# The Pauli value of three spectral insertions

The expression at ε = 0 is evaluated only at spacelike k².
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
namespace QED.ChainPilot.Spectral
noncomputable section

variable {r j d : ℕ} {s : ℝ} {p' p : Vec} {P : Params} {α : ℂ}

def out (P : Params) (s : ℝ) (j : ℕ) (F : Scalar) (z : Z) :=
  (kernG P.m s j (ms8 P) z : ℂ) * F 0 (vpK P.m s z)

theorem Kpos (hp : ChainAdmissible P) (hs : 0 ≤ s) {z : Z}
    (hz : z ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) (hy : z.2 ≠ 1) : 0 < vpK P.m s z :=
  div_pos (kC_pos' hp.hm hs hz) (sub_pos.mpr (lt_of_le_of_ne hz.2.2 hy))

theorem out_packet (hp : ChainAdmissible P) (hs : 0 ≤ s) (a : Fin r → Slot P.m)
    (hr : r ≤ 3) (hj : j ≤ 3) :
    (fun z => ∫ t, jointK P s j a z t ∂cube r) =ᵐ[feynmanMeasure] out P s j (packet a) := by
  filter_upwards [ae_feynmanMeasure_ne_one] with z hz
  let K := vpK P.m s z
  have hk : 0 < K := Kpos hp hs hz.1 hz.2
  have hy : 1-z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
  have hd (i) : K + ms8 P i ^ 2 ≠ 0 := by positivity
  have hpow : kernG P.m s (j+r) (ms8 P) z = kernG P.m s j (ms8 P) z * K ^ r := by
    rw [kernG_photon_eq _ (by omega : j+r ≤ 6+1) _ hy hd,
      kernG_photon_eq _ (by omega : j ≤ 6+1) _ hy hd,pow_add]
    unfold K
    ring
  have hid (i : Fin r) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (a i).line 0 K t = (a i).coef t * (K:ℂ) * ↑(sf P.m s (ms a i) (X t) z) := by
    rw [sf_eq (M:=ms a i) hp.hm hs hz.1 hz.2 (x_open ht) (hp.hm.trans_le (a i).lower)]
    simp only [Slot.line,vacuumPolarizationFeynmanMass,ms,ofReal_zero,zero_mul,
      sub_zero,one_div,ofReal_inv,K]
  change _ = (kernG P.m s j (ms8 P) z : ℂ) * ∏ i, ∫ t, (a i).line 0 K t ∂ν
  rw [← integral_fintype_prod_eq_prod (fun i => (a i).line 0 K),← integral_const_mul]
  refine integral_congr_ae ((inside r).mono fun t ht => ?_)
  have hprod := Finset.prod_congr (s₁:=Finset.univ) rfl fun i _ => hid i _ (ht i)
  simp only [jointK, core, hpow, hprod, coeff, xs, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ofReal_mul,ofReal_prod,ofReal_pow]
  ring

theorem pauli_quad (P : Params) (p' p : Vec) : QuadN (pauliChain P.e P.m p' p) :=
  ⟨continuous_pauliChain .., pauliChain_quadratic .., pauliChain_bound ..⟩

def Computes (P : Params) (p' p : Vec) (j : ℕ) (F : Scalar) :=
  Integrable (out P (qsq p' p) j F) feynmanMeasure ∧
  HasValue (weighted P (pauliChain P.e P.m p' p) p' p j F)
    (pauliK P.e P.m (qsq p' p) * ∫ z, out P (qsq p' p) j F z ∂feynmanMeasure)

theorem packet_computes (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p)
    (a : Fin r → Slot P.m) (hr : r ≤ 3) (hj : j ≤ 3) : Computes P p' p j (packet a) := by
  obtain ⟨α,ha⟩ := (pauli_quad P p' p).quad
  have hv := (eval_cube hp hs (pauli_quad P p' p) ha a hr hj).2
  have hq : 0 ≤ qsq p' p := hs.2.2.2.2.le
  have hi := joint_int hp hq a hr hj
  have he := out_packet hp hq a hr hj
  refine ⟨hi.integral_prod_left.congr he, ?_⟩
  rw [← integral_congr_ae he,integral_integral_swap hi,← integral_const_mul]
  have hh : (∫ t, answer P a (pauliChain P.e P.m p' p) p' p j α t ∂cube r) =
      ∫ t, pauliK P.e P.m (qsq p' p) *
        (∫ z, jointK P (qsq p' p) j a z t ∂feynmanMeasure) ∂cube r := by
    refine integral_congr_ae ((inside r).mono fun t ht => ?_)
    simp only [answer, jointK, integral_const_mul,integral_complex_ofReal]
    rw [eval_core hp.hm hs ha (ms8 P) (by omega : j+r ≤ 6)
      (fun i => (pos hp).trans_le (ge hp i)) (ms a) (xs t)
      (fun i => hp.hm.trans_le (a i).lower) (x_mem ht)]
    ring
  rw [← hh]
  exact hv

theorem Built.computes (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p)
    {F : Scalar} (h : Built P.m d F) (hd : d ≤ 3) (hj : j ≤ 3) :
    Computes P p' p j F := by
  induction h with
  | base a ha => exact packet_computes hp hs a (ha.trans hd) hj
  | @add F G _ _ i k =>
    have he : out P (qsq p' p) j (fun ε s => F ε s + G ε s) =
        fun z => out P (qsq p' p) j F z + out P (qsq p' p) j G z :=
      funext fun _ => mul_add _ _ _
    unfold Computes
    rw [he,weighted_add,integral_add i.1 k.1,mul_add]
    exact ⟨i.1.add k.1,i.2.add k.2⟩
  | @scale F c hc _ i =>
    have he : out P (qsq p' p) j (fun ε s => c ε * F ε s) =
        fun z => c 0 * out P (qsq p' p) j F z := funext fun _ => mul_left_comm _ _ _
    unfold Computes
    rw [he, weighted_scale,integral_const_mul,mul_left_comm]
    exact ⟨i.1.const_mul _,i.2.scale hc⟩

end
end QED.ChainPilot.Spectral
end
