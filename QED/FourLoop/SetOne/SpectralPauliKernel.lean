/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralLimit

/-!
# Pauli projection at fixed spectral parameters

First commute the spectral limit recursion with the one-loop Pauli
kernel. Then bound the result jointly in the Pauli square and the
spectral cube, before interchanging their integrals.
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

abbrev Z := ℝ × ℝ
def qsq (p' p : Vec) := Minkowski.dot (p' - p) (p' - p)

def pauliK (e m s : ℝ) :=
  pauliConst e m s * ((e^2 / (8*π^2) : ℝ) : ℂ)

variable {r j k : ℕ} {e m s : ℝ} {p' p : Vec} {P : Params} {α : ℂ}

def core (m s : ℝ) (j : ℕ) {k : ℕ} (D : Fin (k+2) → ℝ)
    (M u : Fin r → ℝ) (z : Z) :=
  (∏ i, sf m s (M i) (u i) z) * kernG m s j D z

theorem eval_core (hm : 0 < m) (hs : IsPairQ m p' p)
    (ha : Leading (pauliChain e m p' p) α) (D : Fin (k+2) → ℝ) (hj : j ≤ k)
    (hD : ∀ i, 0 < D i) (M u : Fin r → ℝ) (hM : ∀ i, 0 < M i) (hu : Inside u) :
    specLimit α (pauliChain e m p' p) m p' p j r D M u =
      pauliK e m (qsq p' p) *
        ((∫ z, core m (qsq p' p) j D M u z ∂feynmanMeasure : ℝ) : ℂ) := by
  induction r generalizing k with
  | zero =>
    rw [specLimit_zero,powLimit_pauliChain_eq hm hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 ha j D hj hD,
      valG_def]
    simp [core,qsq,pauliK]
  | succ r ih =>
    rw [specLimit_succ,ih _ (by omega) (snoc_pos hD (specMu_pos (hM 0) (hu 0))) (Fin.tail M) (Fin.tail u)
      (fun _ => hM _) (fun _ => hu _),mul_left_comm,← ofReal_inv, ← ofReal_mul,
      ← integral_const_mul]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [core]
    rw [Fin.prod_univ_succ (fun i => sf m (qsq p' p) (M i) (u i) z),
      mul_left_comm,inv_mul_kernG_snoc _ _ _ (by omega)]
    simp only [Fin.tail]
    ring

def jointK (P : Params) (s : ℝ) (j : ℕ) (a : Fin r → Slot P.m) (z : Z) (t : Fin r → ℝ) :=
  coeff a t * (core P.m s (j+r) (ms8 P) (ms a) (xs t) z : ℂ)

theorem joint_meas (s : ℝ) (j : ℕ) (a : Fin r → Slot P.m) :
    Measurable fun q : Z × (Fin r → ℝ) => jointK P s j a q.1 q.2 := by
  refine ((coeff_cont a).measurable.comp measurable_snd).mul (measurable_ofReal.comp ?_)
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
    ((measurable_kernG P.m s (j+r) (ms8 P)).comp measurable_fst)
  have hx : Measurable fun q : Z × (Fin r → ℝ) => (q.1,xs q.2 i) := by
    unfold xs X
    fun_prop
  exact (measurable_sf P.m s (ms a i)).comp hx

theorem joint_int (hp : ChainAdmissible P) (hs : 0 ≤ s) (a : Fin r → Slot P.m)
    (hr : r ≤ 3) (hj : j ≤ 3) :
    Integrable (Function.uncurry (jointK P s j a)) (feynmanMeasure.prod (cube r)) := by
  obtain ⟨C,hC,hc⟩ := price a
  let D := ∏ i, 1 / (ms a i)^2
  let K := 2 / (floorM P ^ 2)^(6+1-(j+r))
  have hD : 0 ≤ D := Finset.prod_nonneg fun i _ => by positivity
  refine Integrable.mono' (integrable_const (C*(D*K))) (joint_meas s j a).aestronglyMeasurable ?_
  have h1 := (Measure.quasiMeasurePreserving_fst (μ:=feynmanMeasure) (ν:=cube r)).ae
    OneLoop.VertexLimit.ae_feynmanMeasure
  have h2 := (Measure.quasiMeasurePreserving_snd (μ:=feynmanMeasure) (ν:=cube r)).ae (inside r)
  filter_upwards [h1,h2] with q hz ht
  have hk := kernG_le hp.hm hs hz (pos hp) (j+r) (by omega : j+r ≤ 6+1) (ge hp)
  have hk0 := kernG_nonneg hp.hm hs hz (j+r) (ms8 P)
  have hi (i) : 0 ≤ sf P.m s (ms a i) (xs q.2 i) q.1 := sf_nonneg hp.hm hs hz (x_mem ht i)
  have hval : 0 ≤ core P.m s (j+r) (ms8 P) (ms a) (xs q.2) q.1 :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hi i) hk0
  dsimp only [Function.uncurry,jointK]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hval]
  refine mul_le_mul ((hc _ ht).trans (mul_le_of_le_one_right hC (prod_B_le ht))) ?_ hval hC
  refine mul_le_mul ?_ hk hk0 hD
  exact Finset.prod_le_prod₀ (fun i _ => hi i) fun i _ =>
    sf_le hp.hm hs hz (x_mem ht i) (hp.hm.trans_le (a i).lower)

end
end QED.ChainPilot.Spectral
end
