/-
Adapted from QED/ChainProof/HCBB2Limit.lean, HCBBPauli.lean and HCBB2Pauli.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.SpectralVertex
public import QED.FourLoop.Statement.OrderNineBlocks

/-!
# Removing the Feynman prescription for the effective tensor

The result includes every on-shell pair of positive spacelike transfer.
The input is the effective outer vertex, before any identification with
an actual Wick contraction.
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
namespace QED.ChainPilot.Spectral
noncomputable section

open OrderNine

variable {P : Params} {F G : Scalar} {p' p : Vec} {V : VM} {R : ℝ → ℝ}

def integrated (P : Params) (F G : Scalar) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j => (1/I) * energyFirstIntegral fun k =>
    entry P F G p' p ε k μ i j

def evaluated (P : Params) (F : Scalar) (s : ℝ) :=
  (1/I) * ((factor P:ℂ) *
    (pauliK P.e P.m s * ∫ z, out P s 0 F z ∂feynmanMeasure))

theorem pauli_integrated (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p)
    (hf : Expansion P.m 3 F) (hg : Expansion P.m 2 G)
    (hv : Approaches (integrated P F G p' p) V) :
    pauliNum P.m p' p V = evaluated P F (qsq p' p) := by
  have hi := (stable_entry hp hf hg).choose_spec.1 p' p hs
  have ht := (hf.computes hp hs).2.2
  have he := (ht.const_mul (factor P:ℂ)).const_mul (1/I)
  refine tendsto_nhds_unique ?_ he
  have hsum : Tendsto (fun ε => ∑ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
      ((1 / I) * energyFirstIntegral fun k => entry P F G p' p ε k j.1 j.2.1 j.2.2))
      (𝓝[>] 0) (𝓝 (pauliNum P.m p' p V)) := by
    rw [pauliNum_eq_sum_idx]
    exact tendsto_finsetSum _ fun j _ => (hv j.1 j.2.1 j.2.2).const_mul _
  refine hsum.congr' ?_
  have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j : Idx,
      EFInt (fun k => entry P F G p' p ε k j.1 j.2.1 j.2.2) :=
    eventually_all.mpr fun j => (hi j.1 j.2.1 j.2.2).1
  filter_upwards [hall,self_mem_nhdsWithin] with ε hi (hε : 0 < ε)
  have e : (fun k => (factor P:ℂ) * weighted P (pauliChain P.e P.m p' p) p' p 0 F ε k) =
      fun k => ∑ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
        entry P F G p' p ε k j.1 j.2.1 j.2.2 :=
    funext fun k => (pauli_entry hp hs F G hε k).symm.trans (pauliNum_eq_sum_idx ..)
  rw [← efi_const_mul (factor P:ℂ),e,efi_sum _ fun j _ => (hi j).const_mul _,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [efi_const_mul]
  ring

def Spacelike (P : Params) (F : Scalar) (R : ℝ → ℝ) : Prop := ∀ {s : ℝ}, 0 < s →
  (R s : ℂ) = (photonD P.mγ P.Λ s : ℂ) ^ 4 * F 0 s

theorem mass_eq (hp : ChainAdmissible P) {s : ℝ} (hs : 0 ≤ s) {z : Z}
    (hz : z ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) (hy : z.2 ≠ 1) :
    factor P * kernG P.m s 0 (ms8 P) z = 2 * z.2^2 * P.m^2 * photonD P.mγ P.Λ (vpK P.m s z)^4 := by
  have hk := Kpos hp hs hz hy
  rw [kernG_photon_eq 0 (by decide : 0 ≤ 6+1) _ (sub_ne_zero.mpr (Ne.symm hy))
    (fun _ => by positivity)]
  simp only [factor,ms8,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,photonD,pow_zero]
  have ha : vpK P.m s z + P.mγ^2 ≠ 0 := by positivity
  have hb : vpK P.m s z + P.Λ^2 ≠ 0 := by positivity
  field_simp
  ring

theorem value_eq (hp : ChainAdmissible P) {s : ℝ} (hs : 0 ≤ s) (hr : Spacelike P F R) :
    evaluated P F s =
      (1 / I) * (pauliConst P.e P.m s * ((P.e ^ 2 / (8 * π ^ 2) *
         ∫ z, 2 * (z.2 ^ 2 * P.m ^ 2 * R (vpK P.m s z)) ∂feynmanMeasure : ℝ) : ℂ)) := by
  have h : (fun z => (factor P:ℂ) * out P s 0 F z) =ᵐ[feynmanMeasure]
      fun z => ((2 * (z.2 ^ 2 * P.m ^ 2 * R (vpK P.m s z)) : ℝ) : ℂ) := by
    filter_upwards [ae_feynmanMeasure_ne_one] with z hz
    rw [out,← mul_assoc,← ofReal_mul,mass_eq hp hs hz.1 hz.2]
    simp only [ofReal_mul,ofReal_pow,hr (Kpos hp hs hz.1 hz.2)]
    ring
  have e := integral_congr_ae h
  rw [integral_const_mul,integral_complex_ofReal] at e
  rw [evaluated,pauliK,mul_left_comm (factor P:ℂ),e,ofReal_mul]
  ring

structure Results (P : Params) (Y : Vec → Vec → ℝ → VM) (R : ℝ → ℝ) : Prop where
  exists_limit : ∀ p' p, IsPairQ P.m p' p → ∃ V, Approaches (Y p' p) V
  covariance : ∀ (L : Lor) (S T : Spin), IsSpinLift L S T → ∀ p' p, IsPairQ P.m p' p →
    0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 → ∀ V W,
      Approaches (Y p' p) V → Approaches (Y (L *ᵥ p') (L *ᵥ p)) W → CovRel L S T V W
  pauli : ∀ p' p, IsPairQ P.m p' p → ∀ V, Approaches (Y p' p) V →
    formFactorProj₂ P.e P.m p' p V = ((P.e ^ 2 * outerAt P.m (qsq p' p) R : ℝ) : ℂ)

theorem results (hp : ChainAdmissible P) (hf : Expansion P.m 3 F) (hg : Expansion P.m 2 G)
    (hr : Spacelike P F R) : Results P (integrated P F G) R := by
  obtain ⟨V,hV,hC⟩ := stable_entry hp hf hg
  have ht (p' p) (hs : IsPairQ P.m p' p) : Approaches (integrated P F G p' p) ((1/I) • V p' p) :=
    fun μ i j => (hV p' p hs μ i j).2.const_mul _
  have he (p' p) (hs : IsPairQ P.m p' p) (W) (hw : Approaches (integrated P F G p' p) W) :
      W = (1/I) • V p' p := by
    funext μ
    exact Matrix.ext fun i j => tendsto_nhds_unique (hw μ i j) (ht _ _ hs μ i j)
  refine ⟨fun p' p hs => ⟨_,ht p' p hs⟩,?_,?_⟩
  · intro L S T h p' p hs h0 h1 A B ha hb
    rw [he _ _ hs A ha, he _ _ (isPairQ_map h hs h0 h1) B hb]
    exact (hC L S T h p' p hs h0 h1).smul _
  intro p' p hs A ha
  apply formFactorProj₂_of_pauliNum hp.he hp.hm hs.2.2.2.2 rfl
  exact (pauli_integrated hp hs hf hg ha).trans (value_eq hp hs.2.2.2.2.le hr)

end
end QED.ChainPilot.Spectral
end
