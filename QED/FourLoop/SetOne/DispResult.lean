/-
Adapted from QED/ChainProof/HCBB2Limit.lean, HCBBPauli.lean and HCBB2Pauli.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.DispVertex

/-!
# The outer vertex for arbitrary spectral powers and insertion counts

A spacelike identity for the metric coefficient determines the
projected limit. The derivation keeps all prescription-dependent
terms until after the energy-first integration.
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


open OrderNine

variable {P : Params} {n : ℕ} {F G : Scalar} {p' p : Vec} {V : VM} {R : ℝ → ℝ}

def integrated (P : Params) (n : ℕ) (F G : Scalar) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j => (1/I) * energyFirstIntegral fun k =>
    entry P n F G p' p ε k μ i j

def evaluated (P : Params) (n : ℕ) (F : Scalar) (s : ℝ) :=
  (1/I) * ((factor P n:ℂ) *
    (pauliK P.e P.m s * ∫ z, output P.m s (masses P n) 0 F z ∂feynmanMeasure))

theorem pauli_integrated (hp : Positive P) (hn : 1 ≤ n) (hs : IsPairQ P.m p' p)
    (hf : Series (floor P) (2*n) F) (hg : Series (floor P) (2*n-1) G)
    (hv : Approaches (integrated P n F G p' p) V) :
    pauliNum P.m p' p V = evaluated P n F (qsq p' p) := by
  have hi := (stable_entry hp hn hf hg).choose_spec.1 p' p hs
  have ht := (hf.computes P.e hp.hm hp.lo hs (floor_mass P n)).2.2
  have he := (ht.const_mul (factor P n:ℂ)).const_mul (1/I)
  refine tendsto_nhds_unique ?_ he
  have hsum : Tendsto (fun ε => ∑ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
      ((1 / I) * energyFirstIntegral fun k => entry P n F G p' p ε k j.1 j.2.1 j.2.2))
      (𝓝[>] 0) (𝓝 (pauliNum P.m p' p V)) := by
    rw [pauliNum_eq_sum_idx]
    exact tendsto_finsetSum _ fun j _ => (hv j.1 j.2.1 j.2.2).const_mul _
  refine hsum.congr' ?_
  have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j : Idx,
      EFInt (fun k => entry P n F G p' p ε k j.1 j.2.1 j.2.2) :=
    eventually_all.mpr fun j => (hi j.1 j.2.1 j.2.2).1
  filter_upwards [hall,self_mem_nhdsWithin] with ε hi (hε : 0 < ε)
  have e : (fun k => (factor P n:ℂ) * term P.m (masses P n) (pauliChain P.e P.m p' p) p' p 0 F ε k) =
      fun k => ∑ j : Idx, pauliWt P.m p' p j.1 j.2.1 j.2.2 *
        entry P n F G p' p ε k j.1 j.2.1 j.2.2 :=
    funext fun k => (pauli_entry n hp hs F G hε k).symm.trans (pauliNum_eq_sum_idx ..)
  rw [← efi_const_mul (factor P n:ℂ),e,efi_sum _ fun j _ => (hi j).const_mul _,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [efi_const_mul]
  ring

def Spacelike (P : Params) (n : ℕ) (F : Scalar) (R : ℝ → ℝ) : Prop := ∀ {s : ℝ}, 0 < s →
  (R s : ℂ) = (photonD P.mγ P.Λ s : ℂ) ^ (n+1) * F 0 s

theorem value_eq (hp : Positive P) {s : ℝ} (hs : 0 ≤ s) (hr : Spacelike P n F R) :
    evaluated P n F s =
      (1 / I) * (pauliConst P.e P.m s * ((P.e ^ 2 / (8 * π ^ 2) *
         ∫ z, 2 * (z.2 ^ 2 * P.m ^ 2 * R (vpK P.m s z)) ∂feynmanMeasure : ℝ) : ℂ)) := by
  have h : (fun z => (factor P n:ℂ) * output P.m s (masses P n) 0 F z) =ᵐ[feynmanMeasure]
      fun z => ((2 * (z.2 ^ 2 * P.m ^ 2 * R (vpK P.m s z)) : ℝ) : ℂ) := by
    filter_upwards [ae_feynmanMeasure_ne_one] with z hz
    rw [output,← mul_assoc,← ofReal_mul,mass_eq hp n hs hz.1 hz.2]
    simp only [ofReal_mul,ofReal_pow,hr (show 0 < vpK P.m s z from div_pos (kC_pos' hp.hm hs hz.1)
      (sub_pos.mpr (lt_of_le_of_ne hz.1.2.2 hz.2)))]
    ring
  have e := integral_congr_ae h
  rw [integral_const_mul,integral_complex_ofReal] at e
  rw [evaluated,pauliK,mul_left_comm (factor P n:ℂ),e,ofReal_mul]
  ring

theorem results (hp : Positive P) (he₀ : P.e ≠ 0) (hn : 1 ≤ n)
    (hf : Series (floor P) (2*n) F) (hg : Series (floor P) (2*n-1) G)
    (hr : Spacelike P n F R) : Results P (integrated P n F G) R := by
  obtain ⟨V,hV,hC⟩ := stable_entry hp hn hf hg
  have ht (p' p) (hs : IsPairQ P.m p' p) : Approaches (integrated P n F G p' p) ((1/I) • V p' p) :=
    fun μ i j => (hV p' p hs μ i j).2.const_mul _
  have he (p' p) (hs : IsPairQ P.m p' p) (W) (hw : Approaches (integrated P n F G p' p) W) :
      W = (1/I) • V p' p := by
    funext μ
    exact Matrix.ext fun i j => tendsto_nhds_unique (hw μ i j) (ht _ _ hs μ i j)
  refine ⟨fun p' p hs => ⟨_,ht p' p hs⟩,?_,?_⟩
  · intro L S T h p' p hs h0 h1 A B ha hb
    rw [he _ _ hs A ha, he _ _ (isPairQ_map h hs h0 h1) B hb]
    exact (hC L S T h p' p hs h0 h1).smul _
  intro p' p hs A ha
  apply formFactorProj₂_of_pauliNum he₀ hp.hm hs.2.2.2.2 rfl
  exact (pauli_integrated hp hn hs hf hg ha).trans (value_eq hp hs.2.2.2.2.le hr)
end
end QED.ChainPilot.Dispersion
end
