/-
Adapted from QED/ChainProof/HCBB2Limit.lean, HCBBPauli.lean and HCBB2Pauli.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.DispPairs

/-!
# A chain of n + 1 subtracted photon lines

Each new line adds two denominators. The allowed degree grows by two
for the metric term and stays one lower for the longitudinal term.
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


def photon (P : Params) (n : ℕ) (F G : Scalar) (ε : ℝ) (k : Vec) (u v : Fin 4) : ℂ :=
  (photonScalar P.mγ P.Λ ε k ^ (n+1) * F ε (Minkowski.dot k k)) * gPhoton u v +
  (photonScalar P.mγ P.Λ ε k ^ (n+1) * -G ε (Minkowski.dot k k)) * lower k u v

def entry (P : Params) (n : ℕ) (F G : Scalar) : Family := fun p' p ε k μ =>
  vertexChain P.e μ (electronPropagator P.m ε (p'+k)) (electronPropagator P.m ε (p+k))
    (photon P n F G ε k)

variable {P : Params} {n : ℕ} {F G : Scalar} {ε : ℝ} {p' p : Vec}

theorem expand (P : Params) (n : ℕ) (F G : Scalar) (p' p : Vec) (hε : 0 < ε) (k : Vec) (μ i j : Fin 4) :
    entry P n F G p' p ε k μ i j =
      (kap P.e * (factor P n:ℂ)) * matrix P.m (masses P n) (NG P.m) 0 F p' p ε k μ i j +
      (-(kap P.e * (factor P n:ℂ))) *
        (matrix P.m (masses P n) (fun _ _ => NS) 0 (fun ε s => (s:ℂ)*G ε s) p' p ε k μ i j +
         matrix P.m (masses P n) (NL P.m) 0 (fun ε s => (s:ℂ)*G ε s) p' p ε k μ i j +
         matrix P.m (masses P n) (NQ P.m) 0 G p' p ε k μ i j) := by
  unfold entry photon lower
  rw [TwoLoop.CountertermLimit.electronPropagator_eq_smul,
    TwoLoop.CountertermLimit.electronPropagator_eq_smul, vertexChain_smul_out,
    vertexChain_smul_in, vertexChain_add_photon, vertexChain_smul_photon,
    vertexChain_smul_photon]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [vertexChain_gPhoton_apply, vertexChain_lower_apply,propDenom_eq_denom,propDenom_eq_denom,
    photon_pow P n hε]
  simp only [matrix,Matrix.of_apply,term,powInt,pow_zero,one_mul,prodIntegrand,
    NG_apply,NS_apply,NL_apply,NQ_apply]
  ring

theorem stable_entry (hp : Positive P) (hn : 1 ≤ n) (hf : Series (floor P) (2*n) F)
    (hg : Series (floor P) (2*n-1) G) : Stable P.m (entry P n F G) := by
  have hn' : 1 ≤ 2*n := by omega
  have hs := hg.shift.mono (show 2*n-1+1 ≤ 2*n by omega)
  have hu := hg.mono (show 2*n-1 ≤ 2*n by omega)
  have h1 := (hf.stable hp.hm hp.lo hn' (floor_mass P n) (NG_ok P.m) (degG P.m)).const_mul
    (kap P.e * (factor P n:ℂ))
  have h2 := (((hs.stable hp.hm hp.lo hn' (floor_mass P n) NS_ok degS).add
    (hs.stable hp.hm hp.lo hn' (floor_mass P n) (NL_ok P.m) (degL P.m))).add
    (hu.stable hp.hm hp.lo hn' (floor_mass P n) (NQ_ok P.m) (degQ P.m))).const_mul
    (-(kap P.e * (factor P n:ℂ)))
  apply (h1.add h2).congr
  intro p' p _
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) k μ i j
  exact (expand P n F G p' p hε k μ i j).symm

theorem pauli_entry (n : ℕ) (hp : Positive P) (hs : IsPairQ P.m p' p) (F G : Scalar)
    (hε : 0 < ε) (k : Vec) :
    pauliNum P.m p' p (entry P n F G p' p ε k) =
      (factor P n:ℂ) * term P.m (masses P n) (pauliChain P.e P.m p' p) p' p 0 F ε k := by
  let A := photonScalar P.mγ P.Λ ε k ^ (n+1) * F ε (Minkowski.dot k k)
  let B := photonScalar P.mγ P.Λ ε k ^ (n+1) * -G ε (Minkowski.dot k k)
  let c := (propDenom P.m ε (p'+k))⁻¹ * (propDenom P.m ε (p+k))⁻¹
  have he : entry P n F G p' p ε k =
      fun μ => (c * A) • vertexChain P.e μ (electronNumerator P.m (p'+k))
          (electronNumerator P.m (p+k)) gPhoton +
        (c * B) • vertexChain P.e μ (electronNumerator P.m (p'+k))
          (electronNumerator P.m (p+k))
          (fun ν ρ => (Minkowski.lower k ν : ℂ) * (Minkowski.lower k ρ : ℂ)) := by
    funext μ
    unfold entry photon lower
    rw [TwoLoop.CountertermLimit.electronPropagator_eq_smul,
      TwoLoop.CountertermLimit.electronPropagator_eq_smul,vertexChain_smul_out,
      vertexChain_smul_in, vertexChain_add_photon, vertexChain_smul_photon,vertexChain_smul_photon]
    simp only [smul_add,smul_smul,c,A,B]
    congr 1 <;> congr 1 <;> ring
  rw [he, TwoLoop.PauliZeroLimit.pauliNum_add,pauliNum_smul,pauliNum_smul,
    pauliNum_longitudinal P.e hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 k,← pauliChain]
  simp only [A,c,term,powInt,pow_zero,prodIntegrand,propDenom_eq_denom,photon_pow P n hε]
  ring
end
end QED.ChainPilot.Dispersion
end
