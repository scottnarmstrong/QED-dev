/-
Adapted from QED/ChainProof/HCBB2Limit.lean, HCBBPauli.lean and HCBB2Pauli.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.SpectralPolynomial

/-!
# A vertex with four subtracted photon propagators

The effective photon tensor is d⁴ (F g - G k k). F and G still include
the finite-prescription correction. The upper bound on the degree of G
is one less because contracting the two extra momenta introduces k².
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

def factor (P : Params) : ℝ := (P.Λ^2-P.mγ^2)^4

def lower (k : Vec) (u v : Fin 4) := (Minkowski.lower k u : ℂ) * (Minkowski.lower k v : ℂ)

def photon (P : Params) (F G : Scalar) (ε : ℝ) (k : Vec) (u v : Fin 4) : ℂ :=
  (photonScalar P.mγ P.Λ ε k ^ 4 * F ε (Minkowski.dot k k)) * gPhoton u v +
  (photonScalar P.mγ P.Λ ε k ^ 4 * -G ε (Minkowski.dot k k)) * lower k u v

def entry (P : Params) (F G : Scalar) : Family := fun p' p ε k μ =>
  vertexChain P.e μ (electronPropagator P.m ε (p'+k)) (electronPropagator P.m ε (p+k))
    (photon P F G ε k)

variable {P : Params} {F G : Scalar} {ε : ℝ} {p' p : Vec}

theorem photon_four (P : Params) (hε : 0 < ε) (k : Vec) :
    photonScalar P.mγ P.Λ ε k ^ 4 = (factor P:ℂ) * ∏ i, (denom (ms8 P i) ε k)⁻¹ := by
  rw [photonScalar_eq_prod P.mγ P.Λ hε]
  simp only [factor,ofReal_pow,ms8,Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

theorem expand (P : Params) (F G : Scalar) (p' p : Vec) (hε : 0 < ε) (k : Vec) (μ i j : Fin 4) :
    entry P F G p' p ε k μ i j =
      (kap P.e * (factor P:ℂ)) * mat P (NG P.m) 0 F p' p ε k μ i j +
      (-(kap P.e * (factor P:ℂ))) *
        (mat P (fun _ _ => NS) 0 (fun ε s => (s:ℂ)*G ε s) p' p ε k μ i j +
         mat P (NL P.m) 0 (fun ε s => (s:ℂ)*G ε s) p' p ε k μ i j +
         mat P (NQ P.m) 0 G p' p ε k μ i j) := by
  unfold entry photon lower
  rw [TwoLoop.CountertermLimit.electronPropagator_eq_smul,
    TwoLoop.CountertermLimit.electronPropagator_eq_smul, vertexChain_smul_out,
    vertexChain_smul_in, vertexChain_add_photon, vertexChain_smul_photon,
    vertexChain_smul_photon]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [vertexChain_gPhoton_apply, vertexChain_lower_apply,propDenom_eq_denom,propDenom_eq_denom,
    photon_four P hε]
  simp only [mat,Matrix.of_apply,weighted,powInt,pow_zero,one_mul,prodIntegrand,
    NG_apply,NS_apply,NL_apply,NQ_apply]
  ring

theorem stable_entry (hp : ChainAdmissible P) (hf : Expansion P.m 3 F) (hg : Expansion P.m 2 G) :
    Stable P.m (entry P F G) := by
  have h1 := (hf.stable hp (NG_ok P.m)).const_mul (kap P.e * (factor P:ℂ))
  have h2 := (((hg.shift.stable hp NS_ok).add (hg.shift.stable hp (NL_ok P.m))).add
    (hg.promote.stable hp (NQ_ok P.m))).const_mul (-(kap P.e * (factor P:ℂ)))
  apply (h1.add h2).congr
  intro p' p _
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) k μ i j
  exact (expand P F G p' p hε k μ i j).symm

theorem pauli_entry (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p) (F G : Scalar)
    (hε : 0 < ε) (k : Vec) :
    pauliNum P.m p' p (entry P F G p' p ε k) =
      (factor P:ℂ) * weighted P (pauliChain P.e P.m p' p) p' p 0 F ε k := by
  let A := photonScalar P.mγ P.Λ ε k ^ 4 * F ε (Minkowski.dot k k)
  let B := photonScalar P.mγ P.Λ ε k ^ 4 * -G ε (Minkowski.dot k k)
  let c := (propDenom P.m ε (p'+k))⁻¹ * (propDenom P.m ε (p+k))⁻¹
  have he : entry P F G p' p ε k =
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
  simp only [A,c,weighted,powInt,pow_zero,prodIntegrand,propDenom_eq_denom,photon_four P hε]
  ring

end
end QED.ChainPilot.Spectral
end
