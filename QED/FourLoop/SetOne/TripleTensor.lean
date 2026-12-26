/-
Adapted from QED/ChainProof/HCBBContract.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.TripleScalar

/-!
# Contracting three arbitrary insertions, including the extra tensor

The two orientations of a photon counterterm have equal values by
symmetry. Their multiplicity is retained in the original catalogue.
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

abbrev Tensor := Fin 4 → Fin 4 → ℂ

def join (D U V : Tensor) : Tensor :=
  fun u v => ∑ x, ∑ y, U u x * D x y * V y v

def sandwich (D U : Tensor) : Tensor :=
  fun u v => ∑ x, ∑ y, D u x * U x y * D v y

theorem merge (a b c d : ℂ) (k : Vec) (u v : Fin 4) :
    ∑ x, ∑ y, vpT a b k u x * (Minkowski.metric x y : ℂ) * vpT c d k y v =
      vpT (mergeA (Minkowski.dot k k) a b c d) (b*d) k u v := by
  simp only [mergeA, vpT, Fin.sum_univ_four, Minkowski.metric, Minkowski.dot]
  fin_cases u <;> fin_cases v <;> simp <;> ring

def prop (P : Params) (ε : ℝ) (k : Vec) := photonPropagator P.mγ P.Λ ε k

theorem pair_merge (P : Params) (ε : ℝ) (a b c d : ℂ) (k : Vec) (u v : Fin 4) :
    join (prop P ε k) (vpT a b k) (vpT c d k) u v =
      photonScalar P.mγ P.Λ ε k *
        vpT (mergeA (Minkowski.dot k k) a b c d) (b*d) k u v := by
  rw [← merge,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [prop,photonPropagator_eq_metric_mul]
  ring

theorem triple_merge (P : Params) (ε : ℝ) (a b c d e f : ℂ) (k : Vec) (u v : Fin 4) :
    let D := prop P ε k
    let A := mergeA (Minkowski.dot k k) (mergeA (Minkowski.dot k k) a b c d) (b*d) e f
    sandwich D (join D (join D (vpT a b k) (vpT c d k)) (vpT e f k)) u v =
      photonScalar P.mγ P.Λ ε k ^ 4 *
        ((A * (Minkowski.dot k k : ℂ) + b*d*f) * gPhoton u v - A * lower k u v) := by
  intro D A
  let t := photonScalar P.mγ P.Λ ε k
  have hh (x y : Fin 4) :
      join D (join D (vpT a b k) (vpT c d k)) (vpT e f k) x y =
        t * (t * vpT A (b*d*f) k x y) := by
    unfold A t D
    rw [← pair_merge,join]
    simp only [join,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hxy := pair_merge P ε a b c d k x i
    unfold join at hxy
    rw [hxy]
    ring
  have ht := sandwich_vpT P.mγ P.Λ ε A (b*d*f) k u v
  simp only [photonPropagator_neg'] at ht
  calc
    _ = t^2 * (∑ i, ∑ j, D u i * vpT A (b*d*f) k i j * D v j) := by
      simp only [sandwich,hh,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      unfold D prop t lower
      rw [ht]
      ring

end
end QED.ChainPilot.Spectral
end
