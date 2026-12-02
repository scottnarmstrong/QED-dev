/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTrace
public import QED.ThreeLoopD.SetDTraceCovWeight

/-!
# Covariant unit-mass derivative-form numerator for set (d)

The external momentum is at rest. The transverse projector is implemented by
summing the three spatial directions with coefficient one third. Canonical
loop routing uses the denominators of `QED/ThreeLoopD/SetDCertFamily.lean`.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Dirac QED.Algebra.DiracTrace

/-- Canonical rest momentum at unit mass. -/
@[expose] def sdUnitRestMomentum : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- Canonical loop momenta for (D_6,D_7,D_8), before routing signs. -/
@[expose] def sdCanonicalLoop (k₁ k₂ L : Fin 4 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  ![L, L + k₁, L + k₁ + k₂]

/-- Mostly-plus set (d) family denominator functions, with (D_9) an ISP. -/
@[expose] noncomputable def sdTraceDen (k₁ k₂ L : Fin 4 → ℂ) : Fin 9 → ℂ :=
  let p := sdUnitRestMomentum
  let sq := fun v => dotV v v
  ![sq k₁, sq k₂, sq (k₁ + k₂), sq (p - k₁) + 1, sq (p - k₁ - k₂) + 1,
    sq L + 1, sq (L + k₁) + 1, sq (L + k₁ + k₂) + 1, sq (L + p)]

/-- Internal photon indices in the closed trace, following the external vertex.
Ordering tags are (123,132,213,231,312,321). -/
@[expose] def sdTracePhotonOrder (σ : Fin 6) : Fin 3 → Fin 3 :=
  ![![2, 1, 0], ![1, 2, 0], ![2, 0, 1], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2]] σ

/-- The four internal loop propagators in trace order, from the three
canonical momenta. The first is also the last at zero external transfer. -/
@[expose] def sdTraceLoopOrder (σ : Fin 6) : Fin 4 → Fin 3 :=
  ![![0, 2, 1, 0], ![1, 2, 0, 1], ![2, 0, 1, 2], ![1, 0, 2, 1], ![2, 1, 0, 2],
    ![0, 1, 2, 0]] σ

/-- Closed momentum routing sign. -/
@[expose] def sdTraceRouteSign (σ : Fin 6) : ℂ := ![1, -1, -1, 1, 1, -1] σ

/-- The slots carrying external momentum, at fixed first two photon momenta. -/
@[expose] def sdTraceActiveSlots (σ : Fin 6) : List (Fin 4) :=
  ![[1, 2, 3], [2, 3], [1, 2, 3], [2, 3], [3], [3]] σ

/-- The unit-mass electron numerator. -/
@[expose] noncomputable def sdUnitNumerator (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  1 - slashV v

/-- Open electron numerator in (a_3,a_2,a_1) order. -/
@[expose] noncomputable def sdTraceOpen (k₁ k₂ : Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  gamma (a 2) * sdUnitNumerator (sdUnitRestMomentum - k₁ - k₂) *
    gamma (a 1) * sdUnitNumerator (sdUnitRestMomentum - k₁) * gamma (a 0)

/-- Closed trace with the unit derivative insertion in slot (j). -/
@[expose] noncomputable def sdTraceClosed (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  let A := fun i =>
    sdUnitNumerator (sdTraceRouteSign σ • sdCanonicalLoop k₁ k₂ L (sdTraceLoopOrder σ i))
  let B := fun i => if i = j then A i * gamma u * A i else A i
  let G := fun i => gamma (a (sdTracePhotonOrder σ i))
  Matrix.trace (gamma ρ * B 0 * G 0 * B 1 * G 1 * B 2 * G 2 * B 3)

/-- Sign of the diagonal metric entry in the photon contraction. -/
@[expose] def sdTraceMetricSign (μ : Fin 4) : ℂ := if μ = 0 then -1 else 1

/-- An insertion contracted against a spatial rest-frame weight. The sum over
spatial (u) realizes the transverse projector. The coefficient includes
the directional contraction sign, the unit P6 denominator and the average. -/
@[expose] noncomputable def sdTraceInsertion (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (weight : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (-1 / 48 : ℂ) * ∑ a₁ : Fin 4, ∑ a₂ : Fin 4, ∑ a₃ : Fin 4,
    sdTraceMetricSign a₁ * sdTraceMetricSign a₂ * sdTraceMetricSign a₃ *
      ∑ u : Fin 3, ∑ ρ : Fin 3,
        sdTraceClosed σ j k₁ k₂ L ![a₁, a₂, a₃] u.succ ρ.succ *
          Matrix.trace (sdTraceOpen k₁ k₂ ![a₁, a₂, a₃] * weight u.succ ρ.succ)

/-- Offset the canonical loop index to its place in the family. -/
@[expose] def sdTraceLoopDenIndex (i : Fin 3) : Fin 9 := ⟨i.val + 5, by omega⟩

/-- Put all the active insertions over one common denominator. -/
@[expose] noncomputable def sdTraceCombineInsertions (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ)
    (weight : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ((sdTraceActiveSlots σ).map fun j =>
    ((sdTraceActiveSlots σ).filter (· != j) |>.map fun i =>
      sdTraceDen k₁ k₂ L (sdTraceLoopDenIndex (sdTraceLoopOrder σ i))).prod *
        sdTraceInsertion σ j k₁ k₂ L weight).sum

/-- The denominator of the (σ)-ordered covariant derivative form, using one
common denominator for its active insertions. Hence the numerator of each
insertion receives the extra denominator factors from the other slots. -/
@[expose] noncomputable def sdCovDenominator (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ) : ℂ :=
  let D := sdTraceDen k₁ k₂ L
  let loopD := fun i => D (sdTraceLoopDenIndex (sdTraceLoopOrder σ i))
  D 0 * D 1 * D 2 * D 3 * D 4 *
    (∏ i : Fin 4, loopD i) * ((sdTraceActiveSlots σ).map loopD).prod

/-- The axis-averaged derivative numerator for one ordering, with couplings
and loop measure stripped. -/
@[expose] noncomputable def sdCovNumerator (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ) : ℂ :=
  sdTraceCombineInsertions σ k₁ k₂ L sdCovRestWeight

/-- The same derivative numerator using the spin-sandwiched commutator
as the weight and leaving its relative sign outside the trace. -/
@[expose] noncomputable def sdCovCommNumerator (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ) : ℂ :=
  sdTraceCombineInsertions σ k₁ k₂ L sdRestCommutator

private theorem sum_neg_insertions {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_comm]

/-- The P6 projector and spin-sandwiched commutator give opposite weights. -/
theorem sdCovNumerator_eq_neg_commutator (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ) :
    sdCovNumerator σ k₁ k₂ L = -sdCovCommNumerator σ k₁ k₂ L := by
  simp only [sdCovNumerator, sdCovCommNumerator, sdTraceCombineInsertions, sdTraceInsertion,
    sdCovRestWeight_spatial _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _),
    Matrix.trace_neg, mul_neg, Finset.sum_neg_distrib, sum_neg_insertions]

end QED.ThreeLoopD.SetDTrace

end
