/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointBasisBounds
public import QED.FourLoop.GroupV.OtherFive.JointData
public import QED.FourLoop.GroupV.OtherFive.JointSeam
public import QED.FourLoop.GroupV.OtherFive.JointMatching
public import QED.FourLoop.GroupV.OtherFive.JointEndpointWeights
public import QED.FourLoop.GroupV.OtherFive.JointColumns
public import QED.FourLoop.GroupV.OtherFive.JointFar

/-!
# Constructing the certificate with the concrete endpoint data

All information fixed by the ordered path, its endpoint certificates
and its 283 final slots is supplied here. Only the target-dependent
coefficients, path equations and transport tests are still inputs.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- For the differential equation approach it suffices to prove these identities
on any set with an interior accumulation point, using the generated functions. -/
def PathIdentities (e : Fin 857 → Polynomial ℤ) (m : Fin 857 → Fin 857 → Polynomial ℤ) : Prop :=
  Identities G e m

/-- The derivative identities give the specified system. This assumes no method
of obtaining those identities. -/
noncomputable def equations {e : Fin 857 → Polynomial ℤ} {m : Fin 857 → Fin 857 → Polynomial ℤ}
    {bad : Finset ℝ} (good : GoodLead e bad) (h : PathIdentities e m) : Equations model :=
  Equations.ofIdentities (G := G) good (fun i => OtherFive.analyticOnNhd_fnT i.isLt)
    (fun _ ht i => value_pos i ht) h

/-- Use the functions from the generated tables in the scalar inequality. -/
theorem total_model (c : ℕ → ℕ → ℚ) : total model.value c = total G c := by
  refine sum_congr rfl fun k hk => congrArg (_ * ·) ?_
  exact value_zero (shellSlot k) (final_converges ⟨k, mem_range.1 hk⟩)

/-- The one reduction, common to both proofs of the scalar error. -/
structure Target (c : ℕ → ℕ → ℚ) where
  num : ℕ → List ℤ
  traces : Traces num
  reduction : Reduction
  seam : reduction.Seam num model id c

/-- All 283 shell limits are supplied by the endpoint certificates. -/
def Target.reduced {c : ℕ → ℕ → ℚ} (H : Target c) : Reduced model c where
  num := H.num
  traces := H.traces
  reduction := H.reduction
  seam := H.seam
  shell := shell

/-- Exact reduction to the actual list of functions, before any numerical argument. -/
theorem Target.sum_eq {c : ℕ → ℕ → ℚ} (H : Target c) :
    (196608 : ℝ) * fiveLimits = total G c := H.reduced.sum_eq.trans (total_model c)

/-- The concrete path has degree at most two on each of its 857 entries. -/
def targetOfChecks {num : ℕ → List ℤ} (traces : ∀ k, HostSum num k)
    (A : Reduction) (W : Weights) (hd : A.table.Den ≠ 0) {K : Finset ℕ}
    (hs : A.Support num model id K)
    (test : ∀ y ∈ K, Relations.LabOk y → Relations.zeroLab y = false →
      ∀ k < A.N + 5, A.Cross num model id W y k) : Target W.c :=
  ⟨num, isStoredSum_otherFive traces, A,
    A.seam_of_support num model id W hd degree_le_two hs test⟩

/-- Any proof of the one scalar inequality suffices. -/
theorem Target.near {c : ℕ → ℕ → ℚ} (H : Target c) {v ε : ℚ} (h : ScalarBound G c v ε) :
    |fiveLimits - v| ≤ ε := by
  apply H.reduced.near
  rw [ScalarBound, total_model]
  exact h

/-- The lower and upper tests of the same row, using the proven endpoints. -/
structure Legs (P : Equations model) where
  r : RowFunctions (n := 857)
  r' : RowFunctions (n := 857)
  lower : RowFromZeroTests model.value r (select P).e (select P).m P.bad
    (EndsTable.zero (S := select P) ends) (fun i => OtherFive.edgePow i) (fun _ => B)
  upper : IntervalTests model.value r' (select P).e (select P).m P.bad
    (EndsTable.infinity (S := select P) ends)
    (fun k i => B i * r'.D.x (k + 1) ^ degree i) degree B

/-- Supply all bounds and rates to the numerical tests. -/
noncomputable def Legs.tests {P : Equations model} (a : Legs P) : RowTests (select P) where
  edge i := OtherFive.edgePow i
  B := B
  bounds := EndsTable.estimates (S := select P) ends
  zero := EndsTable.zero (S := select P) ends
  infinity := EndsTable.infinity (S := select P) ends
  r := a.r
  r' := a.r'
  lower := a.lower
  upper := a.upper

/-- The remaining rational checks for one row. The error term for the
shell weights can be bounded without forming a sum of 857 rationals. -/
structure Matching {P : Equations model} (a : Legs P) (c : ℕ → ℕ → ℚ) (v ε : ℚ) where
  δ : ℚ
  joint : JointAtOne a.r a.r' a.lower.l model.value δ
  η : Fin 857 → ℚ
  tolerance : ℚ
  small : ∀ i, η i ≤ tolerance
  supported : ∀ i, η i ≠ 0 → OtherFive.fnConv i = true
  weight : ∀ i, |a.tests.first.weight i - ∑ k ∈ range 283 with shellSlot k = i, c k 0| ≤ η i
  error : tolerance * sumBound + a.lower.ε + δ +
    (a.upper.ε + a.upper.radius) + |a.upper.u - 196608 * v| ≤ 196608 * ε

/-- Pay for the shell weight rounding and all transport and endpoint errors. -/
noncomputable def Matching.check {P : Equations model} {a : Legs P}
    {c : ℕ → ℕ → ℚ} {v ε : ℚ} (h : Matching a c v ε) : RowCheck a.tests c v ε where
  δ := h.δ
  joint := h.joint
  η := h.η
  β := B
  weight := h.weight
  value i hi := at_zero i (h.supported i hi)
  error := (add_le_add (add_le_add (add_le_add (add_le_add (weight_cost h.small)
    le_rfl) le_rfl) le_rfl) le_rfl).trans h.error

/-- The remaining inputs when using the tests for the two pieces of the row. -/
structure Input (v ε : ℚ) where
  c : ℕ → ℕ → ℚ
  target : Target c
  path : Equations model
  legs : Legs path
  matching : Matching legs c v ε

/-- All limits, bounds and cardinalities in this construction are supplied by the basis. -/
noncomputable def Input.data {v ε : ℚ} (H : Input v ε) : Data v ε where
  D := model
  powers _ := rfl
  c := H.c
  reduced := H.target.reduced
  path := H.path
  tests := H.legs.tests
  check := H.matching.check

/-- The one inequality for the remaining 478 diagrams. -/
theorem Input.near {v ε : ℚ} (H : Input v ε) : |fiveLimits - v| ≤ ε := H.data.near

end QED.FourLoop.GroupV.OtherFive.Basis
