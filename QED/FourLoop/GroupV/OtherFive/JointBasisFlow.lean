/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointInput

/-!
# Checks for direct transport on the 857 normalized functions

The bound between two cuts can use a different set of relations on
each segment. Endpoints with a nonzero extra weight need only have
intervals. Neither a change of basis nor a full matrix is required.
-/

open Finset Filter Topology
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- The envelope applicable to every point strictly inside the path. -/
noncomputable def envelope (t : ℝ) (i : Fin 857) : ℝ :=
  if t ≤ 1 then (B i : ℝ) / t ^ OtherFive.edgePow i else (B i : ℝ) * t ^ degree i

/-- This bound includes the growth of the squares and the poles at zero. -/
theorem le_envelope {t : ℝ} (ht : 0 < t) (i : Fin 857) : |G t i| ≤ envelope t i := by
  change |OtherFive.fnT i t| ≤ _
  rw [← value_pos i ht, envelope]
  split
  next h =>
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact (bound i).near t ht.le h
  next h => exact (bound i).far t (le_of_not_ge h)

/-- A bound using the host combinations also holds for the actual normalized functions. -/
theorem action_G {t : ℝ} (ht : 0 < t) {w b : Fin 857 → ℝ} {δ : ℝ}
    (a : Action model.value t w b δ) : Action G t w b δ := by
  have hv (i : Fin 857) : model.value t i = G t i := value_pos i ht
  have hd (i : Fin 857) :
      deriv (fun x => model.value x i) t = deriv (fun x => G x i) t := by
    have he : (fun x => model.value x i) =ᶠ[𝓝 t] (fun x => G x i) :=
      (eventually_gt_nhds ht).mono fun _ h => value_pos i h
    exact he.deriv_eq
  simpa only [Action, hd, hv] using a

/-- The matrix route can also use contractions before the dimension limit.
Use a single selected slope in each test. No test is needed at a singularity. -/
theorem identities_of_action {e : Fin 857 → Polynomial ℤ}
    {m : Fin 857 → Fin 857 → Polynomial ℤ}
    (h : ∀ i : Fin 857, ∃ a : ℝ, 0 < a ∧ ∃ᶠ t in 𝓝[≠] a,
      Action model.value t (fun j => if j = i then (e i).aeval t else 0)
        (fun j => (m i j).aeval t) 0) :
    PathIdentities e m := by
  intro i
  obtain ⟨a, ha, hx⟩ := h i
  have hp : ∀ᶠ t in 𝓝[≠] a, 0 < t := (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds
  refine ⟨a, ha, (hx.and_eventually hp).mono fun t ht => ?_⟩
  exact equation_of_action (action_G ht.2 ht.1)

/-- The directional pointwise test using the explicit table of bounds. -/
theorem segment_test {t : ℝ} (ht : 0 < t) {w : ℝ → Fin 857 → ℝ} {U : ℝ → ℝ}
    {w' b : Fin 857 → ℝ} {δ D : ℝ}
    (hw : ∀ i, HasDerivAt (fun x => w x i) (w' i) t)
    (ha : Action G t (w t) b δ) (hU : HasDerivAt U D t)
    (hD : δ + ∑ i, |w' i + b i| * envelope t i ≤ D) :
    ∃ v u, HasDerivAt (pairing w G) v t ∧ HasDerivAt U u t ∧ |v| ≤ u :=
  test_of_action hw (fun i => (OtherFive.analyticOnNhd_fnT i.isLt t ht).differentiableAt)
    ha (fun i _ => le_envelope ht i) hU hD

/-- Inputs for the direct scalar method with the collected constant weights used
in the normal far tests. -/
structure DirectRow (c : ℕ → ℕ → ℚ) (v ε : ℚ) where
  path : Flow G
  start : Fin 857 → ℚ
  η : Fin 857 → ℚ
  tolerance : ℚ
  small : ∀ i, η i ≤ tolerance
  supported : ∀ i, η i ≠ 0 → OtherFive.fnConv i = true
  first : path.L 0 = ∑ i, (start i : ℝ) * G 0 i
  weights : ∀ i, |start i - weight c i| ≤ η i
  w : Fin 857 → ℚ
  a : Fin 857 → ℚ
  b : Fin 857 → ℚ
  last : path.L path.N = ∑ i, (w i : ℝ) * constant i
  limits : ∀ i ∈ extra, w i ≠ 0 → |G 1 i - a i| ≤ b i
  error : tolerance * sumBound + path.cost + ∑ i ∈ extra, |w i| * b i +
    |w 0 / 16 + ∑ i ∈ extra, w i * a i - 196608 * v| ≤ 196608 * ε

/-- The five constants are the only possible interval inputs in this form of the test. -/
noncomputable def DirectRow.data {c : ℕ → ℕ → ℚ} {v ε : ℚ} (H : DirectRow c v ε) :
    Direct G c v ε where
  path := H.path
  start := H.start
  η := H.η
  β := B
  first := H.first
  weights := H.weights
  bound i hi := by
    change |OtherFive.fnT i 0| ≤ _
    rw [← value_zero i (H.supported i hi)]
    exact at_zero i (H.supported i hi)
  finish := H.w
  value := constant
  centre := centre H.a
  radius := rad H.b
  last := H.last
  ends := by
    apply far_limit
    intro i he hw
    rw [value_pos i one_pos]
    exact H.limits i he hw
  error := by
    rw [rad_sum, centre_sum]
    exact (add_le_add (add_le_add (add_le_add (weight_cost H.small) le_rfl)
      le_rfl) le_rfl).trans H.error

/-- From the one row to the single estimate on the 478 diagrams. -/
theorem DirectRow.near {c : ℕ → ℕ → ℚ} {v ε : ℚ} (H : DirectRow c v ε) (T : Target c) :
    |fiveLimits - v| ≤ ε := T.near H.data.scalar

end QED.FourLoop.GroupV.OtherFive.Basis
