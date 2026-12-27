/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongSelf

/-!
# The vertex graphs of order `e⁵` with one longitudinal photon

The analogue of `LevelLongSelf` for the 11 graphs of `graphTwo`. The matrix of the external vertex
is `probeAt X μ = e γ^μ`.

* `vertex_two`: the 12 pairs of a graph with two photons and one of its photons.
* `vertex_one`: the 5 graphs with a longitudinal photon and a counterterm.
* `vertex_raised`: the 5 graphs with one photon and a counterterm of level `1` with the
  coefficients `(ζ, ζ, ζ)` add up to `ζ` times the one-loop vertex.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Rows.Step (out back outCt backCt extCt line)

namespace QED.FourLoop.SetThree.Ward

/-- The external vertex. -/
noncomputable def probeAt (X : Params) (μ : Id) : Mat := (X.e : ℂ) • gamma μ

/-! ### Insertions into the words, in any ring -/

section Ring

variable {R : Type*} [Ring R] (a b s s' K S T S' T' A V B u v w : R)

/-- Both ends on the one-loop vertex or its external lines. -/
theorem pairs_two (hc : T * K * S = S * K * T) (hc' : T' * K * S' = S' * K * T') :
    pairSum [.left a s' K, .vertex A, .line S' T' K, .vertex V, .line S T K, .vertex B,
        .right b s K] =
      A * (S' * (V * (S * (K * (T * (B * (s * K))))))) +
      A * (S' * (K * (T' * (V * (T * (B * (s * K))))))) +
      K * (s' * (A * (T' * (V * (T * (K * (S * B))))))) +
      K * (s' * (A * (T' * (K * (S' * (V * (S * B))))))) +
      A * (S' * (V * (S * (K * (T * (K * (S * B))))))) +
      K * (s' * (A * (T' * (V * (T * (B * (s * K))))))) +
      A * (S' * (K * (T' * (V * (T * (K * (S * B))))))) +
      A * (S' * (K * (T' * (K * (S' * (V * (S * B))))))) := by
  simp only [pairSum_cons, enterSum_cons, value_cons, value_nil, Letter.left, Letter.right,
    Letter.vertex, Letter.line]
  simp only [enterSum, pairSum, placeSum_nil, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    one_mul, mul_add, mul_assoc]
  have h (N : R) : S * (K * (T * N)) = T * (K * (S * N)) := by
    simpa only [mul_assoc] using (congrArg (· * N) hc).symm
  have h' (N : R) : S' * (K * (T' * N)) = T' * (K * (S' * N)) := by
    simpa only [mul_assoc] using (congrArg (· * N) hc').symm
  simp only [h, h']
  abel

/-- One end on the one-loop self-energy or the external line on its right. -/
theorem enter_line (hc : T * K * S = S * K * T) :
    enterSum [.vertex A, .line S T K, .vertex B, .right b s K] =
      A * (T * (K * (S * B))) + A * (T * (B * (s * K))) := by
  simp only [enterSum_cons, value_cons, value_nil, Letter.right, Letter.vertex, Letter.line, ← hc]
  simp only [enterSum, placeSum_nil, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_add,
    mul_assoc]

/-- One end on the one-loop self-energy or the external line on its left. -/
theorem leave_line :
    leaveSum [.left a s K, .vertex A, .line S T K, .vertex B] =
      K * (s * (A * (T * B))) + A * (S * (K * (T * B))) := by
  simp only [leaveSum_cons, moved_cons, moved_nil, Letter.left, Letter.vertex, Letter.line]
  simp only [leaveSum, placeSum_nil, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
    mul_assoc]

/-- One end on a counterterm step or the external line on its right. -/
theorem enter_step : enterSum [.step v w u, .right b s K] = u + w * (s * K) := by
  simp only [enterSum_cons, value_cons, value_nil, Letter.right, Letter.step]
  simp only [enterSum, placeSum_nil, mul_zero, add_zero, mul_one]

/-- One end on a counterterm step or the external line on its left. -/
theorem leave_step : leaveSum [.left a s K, .step v w u] = K * (s * w) + u := by
  simp only [leaveSum_cons, moved_cons, moved_nil, Letter.left, Letter.step]
  simp only [leaveSum, placeSum_nil, mul_zero, add_zero, mul_one, one_mul, mul_assoc]

/-- The bare vertex beside an external line. -/
theorem leave_vertex : leaveSum [.left a s K, .vertex V] = K * (s * V) := by
  simp only [leaveSum_cons, moved_cons, moved_nil, Letter.left, Letter.vertex]
  simp only [leaveSum, placeSum_nil, mul_zero, add_zero, mul_one, mul_assoc]

theorem enter_vertex : enterSum [.vertex V, .right b s K] = V * (s * K) := by
  simp only [enterSum_cons, value_cons, value_nil, Letter.right, Letter.vertex]
  simp only [enterSum, placeSum_nil, mul_zero, add_zero, mul_one, zero_add]

theorem pairs_vertex : pairSum [.left a s' K, .vertex V, .right b s K] =
    K * (s' * (V * (s * K))) := by
  simp only [pairSum_cons, enterSum_cons, value_cons, value_nil, Letter.left, Letter.right,
    Letter.vertex]
  simp only [enterSum, pairSum, placeSum_nil, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    mul_assoc]

end Ring

variable {Y : Loop₁ Duo} {X : Params} {E U : Ct} {g : ℝ → ℂ → ℂ}

theorem at2_self {α : Type*} (j : Fin 2) (a b : α) : at2 j a b j = a := by simp [at2]

theorem at2_other {α : Type*} (j : Fin 2) (a b : α) : at2 j a b (1 - j) = b := by
  fin_cases j <;> simp [at2]

/-! ### The graphs with two photons

For each graph the longitudinal photon is once the first and once the second photon. -/

section Two

variable (X E g) (p' p : Fin 4 → ℝ) (μ : Id) (k l : Fin 4 → ℂ)

/-- The factor of a graph with two photons, one of them longitudinal. -/
noncomputable def twoFactor : ℂ :=
  Mixed.norm 2 * g 0 (dotC k k) * lightFun X 0 (dotC l l) * ((I * X.e) ^ 4 * (1 / I) ^ 4 * I)

/-- A graph with two photons, the photon `j` longitudinal with the momentum `k`. -/
noncomputable def longTwo {m : ℕ} (s : Fin (m + 1) → Rows.Step 2) (j : Fin 2) : Mat :=
  (⟨m, 2, s⟩ : LineGraph).ker X E
    (Function.update (fun _ => .scalar (lightFun X)) j ⟨fun _ _ => 0, g⟩) 0 (at2 j k l) p' p μ

/-- The graph `out 0, out 1, back 0, ext, back 1`. -/
theorem two_first : longTwo X E g p' p μ k l
      ![out 0, out 1, back 0, Step.ext, back 1] 0 +
    longTwo X E g p' p μ k l ![out 0, out 1, back 0, Step.ext, back 1] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) * (slashC k *
        (epC X.m 0 (cv p + l + k) * (gamma i.1 * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      slashC k * (epC X.m 0 (cv p' + k) * (probeAt X μ * (epC X.m 0 (cv p + k) * (gamma i.2 *
        (epC X.m 0 (cv p + l + k) * (slashC k * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l) * probeAt X μ * epC X.m 0 (cv p + l))
      (fun i => epC X.m 0 (cv p + l + k) * gamma i.1 * epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (false, ![false, true]), (true, ![false, true])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k) * gamma i.2 *
        epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (false, ![false, true]), (true, ![false, true])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

/-- The graph `out 0, out 1, ext, back 0, back 1`. -/
theorem two_second : longTwo X E g p' p μ k l
      ![out 0, out 1, Step.ext, back 0, back 1] 0 +
    longTwo X E g p' p μ k l ![out 0, out 1, Step.ext, back 0, back 1] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      gamma i.2 * (epC X.m 0 (cv p' + l) * (slashC k * (epC X.m 0 (cv p' + l + k) * (probeAt X μ *
        (epC X.m 0 (cv p + l + k) * (gamma i.1 * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      slashC k * (epC X.m 0 (cv p' + k) * (gamma i.2 * (epC X.m 0 (cv p' + l + k) * (probeAt X μ *
        (epC X.m 0 (cv p + l + k) * (slashC k * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l))
      (fun i => epC X.m 0 (cv p' + l + k) * probeAt X μ * epC X.m 0 (cv p + l + k) * gamma i.1 *
        epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (true, ![true, true]), (true, ![false, true])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * gamma i.2 * epC X.m 0 (cv p' + l + k) * probeAt X μ *
        epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (true, ![true, true]), (true, ![false, true])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

/-- The graph `out 0, ext, out 1, back 0, back 1`. -/
theorem two_third : longTwo X E g p' p μ k l
      ![out 0, Step.ext, out 1, back 0, back 1] 0 +
    longTwo X E g p' p μ k l ![out 0, Step.ext, out 1, back 0, back 1] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      gamma i.2 * (epC X.m 0 (cv p' + l) * (slashC k * (epC X.m 0 (cv p' + l + k) * (gamma i.1 *
        (epC X.m 0 (cv p' + k) * (probeAt X μ * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      slashC k * (epC X.m 0 (cv p' + k) * (gamma i.2 * (epC X.m 0 (cv p' + l + k) * (slashC k *
        (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l))
      (fun i => epC X.m 0 (cv p' + l + k) * gamma i.1 * epC X.m 0 (cv p' + k) * probeAt X μ *
        epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (true, ![true, false]),
          (true, ![true, true]), (true, ![false, true])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * gamma i.2 * epC X.m 0 (cv p' + l + k))
      (fun i => epC X.m 0 (cv p' + l) * probeAt X μ * epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (true, ![true, false]),
          (true, ![true, true]), (true, ![false, true])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

/-- The graph `out 0, out 1, back 1, ext, back 0`. -/
theorem two_fourth : longTwo X E g p' p μ k l
      ![out 0, out 1, back 1, Step.ext, back 0] 0 +
    longTwo X E g p' p μ k l ![out 0, out 1, back 1, Step.ext, back 0] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      slashC k * (epC X.m 0 (cv p' + k) * (probeAt X μ * (epC X.m 0 (cv p + k) * (gamma i.2 *
        (epC X.m 0 (cv p + l + k) * (gamma i.1 * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) * (slashC k *
        (epC X.m 0 (cv p + l + k) * (slashC k * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k) * gamma i.2 *
        epC X.m 0 (cv p + l + k) * gamma i.1 * epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (false, ![true, false]), (true, ![true, false])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l) * probeAt X μ * epC X.m 0 (cv p + l))
      (fun _ => epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (false, ![true, false]), (true, ![true, false])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

/-- The graph `out 0, out 1, ext, back 1, back 0`. -/
theorem two_fifth : longTwo X E g p' p μ k l
      ![out 0, out 1, Step.ext, back 1, back 0] 0 +
    longTwo X E g p' p μ k l ![out 0, out 1, Step.ext, back 1, back 0] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      slashC k * (epC X.m 0 (cv p' + k) * (gamma i.2 * (epC X.m 0 (cv p' + l + k) * (probeAt X μ *
        (epC X.m 0 (cv p + l + k) * (gamma i.1 * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      gamma i.2 * (epC X.m 0 (cv p' + l) * (slashC k * (epC X.m 0 (cv p' + l + k) * (probeAt X μ *
        (epC X.m 0 (cv p + l + k) * (slashC k * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * gamma i.2 * epC X.m 0 (cv p' + l + k) * probeAt X μ *
        epC X.m 0 (cv p + l + k) * gamma i.1 * epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (true, ![true, true]), (true, ![true, false])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l))
      (fun _ => epC X.m 0 (cv p' + l + k) * probeAt X μ * epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (false, ![true, true]),
          (true, ![true, true]), (true, ![true, false])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

/-- The graph `out 0, ext, out 1, back 1, back 0`. -/
theorem two_sixth : longTwo X E g p' p μ k l
      ![out 0, Step.ext, out 1, back 1, back 0] 0 +
    longTwo X E g p' p μ k l ![out 0, Step.ext, out 1, back 1, back 0] 1 =
    twoFactor X g k l • ∑ i : Duo, (Minkowski.metric i.1 i.2 : ℂ) • (
      slashC k * (epC X.m 0 (cv p' + k) * (gamma i.2 * (epC X.m 0 (cv p' + l + k) * (gamma i.1 *
        (epC X.m 0 (cv p' + k) * (probeAt X μ * (epC X.m 0 (cv p + k) * (slashC k)))))))) +
      gamma i.2 * (epC X.m 0 (cv p' + l) * (slashC k * (epC X.m 0 (cv p' + l + k) * (slashC k *
        (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) * (gamma i.1))))))))) := by
  rw [longTwo, longTwo,
    ker_two _ 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun _ => 1)
      (fun i => epC X.m 0 (cv p' + k) * gamma i.2 * epC X.m 0 (cv p' + l + k) * gamma i.1 *
        epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k))
      (fun _ => 1)
      (fun i a => by
        simp only [add_assoc, add_comm l k, probeAt]
        line_word ![(false, ![true, false]), (true, ![true, false]),
          (true, ![true, true]), (true, ![true, false])]),
    ker_two _ 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 4 * I)
      (fun i => gamma i.2 * epC X.m 0 (cv p' + l))
      (fun _ => epC X.m 0 (cv p' + l + k))
      (fun i => epC X.m 0 (cv p' + l) * probeAt X μ * epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        simp only [add_assoc, probeAt]
        line_word ![(false, ![true, false]), (true, ![true, false]),
          (true, ![true, true]), (true, ![true, false])])]
  simp only [at2_self, at2_other, ← smul_add, ← Finset.sum_add_distrib, mul_assoc, one_mul, mul_one,
    twoFactor]

end Two

/-- The steps of the 6 vertex graphs with two photons. -/
def twoSteps : Fin 6 → Fin 5 → Rows.Step 2 :=
  ![![out 0, out 1, back 0, Step.ext, back 1],
    ![out 0, out 1, Step.ext, back 0, back 1],
    ![out 0, Step.ext, out 1, back 0, back 1],
    ![out 0, out 1, back 1, Step.ext, back 0],
    ![out 0, out 1, Step.ext, back 1, back 0],
    ![out 0, Step.ext, out 1, back 1, back 0]]

/-- **The twelve pairs of a graph with two photons and one of them.** -/
theorem vertex_two (hY : Plain Y X E) (p' p : Fin 4 → ℝ) (μ : Id) (k : Fin 4 → ℂ) (y : Pt)
    (h1 : denC X.m 0 (cv p + Y.l y) ≠ 0) (h2 : denC X.m 0 (cv p + Y.l y + k) ≠ 0)
    (h1' : denC X.m 0 (cv p' + Y.l y) ≠ 0) (h2' : denC X.m 0 (cv p' + Y.l y + k) ≠ 0) :
    (1 / I * I ^ 2 : ℂ) • ∑ i, ∑ j, longTwo X E g p' p μ k (Y.l y) (twoSteps i) j =
    (pairUnit X * (I * g 0 (dotC k k))) • ∑ i, (Y.D y * Y.c i) •
      (pairSum (Y.legL k (cv p') :: (word Y.m k (vertexWord (cv p') (cv p) (Y.l y) (probeAt X μ)
          (Y.A i) (Y.B i)) ++ [Y.legR k (cv p)])) +
        leaveSum [Y.legL k (cv p'), .vertex (probeAt X μ)] * epC Y.m 0 (cv p + k) *
          enterSum (word Y.m k (selfWord (cv p) (Y.l y) (Y.A i) (Y.B i)) ++ [Y.legR k (cv p)]) +
        leaveSum (Y.legL k (cv p') :: word Y.m k (selfWord (cv p') (Y.l y) (Y.A i) (Y.B i))) *
          epC Y.m 0 (cv p' + k) * enterSum [.vertex (probeAt X μ), Y.legR k (cv p)]) := by
  have hc := Letter.line_comm (inverse_epC h1) (inverse_epC h2)
    (slashC_eq X.m (cv p + Y.l y) k)
  have hc' := Letter.line_comm (inverse_epC h1') (inverse_epC h2')
    (slashC_eq X.m (cv p' + Y.l y) k)
  simp only [Fin.sum_univ_six, Fin.sum_univ_two]
  have e₀ : longTwo X E g p' p μ k (Y.l y) (twoSteps 0) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 0) 1 = _ := two_first X E g p' p μ k (Y.l y)
  have e₁ : longTwo X E g p' p μ k (Y.l y) (twoSteps 1) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 1) 1 = _ := two_second X E g p' p μ k (Y.l y)
  have e₂ : longTwo X E g p' p μ k (Y.l y) (twoSteps 2) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 2) 1 = _ := two_third X E g p' p μ k (Y.l y)
  have e₃ : longTwo X E g p' p μ k (Y.l y) (twoSteps 3) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 3) 1 = _ := two_fourth X E g p' p μ k (Y.l y)
  have e₄ : longTwo X E g p' p μ k (Y.l y) (twoSteps 4) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 4) 1 = _ := two_fifth X E g p' p μ k (Y.l y)
  have e₅ : longTwo X E g p' p μ k (Y.l y) (twoSteps 5) 0 + longTwo X E g p' p μ k (Y.l y)
    (twoSteps 5) 1 = _ := two_sixth X E g p' p μ k (Y.l y)
  rw [e₀, e₁, e₂, e₃, e₄, e₅]
  simp only [Loop₁.legL, Loop₁.legR, hY.mass, hY.left, hY.right, hY.factor, hY.photon,
    word, selfWord, vertexWord, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Factor.letter, leave_vertex, enter_vertex]
  have hp (i : Duo) := pairs_two (inv X.m (cv p')) (inv X.m (cv p)) (epC X.m 0 (cv p + k))
    (epC X.m 0 (cv p' + k)) (slashC k) _ _ _ _ (gamma i.2) (probeAt X μ) (gamma i.1) hc hc'
  have he (i : Duo) := enter_line (inv X.m (cv p)) (epC X.m 0 (cv p + k)) (slashC k) _ _
    (gamma i.2) (gamma i.1) hc
  simp only [hp, he, leave_line]
  simp only [← smul_add, ← Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · have hI : (1 / I : ℂ) = -I := by simp
    rw [twoFactor, norm_two, loopFactor, pairUnit, hI]
    unit_ring
  · generalize epC X.m 0 (cv p + k) = s
    generalize epC X.m 0 (cv p' + k) = s'
    generalize epC X.m 0 (cv p + Y.l y) = S
    generalize epC X.m 0 (cv p' + Y.l y) = S'
    generalize epC X.m 0 (cv p + Y.l y + k) = T
    generalize epC X.m 0 (cv p' + Y.l y + k) = T'
    generalize slashC k = K
    generalize probeAt X μ = V
    simp only [mul_assoc, mul_add, add_mul]
    abel

/-! ### The graphs with one photon and a counterterm -/

/-- A graph with one photon, which is longitudinal with the momentum `k`. -/
noncomputable def longOne (X : Params) (E : Ct) (g : ℝ → ℂ → ℂ) (p' p : Fin 4 → ℝ) (μ : Id)
    (k : Fin 4 → ℂ) {m : ℕ} (s : Fin (m + 1) → Rows.Step 1) : Mat :=
  (⟨m, 1, s⟩ : LineGraph).ker X E
    (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0 (fun _ => k) p' p μ

/-- A graph with one regulated photon of the momentum `l`. -/
noncomputable def lightOne (X : Params) (U : Ct) (p' p : Fin 4 → ℝ) (μ : Id)
    (l : Fin 4 → ℂ) {m : ℕ} (s : Fin (m + 1) → Rows.Step 1) : Mat :=
  (⟨m, 1, s⟩ : LineGraph).ker X U (fun _ => .scalar (lightFun X)) 0 (fun _ => l) p' p μ

/-- **The five graphs with a longitudinal photon and a counterterm.** -/
theorem vertex_one (hY : Plain Y X E) (p' p : Fin 4 → ℝ) (μ : Id) (k : Fin 4 → ℂ) :
    (1 / I * I ^ 1 : ℂ) • (
      longOne X E g p' p μ k ![out 0, line 0, Step.ext, back 0] +
      longOne X E g p' p μ k ![out 0, Step.ext, line 0, back 0] +
      longOne X E g p' p μ k ![outCt 0 0, Step.ext, back 0] +
      longOne X E g p' p μ k ![out 0, extCt 0, back 0] +
      longOne X E g p' p μ k ![out 0, Step.ext, backCt 0 0]) =
    (pairUnit X * (I * g 0 (dotC k k))) • (Y.d₁ •
        pairSum (Y.legL k (cv p') :: (word Y.m k [.vertex (probeAt X μ)] ++ [Y.legR k (cv p)])) +
      leaveSum [Y.legL k (cv p'), .vertex (probeAt X μ)] * epC Y.m 0 (cv p + k) *
        enterSum (word Y.m k [.step Y.d₁ Y.dm (cv p)] ++ [Y.legR k (cv p)]) +
      leaveSum (Y.legL k (cv p') :: word Y.m k [.step Y.d₁ Y.dm (cv p')]) *
        epC Y.m 0 (cv p' + k) * enterSum [.vertex (probeAt X μ), Y.legR k (cv p)]) := by
  rw [longOne, longOne, longOne, longOne, longOne,
    ker_one _ (c := (I * X.e) ^ 2 * (1 / I) ^ 3 * I * I) 1
      (epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k) *
        stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p + k) * epC X.m 0 (cv p + k)) 1
      (fun a => by
        simp only [probeAt]
        line_word ![(false, ![true]), (false, ![true]), (true, ![true])]),
    ker_one _ (c := (I * X.e) ^ 2 * (1 / I) ^ 3 * I * I) 1
      (epC X.m 0 (cv p' + k) * stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p' + k) *
        epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k)) 1
      (fun a => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true]), (true, ![true])]),
    ker_one _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X E 0) 1
      (epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k)) 1
      (fun a => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])]),
    ker_one _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X E 0) 1
      (epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k)) 1
      (fun a => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])]),
    ker_one _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X E 0) 1
      (epC X.m 0 (cv p' + k) * probeAt X μ * epC X.m 0 (cv p + k)) 1
      (fun a => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])])]
  have hc : ct₁ X E 0 = ct₂ X E 0 := hY.current.symm.trans hY.kinetic
  simp only [Loop₁.legL, Loop₁.legR, hY.mass, hY.kinetic, hY.scalar, hc, word, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Factor.letter, pairs_vertex, leave_vertex,
    enter_vertex, enter_step, leave_step]
  have hI : (1 / I : ℂ) = -I := by simp
  generalize epC X.m 0 (cv p + k) = s
  generalize epC X.m 0 (cv p' + k) = s'
  generalize stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p + k) = w
  generalize stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p' + k) = w'
  generalize slashC k = K
  generalize probeAt X μ = V
  simp only [hI, pairUnit, mul_one, one_mul, mul_assoc, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm]
  match_scalars <;> unit_ring

/-- A counterterm step with equal coefficients between two propagators. -/
theorem step_between {ζ : ℂ} {m : ℝ} {q : Fin 4 → ℂ} (h : denC m 0 q ≠ 0) :
    epC m 0 q * (stepValue m ζ ζ q * epC m 0 q) = (-ζ) • epC m 0 q := by
  have h1 : stepValue m ζ ζ q = -(ζ • inv m q) := by rw [stepValue, inv, smul_add, smul_smul]
  rw [h1, neg_mul, mul_neg, smul_mul_assoc, (inverse_epC h).2, mul_smul_comm, mul_one, neg_smul]

/-- **The five graphs with a counterterm of level** `1` that is `ζ` times `(1, 1, 1)`. -/
theorem vertex_raised (hY : Plain Y X E) {ζ : ℂ}
    (hU : ct₁ X U 1 = ζ ∧ ct₂ X U 1 = ζ ∧ ctₘ X U 1 = ζ) (p' p : Fin 4 → ℝ) (μ : Id) (y : Pt)
    (h1 : denC X.m 0 (cv p + Y.l y) ≠ 0) (h1' : denC X.m 0 (cv p' + Y.l y) ≠ 0) :
    (1 / I * I ^ 1 : ℂ) • (
      lightOne X U p' p μ (Y.l y) ![out 0, line 1, Step.ext, back 0] +
      lightOne X U p' p μ (Y.l y) ![out 0, Step.ext, line 1, back 0] +
      lightOne X U p' p μ (Y.l y) ![outCt 1 0, Step.ext, back 0] +
      lightOne X U p' p μ (Y.l y) ![out 0, extCt 1, back 0] +
      lightOne X U p' p μ (Y.l y) ![out 0, Step.ext, backCt 1 0]) =
    ζ • ∑ i, (Y.D y * Y.c i) • (Y.A i * epC Y.m 0 (cv p' + Y.l y) * probeAt X μ *
      epC Y.m 0 (cv p + Y.l y) * Y.B i) := by
  generalize hl : Y.l y = l at h1 h1'
  have e := step_between (ζ := ζ) h1
  have e' := step_between (ζ := ζ) h1'
  rw [lightOne, lightOne, lightOne, lightOne, lightOne,
    ker_plain _ (c := (I * X.e) ^ 2 * (1 / I) ^ 3 * I * I)
      (fun i => gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * ((epC X.m 0 (cv p + l) *
        (stepValue X.m (ct₂ X U 1) (ctₘ X U 1) (cv p + l) * epC X.m 0 (cv p + l))) * gamma i.1))))
      (fun i => by
        simp only [probeAt]
        line_word ![(false, ![true]), (false, ![true]), (true, ![true])]),
    ker_plain _ (c := (I * X.e) ^ 2 * (1 / I) ^ 3 * I * I)
      (fun i => gamma i.2 * ((epC X.m 0 (cv p' + l) *
        (stepValue X.m (ct₂ X U 1) (ctₘ X U 1) (cv p' + l) * epC X.m 0 (cv p' + l))) *
          (probeAt X μ * (epC X.m 0 (cv p + l) * gamma i.1))))
      (fun i => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true]), (true, ![true])]),
    ker_plain _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X U 1)
      (fun i => gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) *
        gamma i.1))))
      (fun i => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])]),
    ker_plain _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X U 1)
      (fun i => gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) *
        gamma i.1))))
      (fun i => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])]),
    ker_plain _ (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * ct₁ X U 1)
      (fun i => gamma i.2 * (epC X.m 0 (cv p' + l) * (probeAt X μ * (epC X.m 0 (cv p + l) *
        gamma i.1))))
      (fun i => by
        simp only [probeAt]
        line_word ![(false, ![true]), (true, ![true])])]
  simp only [hU.1, hU.2.1, hU.2.2, e, e', hY.mass, hY.left, hY.right, hY.factor, hY.photon, hl,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  simp only [← Finset.sum_add_distrib, ← add_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hI : (1 / I : ℂ) = -I := by simp
  rw [loopFactor, pairUnit, hI]
  unit_ring

end QED.FourLoop.SetThree.Ward

end
