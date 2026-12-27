/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardWord
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Chains of irreducible words, and the shares of the longitudinal photon

Without the longitudinal photon, an irreducible graph is a chain of one or more irreducible words
joined by propagators. With it the graph is irreducible exactly if one end lies on the first word or
on the external line before it, and the other end on the last word or on the external line after it.

`Dressed` collects, in any ring, the sums over the words:
* `σ`, `σ'`: the irreducible self-energies at the external momentum and at the moved one, on the
  left (`l`) and on the right (`r`) of the external photon, and `Γ`, `Γ'` the irreducible vertex;
* `g`: the propagator with all chains of words at the moved momentum, defined by `g = s + s σ' g`
  and `g = s + g σ' s`.

Proved are, for the sums `selfRows` and `vertexRows` over all irreducible graphs,
* `selfRows_eq`: `S g S - S`, plus insertions at momentum zero, with `S = a - σ`;
* `vertexRows_eq`: `S g Γ' g S - S g Γ - Γ g S + Γ`, plus insertions at momentum zero;
* `vertexRows_shares`: with the shares `-1` in units of the photon function, only the terms with a
  factor `S` at one end remain, and `vertexRows_shell`: these vanish between spinors on the shell.

The orders in the number of the other photons are the coefficients of a power series;
`chain_zero`, `chain_one`, `chain_two` write `g` in the orders needed for four loops as a sum over
chains.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Ward

variable {R : Type*} [Ring R]

/-! ### One external line -/

/-- The sums over words on one side of the external photon, or for the self-energy. -/
structure Side (R : Type*) where
  /-- The inverse propagator at the external momentum. -/
  a : R
  /-- The propagator at the moved momentum. -/
  s : R
  /-- The irreducible self-energy. -/
  σ : R
  /-- The irreducible self-energy at the moved momentum. -/
  σ' : R
  /-- The propagator with all chains at the moved momentum. -/
  g : R

namespace Side

/-- The equations of the propagator with all chains. -/
structure Dressed (T : Side R) : Prop where
  first : T.g = T.s + T.s * T.σ' * T.g
  last : T.g = T.s + T.g * T.σ' * T.s

/-- The inverse of the full propagator at the external momentum. -/
def full (T : Side R) : R := T.a - T.σ

/-- One end on the last word or on the external line on its left. -/
def leave (T : Side R) : R := T.σ - T.a * T.s * T.σ'

/-- One end on the first word or on the external line on its right. -/
def enter (T : Side R) : R := T.σ - T.σ' * (T.s * T.a)

theorem leave_mul (T : Side R) (h : T.Dressed) : T.leave * T.g = T.a * T.s - T.full * T.g := by
  have h1 : T.a * T.g = T.a * T.s + T.a * (T.s * T.σ' * T.g) := by
    conv_lhs => rw [h.first]
    rw [mul_add]
  rw [leave, full, sub_mul, sub_mul, h1]
  noncomm_ring

theorem mul_enter (T : Side R) (h : T.Dressed) : T.g * T.enter = T.s * T.a - T.g * T.full := by
  have h1 : T.g * T.a = T.s * T.a + T.g * T.σ' * T.s * T.a := by
    conv_lhs => rw [h.last]
    rw [add_mul]
  rw [enter, full, mul_sub, mul_sub, h1]
  noncomm_ring

end Side

/-! ### The two sums over graphs -/

/-- The sum over the irreducible self-energy graphs with one longitudinal photon: the photon on the
bare line, on a single word with the insertions `δ` at momentum zero, and on a longer chain. -/
def selfRows (T : Side R) (K δ : R) : R :=
  K * T.s * K +
    (T.a * T.s * T.σ' * (T.s * T.a) - T.a * T.s * T.σ - T.σ * (T.s * T.a) + T.σ + δ) +
    T.leave * T.g * T.enter

/-- The sum over the irreducible vertex graphs with one longitudinal photon. The external photon is
on the only word, on the last one, on the first one, or on a word between them. -/
def vertexRows (l r : Side R) (Γ Γ' δ : R) : R :=
  (l.a * l.s * Γ' * (r.s * r.a) - l.a * l.s * Γ - Γ * (r.s * r.a) + Γ + δ) +
    (Γ - l.a * l.s * Γ') * r.g * r.enter +
    l.leave * l.g * (Γ - Γ' * (r.s * r.a)) +
    l.leave * l.g * Γ' * r.g * r.enter

/-- **The Ward identity for the self-energy.** -/
theorem selfRows_eq (T : Side R) (h : T.Dressed) {b K : R} (δ : R) (hs : Inverse T.s b)
    (hK : K = b - T.a) :
    selfRows T K δ = T.full * T.g * T.full - T.full + (K + δ) := by
  have h1 : K * T.s * K = K - T.a + T.a * T.s * T.a := by
    rw [hK, sub_mul, hs.2, sub_mul, one_mul, mul_sub, mul_assoc T.a T.s b, hs.1]
    noncomm_ring
  have h2 : T.leave * T.g * T.enter =
      T.a * T.s * T.enter - T.full * (T.s * T.a - T.g * T.full) := by
    rw [T.leave_mul h, sub_mul, mul_assoc T.full, T.mul_enter h]
  rw [selfRows, h1, h2, Side.enter]
  simp only [Side.full]
  noncomm_ring

/-- **The Ward identity for the vertex.** -/
theorem vertexRows_eq (l r : Side R) (hl : l.Dressed) (hr : r.Dressed) (Γ Γ' δ : R) :
    vertexRows l r Γ Γ' δ =
      l.full * l.g * Γ' * r.g * r.full - l.full * l.g * Γ - Γ * r.g * r.full + Γ + δ := by
  rw [vertexRows, l.leave_mul hl, mul_assoc _ r.g, mul_assoc _ r.g, r.mul_enter hr]
  noncomm_ring

/-! ### Shares -/

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R]

/-- **The vertex with its shares.** The insertions of the shares of the longitudinal photon add
`-Γ`, in units of the photon function. Every term that remains has the inverse full propagator at
one end, or is an insertion at momentum zero. -/
theorem vertexRows_shares (l r : Side R) (hl : l.Dressed) (hr : r.Dressed) (Γ Γ' δ : R) :
    vertexRows l r Γ Γ' δ + (-1 : 𝕜) • Γ =
      l.full * l.g * Γ' * r.g * r.full - l.full * l.g * Γ - Γ * r.g * r.full + δ := by
  rw [vertexRows_eq l r hl hr, neg_one_smul]
  abel

/-- **The self-energy with its shares.** The shares add `-(σ - a)`. The result has the inverse full
propagator on both sides, beside the insertions at momentum zero. -/
theorem selfRows_shares (T : Side R) (h : T.Dressed) {b K : R} (δ : R) (hs : Inverse T.s b)
    (hK : K = b - T.a) :
    selfRows T K δ + (-1 : 𝕜) • (T.σ - T.a) = T.full * T.g * T.full + (K + δ) := by
  rw [selfRows_eq T h δ hs hK, neg_one_smul, Side.full]
  abel

/-- **Between spinors on the shell only insertions at momentum zero remain**, for any momentum
transfer. The hypotheses say that the full inverse propagator annihilates the two spinors. -/
theorem vertexRows_shell (l r : Side R) (hl : l.Dressed) (hr : r.Dressed) (Γ Γ' δ : R) {w u : R}
    (hw : w * l.full = 0) (hu : r.full * u = 0) :
    w * (vertexRows l r Γ Γ' δ + (-1 : 𝕜) • Γ) * u = w * δ * u := by
  have h (x : R) : x * r.full * u = 0 := by rw [mul_assoc, hu, mul_zero]
  rw [vertexRows_shares l r hl hr]
  simp only [mul_add, mul_sub, ← mul_assoc, hw, zero_mul, sub_zero, zero_sub]
  rw [add_mul, neg_mul, h, neg_zero, zero_add]

/-! ### Orders -/

/-- The chains of words with `n` photons: `chain s σ n` is the sum over all chains. -/
def chain (s : R) (σ : ℕ → R) : ℕ → R
  | 0 => s
  | n + 1 => s * ∑ i : Fin (n + 1), σ (n + 1 - i) * chain s σ i

theorem chain_zero (s : R) (σ : ℕ → R) : chain s σ 0 = s := by rw [chain]

theorem chain_one (s : R) (σ : ℕ → R) : chain s σ 1 = s * σ 1 * s := by
  rw [chain]; simp [chain_zero, mul_assoc]

theorem chain_two (s : R) (σ : ℕ → R) :
    chain s σ 2 = s * σ 2 * s + s * σ 1 * s * σ 1 * s := by
  rw [chain]; simp [Fin.sum_univ_two, chain_zero, chain_one, mul_assoc, mul_add]

end QED.FourLoop.SetThree.Ward
end
