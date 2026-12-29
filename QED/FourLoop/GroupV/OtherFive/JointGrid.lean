/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointColumns
public import QED.Algebra.IBPCertEval

/-!
# Finite polynomial checks for contracted columns

Interpolation is used on identities of coefficients after clearing
denominators. No sampling assertion is made about the integrals. The
polynomial may be evaluated at a zero of a denominator, since the grid
checks only its numerator.
-/

open Filter Topology
open QED.Algebra.IBPCert (PolyLt)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Vanishing on a rectangle whose two sizes exceed the corresponding degrees.
For the inner variable only the finitely many sampled outer arguments matter. -/
structure Grid (P : ℝ → ℝ → ℝ) (m n : ℕ) : Prop where
  outer : ∀ y, PolyLt m (fun x => P x y)
  inner : ∀ i : ℕ, i < m → PolyLt n (P i)
  test : ∀ i : ℕ, i < m → ∀ j : ℕ, j < n → P i j = 0

/-- Univariate interpolation twice gives the full polynomial identity. -/
theorem Grid.zero {P : ℝ → ℝ → ℝ} {m n : ℕ} (h : Grid P m n) (x y : ℝ) : P x y = 0 :=
  (h.outer y).eq_zero (fun i hi => (h.inner i hi).eq_zero (h.test i hi) y) x

/-- At a fixed path point, clear the denominators of a proposed equality of
columns. The two grid coordinates may be shifted, for example to `1-t` and `d-4`.
Only the denominator in this equality must be nonzero near four. -/
def GridEq (a b : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → ℝ → ℝ) (m n : ℕ) (x : ℝ) (y den : ℝ → ℝ), Grid P m n ∧
    ∀ᶠ d in toFour, den d ≠ 0 ∧ den d * (a d - b d) = P x (y d)

namespace GridEq

variable {a b : ℝ → ℝ}

/-- Poles at dimension four are allowed on either side. -/
theorem eq (h : GridEq a b) : a =ᶠ[toFour] b := by
  obtain ⟨P, m, n, x, y, den, g, hc⟩ := h
  filter_upwards [hc] with d hd
  exact sub_eq_zero.1 ((mul_eq_zero.1 (hd.2.trans (g.zero x (y d)))).resolve_left hd.1)

/-- A regular quotient gives the projected coefficient after cancellation. -/
theorem limit {u v : ℝ → ℝ} (h : GridEq a (fun d => u d / v d))
    (hu : ContinuousAt u 4) (hv : ContinuousAt v 4) (h0 : v 4 ≠ 0) {r : ℝ}
    (hr : u 4 = r * v 4) : Tendsto a toFour (𝓝 r) := by
  have ht := (hu.tendsto.div hv.tendsto h0).mono_left toFour_nhds
  rw [hr, mul_div_cancel_right₀ _ h0] at ht
  exact ht.congr' h.eq.symm

end GridEq

/-- The finite tests can be applied only to the auxiliary labels. For the kept
columns use any projection proofs, including `GridEq.limit`. -/
theorem Witness.action_of_grid {n : ℕ} {D : Family n} {t : ℝ} (H : Witness D t)
    (ext : ∀ i, Regular (D.side i)) (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} (p : H.Projects w b)
    (hc : ∀ k ∈ H.labels, GridEq (fun d => combine H.rows (H.mult d) (H.C d) k) 0) :
    Action D.value t w b 0 := by
  apply H.action_of_cancel ext ht h1 p
  apply Eventually.frequently
  exact (eventually_all_finset H.labels).2 fun k hk => (hc k hk).eq

end QED.FourLoop.GroupV.OtherFive
