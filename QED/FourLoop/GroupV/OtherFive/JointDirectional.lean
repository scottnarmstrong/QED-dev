/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A single directional test in place of a matrix

One may prove a bound for the action of the derivative on the row
instead of proving individual entries of a differential system.
A primitive bounds the cost of a segment, including improper endpoints.
-/

open Finset Filter Topology Set

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ}

/-- Product of the row with the original functions, before any change of basis. -/
noncomputable def pairing (w G : ℝ → Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w x i * G x i

/-- At a single point, the derivative combination is a linear combination of
the functions up to an allowed absolute error. The order of summation matters
for sharp bounds. All cancellations within the absolute value are available. -/
def Action (G : ℝ → Fin n → ℝ) (x : ℝ) (w b : Fin n → ℝ) (δ : ℝ) : Prop :=
  |∑ i, w i * deriv (fun t => G t i) x - ∑ i, b i * G x i| ≤ δ

/-- A pointwise scalar estimate. A component whose adjoint residual vanishes
does not require any bound on its value. -/
theorem pairing_bound {G w : ℝ → Fin n → ℝ} {x : ℝ} {w' b A : Fin n → ℝ} {δ D : ℝ}
    (hw : ∀ i, HasDerivAt (fun t => w t i) (w' i) x)
    (hg : ∀ i, DifferentiableAt ℝ (fun t => G t i) x)
    (ha : Action G x (w x) b δ)
    (hA : ∀ i, w' i + b i ≠ 0 → |G x i| ≤ A i)
    (hD : δ + ∑ i, |w' i + b i| * A i ≤ D) :
    ∃ d, HasDerivAt (pairing w G) d x ∧ |d| ≤ D := by
  let d := ∑ i, (w' i * G x i + w x i * deriv (fun t => G t i) x)
  refine ⟨d, HasDerivAt.fun_sum fun i _ => (hw i).mul (hg i).hasDerivAt, ?_⟩
  have he : d = (∑ i, w x i * deriv (fun t => G t i) x - ∑ i, b i * G x i) +
      ∑ i, (w' i + b i) * G x i := by
    unfold d
    simp only [add_mul, sum_add_distrib]
    abel
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ha ?_).trans hD)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  by_cases hi : w' i + b i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (hA i hi) (abs_nonneg _)

/-- A segment may be open at both ends. The two filters specify the
one-sided limits and allow the right endpoint to be infinity. -/
structure Window where
  I : Set ℝ
  convex : Convex ℝ I
  l : Filter ℝ
  r : Filter ℝ
  left : l.NeBot
  right : r.NeBot
  order : ∀ᶠ x in l, x ∈ I ∧ ∀ᶠ y in r, y ∈ I ∧ x ≤ y

namespace Window

/-- The usual open interval between successive cuts. -/
def between {a b : ℝ} (h : a < b) : Window where
  I := Ioo a b
  convex := convex_Ioo _ _
  l := 𝓝[>] a
  r := 𝓝[<] b
  left := inferInstance
  right := inferInstance
  order := by
    filter_upwards [Ioo_mem_nhdsGT h] with x hx
    refine ⟨hx, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact ⟨⟨hx.1.trans hy.1, hy.2⟩, hy.1.le⟩

/-- A last leg with the limit taken at infinity. -/
def tail (a : ℝ) : Window where
  I := Ioi a
  convex := convex_Ioi _
  l := 𝓝[>] a
  r := atTop
  left := inferInstance
  right := inferInstance
  order := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨hx, (eventually_ge_atTop x).mono fun _ hy => ⟨lt_of_lt_of_le hx hy, hy⟩⟩

/-- Monotonicity up to the two limits. -/
theorem le (W : Window) {f : ℝ → ℝ} {a b : ℝ}
    (hl : Tendsto f W.l (𝓝 a)) (hr : Tendsto f W.r (𝓝 b))
    (h : ∀ x ∈ W.I, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : a ≤ b := by
  let _ := W.left
  let _ := W.right
  have diff : DifferentiableOn ℝ f W.I := fun x hx =>
    (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg W.convex diff.continuousOn
    (diff.mono interior_subset) fun x hx => by
      obtain ⟨d, hd, h0⟩ := h x (interior_subset hx)
      rwa [hd.deriv]
  exact le_of_tendsto hl (W.order.mono fun x hx =>
    ge_of_tendsto hr (hx.2.mono fun _ hy => mono hx.1 hy.1 hy.2))

/-- A primitive for the absolute derivative bound suffices.
The proof uses no integrability assumption at an open or infinite endpoint. -/
theorem variation (W : Window) {f B : ℝ → ℝ} {a b c d ε : ℝ}
    (ha : Tendsto f W.l (𝓝 a)) (hb : Tendsto f W.r (𝓝 b))
    (hc : Tendsto B W.l (𝓝 c)) (hd : Tendsto B W.r (𝓝 d))
    (test : ∀ x ∈ W.I, ∃ v u, HasDerivAt f v x ∧ HasDerivAt B u x ∧ |v| ≤ u)
    (cost : d - c ≤ ε) : |a - b| ≤ ε := by
  have h₁ : c + a ≤ d + b := by
    refine W.le (hc.add ha) (hd.add hb) fun x hx => ?_
    obtain ⟨v, u, hv, hu, h⟩ := test x hx
    exact ⟨_, hu.add hv, by linarith [(abs_le.1 h).1]⟩
  have h₂ : c - a ≤ d - b := by
    refine W.le (hc.sub ha) (hd.sub hb) fun x hx => ?_
    obtain ⟨v, u, hv, hu, h⟩ := test x hx
    exact ⟨_, hu.sub hv, sub_nonneg.2 (abs_le.1 h).2⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Window

end QED.FourLoop.GroupV.OtherFive
