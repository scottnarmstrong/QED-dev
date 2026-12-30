/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointFlow
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# One-sided limits from the primitive alone

The segment tests force the scalar pairing to converge at both
ends, including an infinite end. Only the initial value, the final
value and the jump bounds need an identification of the limits.
-/

open Filter Topology Set

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

namespace Window

variable {f B : ℝ → ℝ} {W : Window}

/-- Control the distances between arbitrary interior values by the primitive. -/
theorem dist_le (W : Window)
    (test : ∀ x ∈ W.I, ∃ v u, HasDerivAt f v x ∧ HasDerivAt B u x ∧ |v| ≤ u)
    {x y : ℝ} (hx : x ∈ W.I) (hy : y ∈ W.I) : dist (f x) (f y) ≤ dist (B x) (B y) := by
  have aux {s t : ℝ} (hs : s ∈ W.I) (ht : t ∈ W.I) (hst : s ≤ t) :
      dist (f s) (f t) ≤ dist (B s) (B t) := by
    let P : Window :=
      ⟨W.I, W.convex, pure s, pure t, inferInstance, inferInstance, by simp [hs, ht, hst]⟩
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (B s)]
    exact P.variation (tendsto_pure_nhds f s) (tendsto_pure_nhds f t) (tendsto_pure_nhds B s)
      (tendsto_pure_nhds B t) test (le_abs_self _)
  rcases le_total x y with h | h
  · exact aux hx hy h
  · rw [dist_comm, dist_comm (B x)]
    exact aux hy hx h

/-- Convergence of the primitive implies convergence of the scalar quantity,
even if individual summands are unbounded. -/
theorem exists_limit (W : Window) {l : Filter ℝ} [l.NeBot] {c : ℝ} (hl : ∀ᶠ x in l, x ∈ W.I)
    (hc : Tendsto B l (𝓝 c))
    (test : ∀ x ∈ W.I, ∃ v u, HasDerivAt f v x ∧ HasDerivAt B u x ∧ |v| ≤ u) :
    ∃ a, Tendsto f l (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, ?_⟩)
  intro ε hε
  obtain ⟨t, ht, hs⟩ := (Metric.cauchy_iff.1 hc.cauchy_map).2 ε hε
  refine ⟨f '' (W.I ∩ B ⁻¹' t), image_mem_map (inter_mem hl ht), ?_⟩
  rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩ _ ⟨y, ⟨hy, hyt⟩, rfl⟩
  exact lt_of_le_of_lt (W.dist_le test hx hy) (hs _ hxt _ hyt)

/-- The interior of a segment is approached from each of its filters. -/
theorem inside (W : Window) : (∀ᶠ x in W.l, x ∈ W.I) ∧ ∀ᶠ y in W.r, y ∈ W.I := by
  let _ := W.left
  obtain ⟨x, -, h⟩ := W.order.exists
  exact ⟨W.order.mono fun _ hx => hx.1, h.mono fun _ hy => hy.1⟩

end Window

/-- Open segment with no data for the one-sided limits of the row itself. -/
structure OpenSegment {n : ℕ} (G : ℝ → Fin n → ℝ) (ε : ℚ) where
  W : Window
  w : ℝ → Fin n → ℝ
  B : ℝ → ℝ
  c : ℝ
  d : ℝ
  first : Tendsto B W.l (𝓝 c)
  last : Tendsto B W.r (𝓝 d)
  test : ∀ x ∈ W.I, ∃ v u, HasDerivAt (pairing w G) v x ∧ HasDerivAt B u x ∧ |v| ≤ u
  cost : d - c ≤ ε

namespace OpenSegment

variable {n : ℕ} {G : ℝ → Fin n → ℝ} {ε : ℚ} (S : OpenSegment G ε)

/-- The actual limit on the left. -/
noncomputable def start : ℝ := limUnder S.W.l (pairing S.w G)

/-- The actual limit on the right. -/
noncomputable def finish : ℝ := limUnder S.W.r (pairing S.w G)

/-- Existence of the limits is automatic. -/
noncomputable def close : Segment G S.start S.finish ε where
  W := S.W
  w := S.w
  left := by
    let _ := S.W.left
    exact tendsto_nhds_limUnder (S.W.exists_limit S.W.inside.1 S.first S.test)
  right := by
    let _ := S.W.right
    exact tendsto_nhds_limUnder (S.W.exists_limit S.W.inside.2 S.last S.test)
  B := S.B
  c := S.c
  d := S.d
  first := S.first
  last := S.last
  test := S.test
  cost := S.cost

/-- A single sequence approaching the initial end suffices to identify the first limit. -/
theorem start_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ} {a : ℝ}
    (hx : Tendsto x l S.W.l) (ha : Tendsto (fun i => pairing S.w G (x i)) l (𝓝 a)) :
    S.start = a := tendsto_nhds_unique (S.close.left.comp hx) ha

/-- The same reduction is available at infinity. -/
theorem finish_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ} {a : ℝ}
    (hx : Tendsto x l S.W.r) (ha : Tendsto (fun i => pairing S.w G (x i)) l (𝓝 a)) :
    S.finish = a := tendsto_nhds_unique (S.close.right.comp hx) ha

end OpenSegment

end QED.FourLoop.GroupV.OtherFive
