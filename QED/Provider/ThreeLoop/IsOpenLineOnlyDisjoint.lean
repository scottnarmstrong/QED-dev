/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.VPChain.IsVPChain

/-!
# Provider for `QED.ThreeLoop.isOpenLineOnly_disjoint`

Proves (ME₂) by excluding closed fermion cycles and photon counterterm vertices.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop
open QED.WickModel (Contraction)

/-- A point outside a cycle of length at most two is not in the same cycle. -/
private theorem setE_not_sameCycle_of_two {α : Type} [Finite α] {σ : Equiv.Perm α} {x u w : α}
    (hu : σ u = w) (hw : σ w = u) (hxu : x ≠ u) (hxw : x ≠ w) : ¬ σ.SameCycle x u := by
  intro h
  obtain ⟨n, -, hn⟩ := h.symm.exists_pow_eq'
  have key : ∀ n : ℕ, (σ ^ n) u = u ∨ (σ ^ n) u = w := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr hu
      · exact Or.inl hw
  rcases key n with h | h <;> rw [h] at hn
  · exact hxu hn.symm
  · exact hxw hn.symm

/-- (ME₂) Disjointness from sets (a), (b), and (d), and the precise overlap with set (c). -/
theorem isOpenLineOnly_disjoint {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    {g : Graded.Grading κ} :
    ¬ (IsOpenLineOnly C ∧ IsSetA C) ∧ ¬ (IsOpenLineOnly C ∧ VPChain.IsVPChain 2 C) ∧
      ¬ (IsOpenLineOnly C ∧ IsSetD C) ∧
      (IsOpenLineOnly C ∧ IsSetC C g ↔ IsOpenLineOnly C ∧
        ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀) := by
  have off : ∀ u w : Wick.FermionVertex κ, C.1.1 (.inr u) = .inr w →
      C.1.1 (.inr w) = .inr u → ¬ (C.1.1).SameCycle (.inl 0) (.inr u) := fun u w hu hw =>
    setE_not_sameCycle_of_two hu hw (by simp) (by simp)
  have onl : IsOpenLineOnly C → ∀ u : Wick.FermionVertex κ,
      (C.1.1).SameCycle (.inl 0) (.inr u) := by
    intro hE u
    obtain ⟨v, hv, hc⟩ := hE u.1
    rwa [show v = u from Subtype.ext hv] at hc
  have noct : IsOpenLineOnly C → ∀ t : Fin N, κ t ≠ .photonCt := by
    intro hE t ht
    obtain ⟨v, hv, -⟩ := hE t
    exact v.2 (by rw [hv]; exact ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hE, a, b, c, sa, sb, sc, x, y, -, -, -, -, -, -, -, -, -, -, -, -, -, hor⟩
    rcases hor with ⟨hx, -⟩ | ⟨u, w, -, -, hnot, -⟩
    · exact noct hE _ hx
    · exact hnot 0 (onl hE u)
  · rintro ⟨hE, a, b, c, sb, src, dst, -, -, -, -, -, -, -, -, -, -, -, -, hins, -⟩
    rcases hins 0 with ⟨-, -, -, u, w, -, -, huw, hwu⟩ | ⟨hct, -⟩
    · exact off u w huw hwu (onl hE u)
    · exact noct hE _ hct
  · rintro ⟨hE, -, a, b, c, u, sa, sb, sc, su, xa, xb, xc, -, -, -, -, hu, -⟩
    exact hu 0 (onl hE u)
  · constructor
    · rintro ⟨hE, -, h | h | h⟩
      · obtain ⟨t₀, hct, -⟩ := h
        exact absurd hct (noct hE t₀)
      · obtain ⟨u, w, -, -, -, hσu, hσw, -⟩ := h
        exact absurd (onl hE u) (off u w hσu hσw)
      · exact ⟨hE, h.2⟩
    · rintro ⟨hE, h⟩
      exact ⟨hE, fun t ht => absurd ht (noct hE t.1), Or.inr (Or.inr ⟨hE, h⟩)⟩

end QED.Provider.ThreeLoop

end
