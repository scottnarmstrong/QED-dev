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
public import QED.Frozen.Graded.GradedOrder
public import QED.Frozen.WickModel.IsOnePI
import QED.ChainProof.SetCLinkClassMain
import QED.TwoLoop.RelabelCountertermValue

/-! # The overlap of set (e) with the other sixth-order sets -/

public section

namespace QED.TotalProof

open QED.WickModel (Contraction IsOnePI)
open QED.ThreeLoop

/-- A point outside a cycle of length at most two is not in the same cycle. -/
private theorem levels_not_sameCycle_of_two {α : Type} [Finite α] {σ : Equiv.Perm α} {x u w : α}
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

/-- Set (e) is disjoint from (a), (b), and (d), and overlaps (c) at its VP share. -/
theorem isOpenLineOnly_disjoint_aux {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) :
    ¬ (IsOpenLineOnly C ∧ IsSetA C) ∧ ¬ (IsOpenLineOnly C ∧ VPChain.IsVPChain 2 C) ∧
      ¬ (IsOpenLineOnly C ∧ IsSetD C) ∧
      (IsOpenLineOnly C ∧ IsSetC C g ↔ IsOpenLineOnly C ∧
        ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀) := by
  have off : ∀ u w : Wick.FermionVertex κ, C.1.1 (.inr u) = .inr w →
      C.1.1 (.inr w) = .inr u → ¬ (C.1.1).SameCycle (.inl 0) (.inr u) := fun u w hu hw =>
    levels_not_sameCycle_of_two hu hw (by simp) (by simp)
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

open QED.ChainProof.SetCLink QED.TwoLoop.Relabel QED.GradedProof.VP2

private theorem levels_repsCS_walk {N : ℕ} :
    ∀ R ∈ repsCS N, ∀ t : Fin N, ∃ h : R.kinds t ≠ .photonCt,
      ∃ i : Fin (N + 1), (R.rep.1.1 ^ i.val) (.inl 0) = .inr ⟨t, h⟩ := by
  by_cases e3 : N = 3
  · subst e3; decide +kernel
  by_cases e4 : N = 4
  · subst e4; decide +kernel
  rw [repsCS_eq_nil e3 e4]
  simp

/-- Outside set (e), set (c) has no level-one fermionic counterterm. -/
theorem level_ne_one_of_isSetC {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7) (hC : IsOnePI C)
    (hc : ThreeLoop.IsSetC C g) (he : ¬ ThreeLoop.IsOpenLineOnly C) :
    ∀ t : Graded.CtVertex κ, κ t.1 ≠ .photonCt → g t ≠ 1 := by
  obtain ⟨R, hR, π, hk, rfl, hgrad⟩ := exists_rep_setC g hg hC hc
  change R ∈ repsCZ N ++ repsCS N at hR
  rcases List.mem_append.mp hR with hR | hR
  · rw [hgrad, (repsCZ_props R hR).2, gradMap_zero]
    intro t _
    exact Nat.zero_ne_one
  · exfalso
    apply he
    intro t
    obtain ⟨x, rfl⟩ := π.surjective t
    obtain ⟨hx, i, hi⟩ := levels_repsCS_walk R hR x
    have hc' : R.rep.1.1.SameCycle (.inl 0) (.inr ⟨x, hx⟩) :=
      ⟨(i.val : ℤ), by rwa [zpow_natCast]⟩
    exact ⟨fvMap π hk ⟨x, hx⟩, rfl,
      (sameCycle_relabelK_iff π hk R.rep _ _).mp hc'⟩

end QED.TotalProof

end
