/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Coefficient

/-!
# The allocation of the counterterms and the coefficient of group V

* `existsUnique_allocation`: the conditions `Allocation.IsOnShell` have exactly one solution, at
  admissible regulators.
* `isGroupVCoefficient_iff`: `IsGroupVCoefficient A` in terms of one choice of the allocation.
* `IsGroupVCoefficient.unique`: group V has at most one coefficient.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- **The allocation exists and is unique**, at admissible regulators and for counterterms that
satisfy the conditions of the full theory. -/
theorem existsUnique_allocation {P : Params} {D : Ct} (hp : Physical P) (hd : through P D) :
    ∃! x : Allocation, x.IsOnShell P D := by
  obtain ⟨⟨s, σ⟩, h, hu⟩ := Shares.existsUnique_isDressedLineShareOnShell hp hd.lower
  obtain ⟨a, ha, hau⟩ := Shares.existsUnique_isTwoLoopVPShareOnShell hp.toRegulated hd.lower
  obtain ⟨c, hc, hcu⟩ := Shares.existsUnique_isVPChainTwoShareOnShell hp.toRegulated hd.lower
  refine ⟨⟨s, σ, a, c⟩, ⟨h, ha, hc⟩, ?_⟩
  rintro ⟨s', σ', a', c'⟩ ⟨h', ha', hc'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (s', σ') h')
  rw [hau a' ha', hcu c' hc']

/-- Two functions that agree above the mass shell and on it have the same one-sided derivative
there. -/
theorem hasDerivWithinAt_Ici_of_eventuallyEq {f g : ℝ → ℂ} {m : ℝ} {v : ℂ} (hm : f (-m) = g (-m))
    (hfg : f =ᶠ[𝓝[>] (-m)] g) (hf : HasDerivAt f v (-m)) :
    HasDerivWithinAt g v (Ici (-m)) (-m) := by
  exact (hf.hasDerivWithinAt.congr_of_eventuallyEq hfg.symm hm.symm).Ici_of_Ioi

/-- An allocation can be chosen for all parameters at once. -/
theorem exists_choice_isOnShell : ∃ a : Choice, a.IsOnShell := by
  have h : ∀ P D, ∃ x : Allocation, Physical P → through P D → x.IsOnShell P D := by
    intro P D
    by_cases h : Physical P ∧ through P D
    · obtain ⟨x, hx⟩ := (existsUnique_allocation h.1 h.2).exists
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨⟨0, 0, 0, 0⟩, fun hp hd => (h ⟨hp, hd⟩).elim⟩
  choose a ha using h
  exact ⟨a, ha⟩

/-- On a physical shell the existential estimate already controls every
    prescription limit and every associated pair of form factors. -/
theorem isCloseTo_iff_estimate {P : Params} {D : Ct} {a : Choice} {p' p : Momentum} {A η Q : ℝ}
    (hp : Physical P) (hs : OrderNine.shell P.m Q p' p) :
    IsCloseTo P ((a P D).remainder D) p' p A η ↔ Estimate (amplitude a) A η P D p' p := by
  constructor
  · rintro ⟨⟨V, hV⟩, h⟩
    obtain ⟨⟨F, hF⟩, hA⟩ := h V hV
    exact ⟨V, F, hV, hF, hA F hF⟩
  · rintro ⟨V, F, hV, hF, hA⟩
    refine ⟨⟨V, hV⟩, fun U hU => ?_⟩
    have hu : U = V := by
      funext μ
      exact Matrix.ext fun i j => tendsto_nhds_unique (hU μ i j) (hV μ i j)
    subst U
    refine ⟨⟨F, hF⟩, fun G hG => ?_⟩
    have proj := @OneLoop.eq_formFactorProj_of_isFormFactorPair P.e P.m hp.he hp.hm.ne'
      p' p hs.1 hs.2.1 hs.2.2.2.2.1 V
    rw [(proj hG).trans (proj hF).symm]
    exact hA

/-- Only one global choice is needed, because all valid choices agree
    on the cofinal physical domain. -/
theorem isGroupVCoefficient_iff_block {a : Choice} (ha : a.IsOnShell) (A : ℝ) :
    IsGroupVCoefficient A ↔ Block (amplitude a) A := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    intro X _ _ hp hx D hd
    obtain ⟨Q, hQ, hs⟩ := (hx.2 D hd).2 (a X D) (ha X D hp.1 hd)
    exact ⟨Q, hQ, fun p' p hpp => (isCloseTo_iff_estimate (D := D) (a :=
        a) hp.1 hpp).mp (hs p' p hpp)⟩
  · intro h P he hm η hη
    apply Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    intro X _ _ hp hx
    refine ⟨PowerCounting.Origin.exists_through hp.1.toRegulated, fun D hd =>
      ⟨⟨a X D, ha X D hp.1 hd⟩, fun x hv => ?_⟩⟩
    have heq := (existsUnique_allocation hp.1 hd).unique hv (ha X D hp.1 hd)
    subst x
    obtain ⟨Q, hQ, hs⟩ := hx D hd
    exact ⟨Q, hQ, fun p' p hpp => (isCloseTo_iff_estimate (D := D) (a :=
        a) hp.1 hpp).mpr (hs p' p hpp)⟩

/-- **The coefficient of group V in terms of one amplitude**: for any choice of the allocation, the
vertex of the graphs with one open line has the coefficient `A`. -/
theorem isGroupVCoefficient_iff (A : ℝ) : IsGroupVCoefficient A ↔
    (∃ a : Choice, a.IsOnShell) ∧ ∀ a : Choice, a.IsOnShell → Block (amplitude a) A := by
  refine ⟨fun h => ⟨exists_choice_isOnShell, fun _ ha => (isGroupVCoefficient_iff_block ha A).mp h⟩,
      ?_⟩
  rintro ⟨⟨a, ha⟩, h⟩
  exact (isGroupVCoefficient_iff_block ha A).mpr (h a ha)

/-- **Group V has at most one coefficient.** -/
theorem IsGroupVCoefficient.unique {A B : ℝ} (ha : IsGroupVCoefficient A)
    (hb : IsGroupVCoefficient B) : A = B := by
  by_contra hne
  let η := dist A B / 2
  have hη : 0 < η := half_pos (dist_pos.mpr hne)
  have common := Cutoffs.zip (ha OrderNine.unit one_ne_zero one_pos η hη)
    (hb OrderNine.unit one_ne_zero one_pos η hη) (K := fun X => 0 < X.m ∧
      ∃ D, through X D ∧ ∃ x : Allocation, x.IsOnShell X D ∧
      ∃ Q > 0, ∃ R > 0,
        (∀ p' p, OrderNine.shell X.m Q p' p → IsCloseTo X (x.remainder D) p' p A η) ∧
        (∀ p' p, OrderNine.shell X.m R p' p → IsCloseTo X (x.remainder D) p' p B η)) (by
      intro X _ hm h k
      obtain ⟨D, hd⟩ := h.1
      obtain ⟨x, hx⟩ := (h.2 D hd).1
      obtain ⟨Q, hQ, hA⟩ := (h.2 D hd).2 x hx
      obtain ⟨R, hR, hB⟩ := (k.2 D hd).2 x hx
      exact ⟨hm.symm ▸ one_pos, D, hd, x, hx, Q, hQ, R, hR, hA, hB⟩)
  obtain ⟨X, hm, D, _, x, _, Q, hQ, R, hR, hA, hB⟩ := common.witness one_pos
  obtain ⟨p', p, h₁, h₂⟩ := OrderNine.pair hm hQ hR
  obtain ⟨⟨V, hv⟩, h⟩ := hA p' p h₁
  obtain ⟨⟨F, hf⟩, g⟩ := h V hv
  have l := g F hf
  have r := ((hB p' p h₂).2 V hv).2 F hf
  have t := dist_triangle (A : ℂ) (observable X F) (B : ℂ)
  rw [dist_eq_norm (A : ℂ) (B : ℂ), ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm,
    dist_comm (A : ℂ), dist_eq_norm (observable X F) _, dist_eq_norm (observable X F) _] at t
  exact (lt_irrefl (dist A B)) ((t.trans_lt (add_lt_add l r)).trans_eq (add_halves _))

end

end QED.FourLoop.GroupV

end
