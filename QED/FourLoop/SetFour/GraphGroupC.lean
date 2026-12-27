/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphCheckC
public import QED.FourLoop.SetFour.GraphShare
public import QED.FourLoop.Results.GroupLimits

/-!
# Group IV(c) as a sum over 78 graphs

* `shapeAmplitude_IVc`: at fixed regulators the amplitude of group IV(c) is `amplitudeIVc`, the sum
  over the graphs without counterterm and the graphs with one counterterm of level `0`.
* `isOrderNineLimit_IVc_iff`: the coefficient of the group is `A` if and only if this sum has the
  coefficient `A` in the same limit.
* `IsSetIVc.counterterm`: every counterterm vertex is a `fermionCt` or a `gaugeCt` of level `0`
  on the open line.
* `shapeAmplitude_IVc_congr`, `isOrderNineShareLimitAt_IVc_iff`: the group reads only these
  coefficients, so a share of the counterterms of a higher level does not enter.
* `routed_IVc`: the only thing that a `Scheme` of shares can add to the group is a part of V.

That the limit exists is proved in `OpenGroup.lean`, `isOrderNineLimit_IVc`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open QED.ChainPilot
open QED.ChainPilot.KS (VertexValue)
open QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

/-- **The amplitude with the label IV(c) is the sum of all one-particle-irreducible graphs of the
shape IV(c)** at order nine. -/
theorem raw_IVc : Campaign.raw (lookup roster) .IVc = shapeAmplitude fun C g => IsSetIVc C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IVc_iff

namespace Ring

theorem fewC : ∀ n ∈ Finset.range 7,
    ((roster.rows n).all fun r => !decide (r.job = .IVc)) := by decide +kernel

theorem allC : (listC7 ++ listC8 ++ listC9).Nodup ∧
    ∀ x : Fin 6 × (Fin 8 ⊕ Fin 3 ⊕ Fin 2), x ∈ listC7 ++ listC8 ++ listC9 := by
  decide +kernel

/-- Every graph of IV(c) is the graph of a row of the campaign table. -/
theorem routed_hostC (x) : ∃ N, ∃ e : Entry N, Routed e (hostC x) :=
  exists_routed joinedC7 joinedC8 joinedC9 (allC.2 x)

theorem routed_chordC (i a) : ∃ N, ∃ e : Entry N, Routed e (chordC i a) :=
  routed_hostC (i, .inl a)

theorem routed_currentC (i v) : ∃ N, ∃ e : Entry N, Routed e (currentC i v) :=
  routed_hostC (i, .inr (.inl v))

theorem routed_massC (i v) : ∃ N, ∃ e : Entry N, Routed e (massC i v) :=
  routed_hostC (i, .inr (.inr v))

/-- **Group IV(c) at fixed regulators is the sum of its 78 graphs.** -/
theorem shapeAmplitude_IVc : shapeAmplitude (fun C g => IsSetIVc C g) = amplitudeIVc := by
  rw [← raw_IVc, ← sum_hostC]
  exact raw_eq_sum (by decide) (by decide) fewC joinedC7 joinedC8 joinedC9 allC

/-- **The coefficient of group IV(c)** is `A` if and only if the sum of the 78 graphs at fixed
regulators has the coefficient `A` in the limit of the regulators. -/
theorem isOrderNineLimit_IVc_iff {A : ℝ} : IsOrderNineLimit (fun C g => IsSetIVc C g) A ↔
    ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue amplitudeIVc P A := by
  rw [isOrderNineLimit_iff, shapeAmplitude_IVc]

theorem gauge_loopFour {n : ℕ} (e : Fin 3 → Fin n) (i : Fin 6) (s : Fin 4) :
    ∃ x, loopFour e i s = .gauge x := by
  fin_cases s <;> exact ⟨_, rfl⟩

theorem amplitudeIVc_congr {A B : Ct} (h₁ : A.d₁ (.inl 0) 0 = B.d₁ (.inl 0) 0)
    (h₂ : A.d₂ (.inl 0) 0 = B.d₂ (.inl 0) 0) (hm : A.dm (.inl 0) 0 = B.dm (.inl 0) 0)
    (P : Params) : amplitudeIVc P A = amplitudeIVc P B := by
  have key {b : ℕ} (r : Marked.Rule b) : SameAt A B (.inl 0) r := by
    cases r
    exacts [trivial, h₁, ⟨h₂, hm⟩]
  rw [amplitudeIVc]
  simp only [Finset.sum_apply, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) (Finset.sum_congr rfl fun v _ => ?_))
  all_goals
    exact graphAmplitude_congr P (fun _ => key _)
      fun s f => .of_gauge (gauge_loopFour _ i s)

end Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-- The counterterm vertices of the rows with the label IV(c). -/
theorem counter_rowsC : ∀ n : Fin 10, ∀ E ∈ (only roster .IVc).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds,
      (E.row.kinds t.1 = .fermionCt ∨ E.row.kinds t.1 = .gaugeCt) ∧ E.row.grad t = 0 ∧
        OnOpenLine E.row.rep t.1 := by decide +kernel

/-- **The counterterms of IV(c)** are of level `0` and on the open line. -/
theorem IsSetIVc.counterterm (h : IsSetIVc C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (t : Graded.CtVertex κ) :
    (κ t.1 = .fermionCt ∨ κ t.1 = .gaugeCt) ∧ g t = 0 ∧ OnOpenLine C t.1 := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_IVc_iff hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  obtain ⟨h₁, h₂, h₃⟩ := counter_rowsC ⟨N, size_lt E.degree⟩ E hE t
  refine ⟨h₁.imp (hκ t.1).trans (hκ t.1).trans, ?_, ?_⟩
  · rw [gradMap, Equiv.symm_apply_apply]
    exact h₂
  · exact (onOpenLine_relabel π hκ _ t.1).mpr h₃

/-- **Group IV(c) reads only the level-`0` counterterms of the electron**, the flavour `.inl 0` of
the open line, and not those of its regulator fermions. -/
theorem shapeAmplitude_IVc_congr {A B : Ct} (h₁ : A.d₁ (.inl 0) 0 = B.d₁ (.inl 0) 0)
    (h₂ : A.d₂ (.inl 0) 0 = B.d₂ (.inl 0) 0) (hm : A.dm (.inl 0) 0 = B.dm (.inl 0) 0)
    (P : Params) :
    shapeAmplitude (fun C g => IsSetIVc C g) P A =
      shapeAmplitude (fun C g => IsSetIVc C g) P B := by
  rw [Ring.shapeAmplitude_IVc, Ring.amplitudeIVc_congr h₁ h₂ hm P]

/-- **What a `Scheme` of shares assigns to IV(c).** A `Scheme` may give a part of the open-line
graphs V to IV(c), its step from `afterIII` to `afterBox`. It is meant for the level-`2` counterterm
of the light-by-light vertex. Apart from this part of V, no choice of shares moves anything to or
from the group. -/
theorem routed_IVc (s : Scheme) : routed (lookup roster) s .IVc =
    shapeAmplitude (fun C g => IsSetIVc C g) +
      (alter (Campaign.raw (lookup roster) .V) s.afterIII -
        alter (Campaign.raw (lookup roster) .V) s.afterBox) := by
  rw [← raw_IVc]
  simp [routed, move]

/-- **A share at a level above `0` changes nothing in group IV(c)**, if it exists for all
counterterms that are renormalized on shell through order `e⁴`. -/
theorem isOrderNineShareLimitAt_IVc_iff
    {Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop} {A : ℝ}
    {k : ℕ} (hk : k ≠ 0)
    (hS : ∀ P D, Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
      ∃ s, Share P D s) :
    IsOrderNineShareLimitAt k (fun C g => IsSetIVc C g) Share A ↔
      IsOrderNineLimit (fun C g => IsSetIVc C g) A :=
  shareLimitAt_iff_of_congr k (fun P _ _ => shapeAmplitude_IVc_congr
    (by simp [Graded.Counterterms.withLevel, hk.symm])
    (by simp [Graded.Counterterms.withLevel, hk.symm])
    (by simp [Graded.Counterterms.withLevel, hk.symm]) P) hS

end QED.FourLoop

end
