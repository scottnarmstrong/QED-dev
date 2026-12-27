/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphCheckB
public import QED.FourLoop.SetFour.GraphShare
public import QED.FourLoop.Results.GroupLimits

/-!
# Group IV(b) as a sum over 108 graphs

* `shapeAmplitude_IVb`: at fixed regulators the amplitude of group IV(b) is `amplitudeIVb`, the sum
  over the graphs without counterterm and the graphs with one counterterm of level `0`.
* `isOrderNineLimit_IVb_iff`: the coefficient of the group is `A` if and only if this sum has the
  coefficient `A` in the same limit.
* `IsSetIVb.counterterm`: every counterterm vertex is a `fermionCt` or a `gaugeCt` of level `0`
  on the closed loop.
* `shapeAmplitude_IVb_congr`, `isOrderNineShareLimitAt_IVb_iff`: the group reads only these
  coefficients, so a share of the counterterms of a higher level does not enter.
* `routed_IVb`: no choice of shares in a `Scheme` moves anything to or from the group.

That the limit exists is proved in `LoopGroupB.lean`, `isOrderNineLimit_IVb`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open QED.ChainPilot
open QED.ChainPilot.KS (VertexValue)
open QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

/-- **The amplitude with the label IV(b) is the sum of all one-particle-irreducible graphs of the
shape IV(b)** at order nine. -/
theorem raw_IVb : Campaign.raw (lookup roster) .IVb = shapeAmplitude fun C g => IsSetIVb C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IVb_iff

namespace Ring

theorem fewB : ∀ n ∈ Finset.range 7,
    ((roster.rows n).all fun r => !decide (r.job = .IVb)) := by decide +kernel

theorem allB : (listB7 ++ listB8 ++ listB9).Nodup ∧
    ∀ x : Fin 6 × (Fin 10 ⊕ Fin 4 ⊕ Fin 4), x ∈ listB7 ++ listB8 ++ listB9 := by
  decide +kernel

/-- Every graph of IV(b) is the graph of a row of the campaign table. -/
theorem routed_hostB (x) : ∃ N, ∃ e : Entry N, Routed e (hostB x) :=
  exists_routed joinedB7 joinedB8 joinedB9 (allB.2 x)

theorem routed_chordB (i a) : ∃ N, ∃ e : Entry N, Routed e (chordB i a) :=
  routed_hostB (i, .inl a)

theorem routed_currentB (i v) : ∃ N, ∃ e : Entry N, Routed e (currentB i v) :=
  routed_hostB (i, .inr (.inl v))

theorem routed_massB (i v) : ∃ N, ∃ e : Entry N, Routed e (massB i v) :=
  routed_hostB (i, .inr (.inr v))

/-- **Group IV(b) at fixed regulators is the sum of its 108 graphs.** -/
theorem shapeAmplitude_IVb : shapeAmplitude (fun C g => IsSetIVb C g) = amplitudeIVb := by
  rw [← raw_IVb, ← sum_hostB]
  exact raw_eq_sum (by decide) (by decide) fewB joinedB7 joinedB8 joinedB9 allB

/-- **The coefficient of group IV(b)** is `A` if and only if the sum of the 108 graphs at fixed
regulators has the coefficient `A` in the limit of the regulators. -/
theorem isOrderNineLimit_IVb_iff {A : ℝ} : IsOrderNineLimit (fun C g => IsSetIVb C g) A ↔
    ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue amplitudeIVb P A := by
  rw [isOrderNineLimit_iff, shapeAmplitude_IVb]

theorem gauge_lineThree {n : ℕ} (e : Fin 3 → Fin n) (s : Fin 3) :
    ∃ x, lineThree e s = .gauge x := by
  fin_cases s <;> exact ⟨_, rfl⟩

theorem amplitudeIVb_congr {A B : Ct}
    (h : ∀ f, A.d₁ f 0 = B.d₁ f 0 ∧ A.d₂ f 0 = B.d₂ f 0 ∧ A.dm f 0 = B.dm f 0) (P : Params) :
    amplitudeIVb P A = amplitudeIVb P B := by
  have key (f : Fields) {b : ℕ} (r : Marked.Rule b) : SameAt A B f r := by
    cases r
    exacts [trivial, (h f).1, (h f).2]
  rw [amplitudeIVb]
  simp only [Finset.sum_apply, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) (Finset.sum_congr rfl fun v _ => ?_))
  all_goals
    exact graphAmplitude_congr P (fun s => .of_gauge (gauge_lineThree _ s))
      fun _ f => key f _

end Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-- The counterterm vertices of the rows with the label IV(b). -/
theorem counter_rowsB : ∀ n : Fin 10, ∀ E ∈ (only roster .IVb).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds,
      (E.row.kinds t.1 = .fermionCt ∨ E.row.kinds t.1 = .gaugeCt) ∧ E.row.grad t = 0 ∧
        ¬ OnOpenLine E.row.rep t.1 := by decide +kernel

/-- **The counterterms of IV(b)** are of level `0` and on the closed loop. -/
theorem IsSetIVb.counterterm (h : IsSetIVb C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (t : Graded.CtVertex κ) :
    (κ t.1 = .fermionCt ∨ κ t.1 = .gaugeCt) ∧ g t = 0 ∧ ¬ OnOpenLine C t.1 := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_IVb_iff hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  obtain ⟨h₁, h₂, h₃⟩ := counter_rowsB ⟨N, size_lt E.degree⟩ E hE t
  refine ⟨h₁.imp (hκ t.1).trans (hκ t.1).trans, ?_, fun h => h₃ ?_⟩
  · rw [gradMap, Equiv.symm_apply_apply]
    exact h₂
  · exact (onOpenLine_relabel π hκ _ t.1).mp h

/-- **Group IV(b) reads only the level-`0` counterterms of the fermions.** The flavours are the
electron and its two regulator fermions, since the counterterms are on the closed loop. -/
theorem shapeAmplitude_IVb_congr {A B : Ct}
    (h : ∀ f, A.d₁ f 0 = B.d₁ f 0 ∧ A.d₂ f 0 = B.d₂ f 0 ∧ A.dm f 0 = B.dm f 0) (P : Params) :
    shapeAmplitude (fun C g => IsSetIVb C g) P A =
      shapeAmplitude (fun C g => IsSetIVb C g) P B := by
  rw [Ring.shapeAmplitude_IVb, Ring.amplitudeIVb_congr h P]

/-- **No choice of shares moves a part of the amplitude to or from group IV(b).** -/
theorem routed_IVb (s : Scheme) : routed (lookup roster) s .IVb =
    shapeAmplitude fun C g => IsSetIVb C g := by
  rw [← raw_IVb]
  simp [routed, move]

/-- **A share at a level above `0` changes nothing in group IV(b)**, if it exists for all
counterterms that are renormalized on shell through order `e⁴`. -/
theorem isOrderNineShareLimitAt_IVb_iff
    {Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop} {A : ℝ}
    {k : ℕ} (hk : k ≠ 0)
    (hS : ∀ P D, Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
      ∃ s, Share P D s) :
    IsOrderNineShareLimitAt k (fun C g => IsSetIVb C g) Share A ↔
      IsOrderNineLimit (fun C g => IsSetIVb C g) A :=
  shareLimitAt_iff_of_congr k (fun P _ _ => shapeAmplitude_IVb_congr
    (fun f => by simp [Graded.Counterterms.withLevel, hk.symm]) P) hS

end QED.FourLoop

end
