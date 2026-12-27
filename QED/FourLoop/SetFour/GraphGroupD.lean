/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphCheckD
public import QED.FourLoop.SetFour.GraphShare
public import QED.FourLoop.Results.GroupLimits

/-!
# Group IV(d) as a sum over 18 graphs

* `shapeAmplitude_IVd`: at fixed regulators the amplitude of group IV(d) is `amplitudeIVd`, the sum
  over the six orders of the light-by-light loop and the three places of the external photon.
* `isOrderNineLimit_IVd_iff`: the coefficient of the group is `A` if and only if this sum has the
  coefficient `A` in the same limit.
* `IsSetIVd.gauge`: the graphs have no counterterm vertex.
* `shapeAmplitude_IVd_congr`, `isOrderNineShareLimitAt_IVd_iff`: the group does not depend on the
  counterterms, so no share of them enters.
* `routed_IVd`: the only thing that a `Scheme` of shares can add to the group is a part of V.

That the limit exists is proved in `InnerGroup.lean`, `isOrderNineLimit_IVd`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.KS (VertexValue)
open QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

/-- **The amplitude with the label IV(d) is the sum of all one-particle-irreducible graphs of the
shape IV(d)** at order nine. -/
theorem raw_IVd : Campaign.raw (lookup roster) .IVd = shapeAmplitude fun C g => IsSetIVd C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IVd_iff

namespace Ring

theorem fewD : ∀ n ∈ Finset.range 7,
    ((roster.rows n).all fun r => !decide (r.job = .IVd)) := by decide +kernel

theorem allD : (listD7 ++ listD8 ++ listD9).Nodup ∧
    ∀ x : Fin 6 × Fin 3, x ∈ listD7 ++ listD8 ++ listD9 := by decide +kernel

/-- Every graph of IV(d) is the graph of a row of the campaign table. -/
theorem routed_hostD (x) : ∃ N, ∃ e : Entry N, Routed e (hostD x) :=
  exists_routed joinedD7 joinedD8 joinedD9 (allD.2 x)

theorem routed_graphD (i a) : ∃ N, ∃ e : Entry N, Routed e (graphD i a) := routed_hostD (i, a)

/-- **Group IV(d) at fixed regulators is the sum of its 18 graphs.** -/
theorem shapeAmplitude_IVd : shapeAmplitude (fun C g => IsSetIVd C g) = amplitudeIVd := by
  rw [← raw_IVd, ← sum_hostD]
  exact raw_eq_sum (by decide) (by decide) fewD joinedD7 joinedD8 joinedD9 allD

/-- **The coefficient of group IV(d)** is `A` if and only if the sum of the 18 graphs at fixed
regulators has the coefficient `A` in the limit of the regulators. -/
theorem isOrderNineLimit_IVd_iff {A : ℝ} : IsOrderNineLimit (fun C g => IsSetIVd C g) A ↔
    ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue amplitudeIVd P A := by
  rw [isOrderNineLimit_iff, shapeAmplitude_IVd]

theorem gauge_lineD : ∀ a s, ∃ x, lineD a s = .gauge x := by decide

theorem gauge_loopD : ∀ i s, ∃ x, loopD i s = .gauge x := by decide

theorem amplitudeIVd_congr (P : Params) (A B : Ct) : amplitudeIVd P A = amplitudeIVd P B := by
  rw [amplitudeIVd]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  exact graphAmplitude_congr P (fun s => .of_gauge (gauge_lineD a s)) fun s f =>
    .of_gauge (gauge_loopD i s)

end Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-- Every vertex of a row with the label IV(d) is a `gauge` vertex. -/
theorem gauge_rowsD : ∀ n : Fin 10, ∀ E ∈ (only roster .IVd).rows n.val,
    ∀ v, E.row.kinds v = .gauge := by decide +kernel

/-- **The graphs of IV(d) have no counterterm.** -/
theorem IsSetIVd.gauge (h : IsSetIVd C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (v : Fin N) : κ v = .gauge := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_IVd_iff hg hi).mpr h)
  obtain ⟨v, rfl⟩ := π.surjective v
  exact (hκ v).trans (gauge_rowsD ⟨N, size_lt E.degree⟩ E hE v)

/-- **Group IV(d) does not depend on the counterterms.** -/
theorem shapeAmplitude_IVd_congr (P : Params) (A B : Ct) :
    shapeAmplitude (fun C g => IsSetIVd C g) P A =
      shapeAmplitude (fun C g => IsSetIVd C g) P B := by
  rw [Ring.shapeAmplitude_IVd, Ring.amplitudeIVd_congr P A B]

/-- **What a `Scheme` of shares assigns to IV(d).** A `Scheme` may give a part of the open-line
graphs V to IV(d), its step from `afterBox` to `pure`. It is meant for the level-`2` counterterm of
the light-by-light vertex. Apart from this part of V, no choice of shares moves anything to or from
the group. -/
theorem routed_IVd (s : Scheme) : routed (lookup roster) s .IVd =
    shapeAmplitude (fun C g => IsSetIVd C g) +
      (alter (Campaign.raw (lookup roster) .V) s.afterBox -
        alter (Campaign.raw (lookup roster) .V) s.pure) := by
  rw [← raw_IVd]
  simp [routed, move]

/-- **A share at any level changes nothing in group IV(d)**, if it exists for all counterterms that
are renormalized on shell through order `e⁴`. -/
theorem isOrderNineShareLimitAt_IVd_iff
    {Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop} {A : ℝ}
    (k : ℕ)
    (hS : ∀ P D, Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
      ∃ s, Share P D s) :
    IsOrderNineShareLimitAt k (fun C g => IsSetIVd C g) Share A ↔
      IsOrderNineLimit (fun C g => IsSetIVd C g) A :=
  shareLimitAt_iff_of_congr k (fun P _ _ => shapeAmplitude_IVd_congr P _ _) hS

end QED.FourLoop

end
