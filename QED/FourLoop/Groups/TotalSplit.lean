/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.GroupLimitThree
public import QED.FourLoop.Roster.RosterComplete
public import QED.FourLoop.Roster.SourceGamma

/-!
# The split of the whole sum of graphs of order nine

`split_II_III_V` covers the graphs with the labels II(a), II(b), II(c), III and V only. Here the
remaining labels are added: for counterterms renormalized on shell through order `e⁶` and `ε > 0`,
the sum of all one-particle-irreducible vertex graphs of order nine is `knownPart` (I(a), I(b)), the
graphs with the labels I(c), I(d) and IV(a-d), and the five groups with their counterterm
insertions, at any shares `s`, `σ`, `a`, `c` (`total_split`). For the two parts of group III the
graphs and the counterterms are those of `GroupIIIPart`.

The identity holds for all shares, so it says nothing about whether particular shares are the right
ones.

The theorem and its proof come from an independent audit of group III.
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

/-- **The sum of all graphs of order nine, split into the groups.** The terms are
* `knownPart`, the groups I(a) and I(b),
* the graphs with the labels I(c), I(d) and IV(a-d) at `D`,
* the left side of `split_II_III_V`, the two parts of group III written as a sum over
  `GroupIIIPart`. -/
theorem total_split {P : Params} {D : Ct} (hp : Regulated P)
    (hd : Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 3)
    (s σ a c : ℝ × ℝ × ℝ) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    Graded.familyVertex { P with ε } (electronFlavors P) D (fun C _ => IsOnePI C) 9 p' p =
      knownPart P D p' p ε + raw (lookup roster) .Ic P D p' p ε +
        raw (lookup roster) .Id P D p' p ε +
      (raw (lookup roster) .IVa P D p' p ε + raw (lookup roster) .IVb P D p' p ε +
        raw (lookup roster) .IVc P D p' p ε + raw (lookup roster) .IVd P D p' p ε) +
      (shapeAmplitude (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g) P
          (D.withLevel 2 (fun _ => a) (D.d₃ 2)) p' p ε +
        shapeAmplitude (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g) P
          (D.withLevel 2 (fun _ => c) (D.d₃ 2)) p' p ε +
        shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P (atOne D s) p' p ε +
        ∑ x : GroupIIIPart, shapeAmplitude x.graphs P (GroupIIIPart.counterterms D s σ x) p' p ε +
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
          (levelTwoRemainder (levelTwoRemainder (lineRemainder D s σ) a) c) p' p ε) := by
  have hl : lower P D :=
    ⟨fun f k hk => hd.1 f k (by omega), fun j h1 h2 => hd.2 j h1 (by omega)⟩
  have h := split_II_III_V hp hl s σ a c p' p hε
  have hu : (Finset.univ : Finset Job) =
      {.Ic, .Id, .IIa, .IIb, .IIc, .III, .IVa, .IVb, .IVc, .IVd, .V, .unassigned} := by decide
  have ht := congrFun (congrFun (congrFun (congrFun (congrFun
    (all_terms (lookup roster)) P) D) p') p) ε
  have h0 := unassigned_zero Ledger.exhaustive
  change total P D p' p ε = _
  rw [GroupIIIPart.sum]
  rw [ht, hu]
  rw [raw_V] at h
  have h' := h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, h0, add_zero]
  simp only [Pi.add_apply]
  change _ = _ + _ + _ + _ + (_ + _ + _ +
    (shapeAmplitude (fun C g => IsSetIII C g) P (ThreeLoop.noLoopRemainder D s) p' p ε +
      shapeAmplitude (fun C g => IsDressedLineInsertion C g) P
        (Shares.withLineShares D s σ) p' p ε) + _)
  rw [h', raw_V]
  abel

end QED.FourLoop

end
