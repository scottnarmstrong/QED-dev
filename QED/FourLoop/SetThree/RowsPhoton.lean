/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsEntry
public import QED.FourLoop.SetThree.RowsExchange
public import QED.FourLoop.Shares.ReadingsWeak

/-!
# The renormalized photon on one line of an open-line graph

The integrand of a row of the tables is integrable in the energy-first sense at every `ε > 0`
(`Placed.regular`, `VertexPlaced.regular`, `SelfPlaced.regular`). So the electron bubble and the two
pairings of the photon counterterm on the photon `k` add up to the graph with `renormalizedPhoton`
in place of the propagator of this photon (`sum_term`). The electron counterterms `E` of the graph
may differ from the renormalized counterterms `D` of the photon; both have the same photon
counterterm of level `0`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends Id Duo)
open QED.ChainPilot.KS (Physical)
open QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.ChainProof.SetANest QED.PowerCounting QED.TwoLoop.ClassLimit
open QED.FourLoop.Ring (insertedPhoton renormalizedPhoton dressed sum_insertion)
open Complex

namespace QED.FourLoop.Rows

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {P : Params} {D E : Ct}

theorem Levelled.regular {C : Contraction 1 1 κ} {H : Host} {X : Data C H} {gr : Graded.Grading κ}
    {lev : Fin (H.m + 1) → ℕ} (h : Levelled X gr lev) (hw : Wired H) (hc : Conserved X)
    (hi : Invertible X) (hC : IsOnePI C) (hg : gradedOrder κ gr ≤ 9) (hp : Regulated P)
    (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable H.l (rawAt P E H (fun i => down P E (lev i)) p' p t) := by
  classical
  have hr := regularity P (flavors P) E gr (fun _ => p) (fun _ => p' - p) (fun _ => t.1)
    (fun _ => t.2.1) (fun _ => t.2.2) (fun _ => p') (.of_one hC (by decide))
    (Shares.Weak.ninth_of hE hC (by decide) hg) (moments hp.ha hp.hb) hε
  have hj := jointEnergyFirstIntegrable_of_routing P (flavors P) E C gr h.valid.loops
    (h.valid.mom p' p) (h.valid.conserved hc p' p) (matrix X) hi.unit (offset X p' p)
    (h.valid.map p' p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)
    (jointEnergyFirstIntegrable_const_mul _ hr)
  have hs := jointEnergyFirstIntegrable_const_mul (fermionSign C : ℂ) hj
  rwa [funext (h.integrand P E p' p · t hw)] at hs

theorem Line.Levelled.regular {C : Contraction 1 0 κ} {H : Host} {X : Shares.Line.Data C H}
    {gr : Graded.Grading κ} {lev : Fin (H.m + 1) → ℕ} (h : Line.Levelled X gr lev) (hw : Wired H)
    (hc : Shares.Line.Conserved X) (hi : Shares.Line.Invertible X) (hC : IsOnePI C)
    (hg : gradedOrder κ gr ≤ 9) (hp : Regulated P) (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε)
    (p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable H.l (rawAt P E H (fun i => down P E (lev i)) p p t) := by
  classical
  have hr := regularity P (flavors P) E gr ![p] ![] (fun _ => t.1)
    (fun _ => t.2.1) ![] ![p] (.of_one hC (by decide))
    (Shares.Weak.ninth_of hE hC (by decide) hg) (moments hp.ha hp.hb) hε
  have hj := jointEnergyFirstIntegrable_of_routing P (flavors P) E C gr h.valid.loops
    (h.valid.mom p p) (h.valid.conserved hc p) (Shares.Line.matrix X) hi.unit
    (Shares.Line.offset X p p) (h.valid.map p p) (fun _ => t.1) (fun _ => t.2.1) ![]
    (jointEnergyFirstIntegrable_const_mul _ hr)
  have hs := jointEnergyFirstIntegrable_const_mul (fermionSign C : ℂ) hj
  rwa [funext (h.integrand P E p · t hw)] at hs

/-- The integrand of the graph `x` with the insertion `a` on the photon `k` is integrable. -/
def Regular (P : Params) (E : Ct) (p' p : Momentum) (t : Ends) (x : LineGraph) (k : Fin x.c)
    (a : Fin 3) : Prop :=
  jointEnergyFirstIntegrable (x.host k (Mixed.first a)).l
    (rawAt P E (x.host k (Mixed.first a)) (fun i => down P E (x.step i).level) p' p t)

theorem Placed.regular {e : Entry N} {x : LineGraph} {k : Fin x.c} {a : Fin 3} (h : Placed e x k a)
    (hp : Regulated P) (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε) (p' p : Momentum) (t : Ends) :
    Regular P E p' p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.regular hw hc hi e.irreducible e.degree.le hp hE hε p' p t

theorem VertexPlaced.regular {e : Source.Entry 1 1 7 N} {x : LineGraph} {k : Fin x.c} {a : Fin 3}
    (h : VertexPlaced e x k a) (hp : Regulated P) (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε)
    (p' p : Momentum) (t : Ends) : Regular P E p' p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.regular hw hc hi e.irreducible (e.degree.le.trans (by decide)) hp hE hε p' p t

theorem SelfPlaced.regular {e : Source.Entry 1 0 6 N} {x : LineGraph} {k : Fin x.c} {a : Fin 3}
    (h : SelfPlaced e x k a) (hp : Regulated P) (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε)
    (p : Momentum) (t : Ends) : Regular P E p p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.regular hw hc hi e.irreducible (e.degree.le.trans (by decide)) hp hE hε p t

/-- The insertions see only the photon counterterm of level `0`. -/
theorem insertedPhoton_congr (h : E.d₃ 0 = D.d₃ 0) (a : Fin 3) :
    insertedPhoton P E (Mixed.first a) = insertedPhoton P D (Mixed.first a) := by
  have e (k : Momentum) (c : Duo) :
      Mixed.input P E k (Mixed.first a) c = Mixed.input P D k (Mixed.first a) c := by
    fin_cases a
    · exact (Mixed.input_bubble P E k c).trans (Mixed.input_bubble P D k c).symm
    · refine (Mixed.input_tree P E k 0 0 c).trans (Eq.trans ?_ (Mixed.input_tree P D k 0 0 c).symm)
      rw [Mixed.ctTerm, Mixed.ctTerm, h]
    · refine (Mixed.input_tree P E k 0 1 c).trans (Eq.trans ?_ (Mixed.input_tree P D k 0 1 c).symm)
      rw [Mixed.ctTerm, Mixed.ctTerm, h]
  unfold insertedPhoton
  simp only [e]

variable (p' p : Momentum) (t : Ends) (x : LineGraph) (k : Fin x.c)

/-- A photon counterterm has no loop momentum. -/
theorem raw_tree (w : Fin 2) :
    rawAt P E (x.host k (.tree 0 w)) (fun i => down P E (x.step i).level) p' p t =
      fun ℓ : Fin x.c → Momentum => x.integrand P E
        (x.onPhoton P k (insertedPhoton P E (.tree 0 w))) p' p t.2.2 ℓ t.1 t.2.1 := by
  funext ℓ
  refine (x.rawAt_host P E p' p k (.tree 0 w) t ℓ).trans ?_
  unfold insertedPhoton
  simp only [Mixed.input_tree, Mixed.tree_eq]
  rfl

/-- One insertion, integrated over its loop momentum. -/
theorem term_inserted (hp : Regulated P) (hε : 0 < P.ε) (h₀ : (x.step 0).port ≠ none) (a : Fin 3)
    (hF : Regular P E p' p t x k a) :
    jointEnergyFirstIntegrable x.c (fun ℓ => x.integrand P E
        (x.onPhoton P k (insertedPhoton P E (Mixed.first a))) p' p t.2.2 ℓ t.1 t.2.1) ∧
      term P E p' p t x k a =
        x.value P E (x.onPhoton P k (insertedPhoton P E (Mixed.first a))) p' p t := by
  have tree (w : Fin 2) (hF : jointEnergyFirstIntegrable x.c
      (rawAt P E (x.host k (.tree 0 w)) (fun i => down P E (x.step i).level) p' p t)) :
      jointEnergyFirstIntegrable x.c (fun ℓ => x.integrand P E
        (x.onPhoton P k (insertedPhoton P E (.tree 0 w))) p' p t.2.2 ℓ t.1 t.2.1) ∧
      jointEnergyFirstIntegral x.c
          (rawAt P E (x.host k (.tree 0 w)) (fun i => down P E (x.step i).level) p' p t) =
        x.value P E (x.onPhoton P k (insertedPhoton P E (.tree 0 w))) p' p t := by
    rw [raw_tree] at hF ⊢
    exact ⟨hF, rfl⟩
  fin_cases a
  · exact x.exchange p' p k t hp hε h₀ hF
  · exact tree 0 hF
  · exact tree 1 hF

/-- **The three insertions on the photon `k`** replace its propagator by `renormalizedPhoton`, and
the integrand of the result is integrable in the energy-first sense. -/
theorem sum_term (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (h₃ : E.d₃ 0 = D.d₃ 0) (h₀ : (x.step 0).port ≠ none) (hF : ∀ a, Regular P E p' p t x k a) :
    jointEnergyFirstIntegrable x.c (fun ℓ => x.integrand P E
        (x.onPhoton P k (renormalizedPhoton P D)) p' p t.2.2 ℓ t.1 t.2.1) ∧
      ∑ a, term P E p' p t x k a =
        x.value P E (x.onPhoton P k (renormalizedPhoton P D)) p' p t := by
  have hs (ℓ : Fin x.c → Momentum) : ∑ a, x.integrand P E
      (x.onPhoton P k (insertedPhoton P E (Mixed.first a))) p' p t.2.2 ℓ t.1 t.2.1 =
      x.integrand P E (x.onPhoton P k (renormalizedPhoton P D)) p' p t.2.2 ℓ t.1 t.2.1 := by
    rw [x.integrand_sum]
    refine congrArg (fun G => x.integrand P E (x.onPhoton P k G) p' p t.2.2 ℓ t.1 t.2.1) ?_
    funext q a b
    simp only [insertedPhoton_congr h₃]
    exact sum_insertion h hd he h1 q a b
  have hi (a : Fin 3) := term_inserted p' p t x k h.toRegulated he h₀ a (hF a)
  constructor
  · rw [← funext hs]
    simpa only [one_mul] using QED.GradedProof.SE2.jointEnergyFirstIntegrable_sum Finset.univ
      (fun _ => 1) _ fun a _ => (hi a).1
  · simp only [(hi _).2, LineGraph.value]
    rw [← QED.GradedProof.X1C.jointEnergyFirstIntegral_finsetSum _ _ fun a _ => (hi a).1]
    exact congrArg _ (funext hs)

end QED.FourLoop.Rows

end
