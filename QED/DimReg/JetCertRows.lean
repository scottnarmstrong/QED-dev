/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.DimReg.F3cJetSym

/-!
# Split checks for the values of a jet family

The checks of `QED.DimReg.JetCert` in pieces, for the families with many terms: one check for each
integration-by-parts relation (`jetIbpRow`) and for each list of seed blocks (`seedsOff`). Further
`certVal_symHoldsAt` for a list of relabelling symmetries, and `certVal_labels` for the sum over
the labels of a density.
-/

@[expose] public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-- The check of the relation `(i, j)`. -/
def jetIbpRow (F : Family) (L : ℕ) (P : ZPoly) (i j : ℕ) : Bool :=
  termsEq (F.template i j) ((jetTerms F i j).map jetTerm) &&
    ZPoly.isZeroB ((jetTerms F i j).flatMap fun t => t.zpoly 2 L P)

theorem jetIbpOk_of_rows {F : Family} {L : ℕ} {P : ZPoly}
    (h : ∀ i < F.nLoop, ∀ j < F.nMom, jetIbpRow F L P i j = true) :
    ∀ i < F.nLoop, jetIbpOk F L P i = true := fun i hi =>
  List.all_eq_true.2 fun j hj => h i hi j (List.mem_range.1 hj)

/-- The check that all seeds of the blocks `bs` are nonpositive at the positions `off`. -/
noncomputable def seedsOff (K B o : ℕ) (off : List ℕ) (bs : List GBlock) : Bool :=
  (seedList bs).all fun s => offOk K B o off s.2.2

theorem seedsOff_append (B o : ℕ) (off : List ℕ) (a b : List GBlock) :
    seedsOff K B o off (a ++ b) = (seedsOff K B o off a && seedsOff K B o off b) := by
  simp only [seedsOff, seedList, List.flatMap_append, List.all_append]

namespace JetFamily

/-- **A checked relabelling is a symmetry of the values in the Minkowski sign.** -/
theorem certVal_eq_of_check (A : JetFamily N K) {P : ZPoly} (hP : A.P = jetPoly K P) {G : NPoly}
    (hG : A.F.S.G = G) {g : List ℕ} (hg : (List.ofFn fun i => (A.g i : ℕ)) = g) {n n' : List ℤ}
    {a a' : Fin K} {r : ℕ} {τ : List ℕ} {B : List (ℕ × List ℤ)}
    (h : symOk N K g P G n n' a a' r τ B = true) {d : ℂ} (hd : Irr d) :
    A.certVal (toVec K n') d = A.certVal (toVec K n) d := by
  have hs : ∑ b, toVec K n b = ∑ b, toVec K n' b := by
    simp only [symOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  rw [certVal, certVal, A.jetVal_eq_of_check hP hG hg h hd, hs]

/-- The relabelling symmetries of a certificate, from the pairs of labels `T`. -/
theorem certVal_symHoldsAt {F : Family} (A : JetFamily N F.nProp)
    {S : List (List ℕ × List ℤ × Poly)} {T : List (List ℤ × List ℤ)}
    (hT : S.map (fun e => (e.2.1, permLabel e.1 e.2.1)) = T) {d : ℂ}
    (h : ∀ p ∈ T, A.certVal (toVec F.nProp p.2) d = A.certVal (toVec F.nProp p.1) d) :
    ∀ e ∈ S, F.SymHoldsAt A.certVal d e.1 e.2.1 := fun e he =>
  h (e.2.1, permLabel e.1 e.2.1)
    (hT ▸ List.mem_map_of_mem (f := fun e => (e.2.1, permLabel e.1 e.2.1)) he)

/-- **The labels of a density** with the sign `(-1)^Σn` sum to the values in that sign. -/
theorem certVal_labels (A : JetFamily N K) (L : LinComb)
    (hL : (L.all fun t => decide (∑ b, toVec K t.1 b = t.1.sum)) = true) (d : ℂ) :
    (L.map fun t => Poly.eval d t.2 * ((if t.1.sum % 2 = 0 then 1 else -1 : ℤ) : ℂ) *
      A.jetVal (toVec K t.1) d).sum =
      (L.map fun t => Poly.eval d t.2 * A.certVal (toVec K t.1) d).sum := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [certVal, of_decide_eq_true (List.all_eq_true.1 hL t ht), mul_assoc]
  congr 2
  split_ifs with h
  · rw [(Int.even_iff.2 h).neg_one_zpow, Int.cast_one]
  · rw [(Int.not_even_iff_odd.1 (mt Int.even_iff.1 h)).neg_one_zpow, Int.cast_neg, Int.cast_one]

end JetFamily

end QED.DimReg.F3cJet
