/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopPrune

/-!
# Sector checking with a test on the leaf minima

The search carries only the pruned support. At a leaf the minimum
exponent determines the sector test and the affine exponents. The
pruning invariant is the one in `QED/DimReg/ThreeLoopPrune.lean`.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

/-- Check leafwise predicates without expanding the full polynomial along every path. -/
def d8CheckLeaves (ok : List (Fin N × Fin N) → List ℕ → Bool) :
    SplitTree N → List (List ℕ) → Bool
  | .leaf, Q => (findMin Q).any (ok [])
  | .node i j l r, Q =>
      (i != j) &&
        d8CheckLeaves (fun ps m => ok ((i, j) :: ps) m) l (prune (Q.map (pullStep i j))) &&
        d8CheckLeaves (fun ps m => ok ((j, i) :: ps) m) r (prune (Q.map (pullStep j i)))

private theorem d8CheckLeaves_sound (t : SplitTree N) (P : NPoly) (Q : List (List ℕ))
    (ok : List (Fin N × Fin N) → List ℕ → Bool)
    (hcongr : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) → ok ps u = ok ps v)
    (hI : Inv P Q) (hc : d8CheckLeaves ok t Q = true) :
    t.validB = true ∧ ∀ ps ∈ t.paths,
      leafOk (NPoly.minE (P.pull ps)) (P.pull ps) = true ∧
        ok ps (NPoly.minE (P.pull ps)) = true := by
  induction t generalizing P Q ok with
  | leaf =>
    simp only [d8CheckLeaves] at hc
    cases hf : findMin Q with
    | none => simp [hf] at hc
    | some m =>
      have hm : ok [] m = true := by simpa [hf] using hc
      obtain ⟨hl, he⟩ := leaf_of_findMin hI hf
      refine ⟨rfl, ?_⟩
      intro ps hps
      have hps' : ps = [] := by simpa [SplitTree.paths] using hps
      subst ps
      rw [pull_nil, hcongr [] _ m he]
      exact ⟨hl, hm⟩
  | node i j l r il ir =>
    simp only [d8CheckLeaves, Bool.and_eq_true] at hc
    obtain ⟨⟨hij, hl⟩, hr⟩ := hc
    obtain ⟨vl, hsL⟩ := il _ _ _ (fun ps u v h => hcongr ((i, j) :: ps) u v h)
      (inv_pull hI i j) hl
    obtain ⟨vr, hsR⟩ := ir _ _ _ (fun ps u v h => hcongr ((j, i) :: ps) u v h)
      (inv_pull hI j i) hr
    refine ⟨by simp [SplitTree.validB, hij, vl, vr], fun ps hps => ?_⟩
    simp only [SplitTree.paths, List.mem_append, List.mem_map] at hps
    rcases hps with ⟨qs, hqs, rfl⟩ | ⟨qs, hqs, rfl⟩
    · rw [pull_cons]; exact hsL qs hqs
    · rw [pull_cons]; exact hsR qs hqs

/-- A successful leaf test certifies the decomposition and each predicate. -/
theorem d8_sector_of_checkLeaves {t : SplitTree N} {P : NPoly}
    {ok : List (Fin N × Fin N) → List ℕ → Bool}
    (hcongr : ∀ ps u v, (∀ k, u.getD k 0 = v.getD k 0) → ok ps u = ok ps v)
    (hP : ∀ s ∈ P, s.2 ≠ 0)
    (hc : d8CheckLeaves ok t (prune (P.map Prod.fst)) = true) :
    (⟨t, [P]⟩ : SDCert N).check = true ∧
      ∀ ps ∈ t.paths, ok ps (NPoly.minE (P.pull ps)) = true := by
  obtain ⟨hv, hs⟩ := d8CheckLeaves_sound t P _ ok hcongr (inv_root hP) hc
  refine ⟨?_, fun ps hp => (hs ps hp).2⟩
  simp only [SDCert.check, hv, Bool.true_and, List.all_eq_true, List.mem_singleton, forall_eq]
  exact fun ps hp => (hs ps hp).1

end QED.DimReg.ThreeLoop
