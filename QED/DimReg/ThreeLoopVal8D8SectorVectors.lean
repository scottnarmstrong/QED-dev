/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopCut

/-!
# An incremental check for leaf exponents

Carry the linear combinations of exponents that occur on the physical
line. As in `QED/DimReg/ThreeLoopCut.lean`, pruning preserves the leaf
minimum and avoids pulling the full polynomial along every path.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

private theorem d8PullExp_congr (ps : List (Fin N × Fin N)) {a b : List ℕ}
    (h : ∀ k, a.getD k 0 = b.getD k 0) (k : ℕ) :
    (pullExp ps a).getD k 0 = (pullExp ps b).getD k 0 := by
  induction ps generalizing a b with
  | nil => exact h k
  | cons p ps ih =>
    apply ih
    intro j
    simp only [getD_pullStep, h]

private theorem d8PullExp_add (ps : List (Fin N × Fin N)) (a b : List ℕ) (k : ℕ) :
    (pullExp ps (addExp a b)).getD k 0 = (pullExp ps a).getD k 0 + (pullExp ps b).getD k 0 := by
  induction ps generalizing a b with
  | nil => exact getD_addExp a b k
  | cons p ps ih =>
    simp only [pullExp]
    rw [← ih]
    apply d8PullExp_congr
    intro j
    simp only [getD_pullStep, getD_addExp]
    split_ifs <;> omega

private theorem d8PullExp_unit_cons (p : Fin N × Fin N) (ps : List (Fin N × Fin N))
    (i k : Fin N) :
    (pullExp (p :: ps) (unitExp i)).getD k 0 =
      (pullExp ps (unitExp i)).getD k 0 +
        if i = p.1 then (pullExp ps (unitExp p.2)).getD k 0 else 0 := by
  change (pullExp ps (pullStep p.1 p.2 (unitExp i))).getD k 0 = _
  by_cases hi : i = p.1
  · subst i
    simp only [↓reduceIte]
    rw [← d8PullExp_add]
    apply d8PullExp_congr
    intro j
    simp only [getD_pullStep, getD_addExp, unitExp, getD_addAt, List.getD_nil, zero_add,
      ↓reduceIte]
  · simp only [hi, ↓reduceIte, add_zero]
    apply d8PullExp_congr
    intro j
    have H : (p.1 : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
    simp only [getD_pullStep, unitExp, getD_addAt, List.getD_nil, H, ↓reduceIte, add_zero]
    split_ifs <;> rfl

/-- The sum of the pulled coordinate exponents differs from the Jacobian exponent by one. -/
theorem d8_sum_pullZ (ps : List (Fin N × Fin N)) (k : Fin N) :
    (∑ i : Fin N, pullZ ps k i) = (jacExp ps).getD k 0 + 1 := by
  induction ps with
  | nil =>
    simp only [pullZ, pullExp, jacExp, List.getD_nil, Nat.cast_zero, zero_add]
    simp only [unitExp, getD_addAt, List.getD_nil, zero_add, Fin.val_inj, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | cons p ps ih =>
    simp only [pullZ] at ih
    simp only [pullZ, d8PullExp_unit_cons, Nat.cast_add, Finset.sum_add_distrib,
      jacExp, getD_addExp, ih]
    simp only [Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Apply a predicate to the carried vectors and the minimal exponent of every leaf. -/
def d8CheckLeafVectors (ok : List (List ℕ) → List ℕ → Bool) :
    SplitTree N → List (List ℕ) → List (List ℕ) → Bool
  | .leaf, Q, V => (findMin Q).any (ok V)
  | .node i j l r, Q, V =>
      (i != j) &&
        d8CheckLeafVectors ok l (prune (Q.map (pullStep i j))) (V.map (pullStep i j)) &&
        d8CheckLeafVectors ok r (prune (Q.map (pullStep j i))) (V.map (pullStep j i))

private theorem d8CheckLeafVectors_sound
    (ok : List (List ℕ) → List ℕ → Bool)
    (hcongr : ∀ V u v, (∀ k, u.getD k 0 = v.getD k 0) → ok V u = ok V v)
    (t : SplitTree N) (P : NPoly) (Q V : List (List ℕ))
    (hI : Inv P Q) (hc : d8CheckLeafVectors ok t Q V = true) :
    t.validB = true ∧ ∀ ps ∈ t.paths,
      leafOk (NPoly.minE (P.pull ps)) (P.pull ps) = true ∧
        ok (V.map (pullExp ps)) (NPoly.minE (P.pull ps)) = true := by
  induction t generalizing P Q V with
  | leaf =>
    simp only [d8CheckLeafVectors] at hc
    cases hf : findMin Q with
    | none => simp [hf] at hc
    | some m =>
      have hm : ok V m = true := by simpa [hf] using hc
      obtain ⟨hl, he⟩ := leaf_of_findMin hI hf
      refine ⟨rfl, ?_⟩
      intro ps hps
      have hps' : ps = [] := by simpa [SplitTree.paths] using hps
      subst ps
      rw [pull_nil, hcongr _ _ m he]
      exact ⟨hl, by simpa [pullExp] using hm⟩
  | node i j l r il ir =>
    simp only [d8CheckLeafVectors, Bool.and_eq_true] at hc
    obtain ⟨⟨hij, hl⟩, hr⟩ := hc
    obtain ⟨vl, hsL⟩ := il _ _ _ (inv_pull hI i j) hl
    obtain ⟨vr, hsR⟩ := ir _ _ _ (inv_pull hI j i) hr
    refine ⟨by simp [SplitTree.validB, hij, vl, vr], fun ps hps => ?_⟩
    simp only [SplitTree.paths, List.mem_append, List.mem_map] at hps
    rcases hps with ⟨qs, hqs, rfl⟩ | ⟨qs, hqs, rfl⟩
    · rw [pull_cons, map_pullExp_cons]; exact hsL qs hqs
    · rw [pull_cons, map_pullExp_cons]; exact hsR qs hqs

/-- A successful vector test certifies the decomposition and the leaf predicates. -/
theorem d8_sector_of_checkLeafVectors {t : SplitTree N} {P : NPoly} {V : List (List ℕ)}
    {ok : List (List ℕ) → List ℕ → Bool}
    (hcongr : ∀ V u v, (∀ k, u.getD k 0 = v.getD k 0) → ok V u = ok V v)
    (hP : ∀ s ∈ P, s.2 ≠ 0)
    (hc : d8CheckLeafVectors ok t (prune (P.map Prod.fst)) V = true) :
    (⟨t, [P]⟩ : SDCert N).check = true ∧
      ∀ ps ∈ t.paths, ok (V.map (pullExp ps)) (NPoly.minE (P.pull ps)) = true := by
  obtain ⟨hv, hs⟩ := d8CheckLeafVectors_sound ok hcongr t P _ _ (inv_root hP) hc
  refine ⟨?_, fun ps hp => (hs ps hp).2⟩
  simp only [SDCert.check, hv, Bool.true_and, List.all_eq_true, List.mem_singleton, forall_eq]
  exact fun ps hp => (hs ps hp).1

end QED.DimReg.ThreeLoop
