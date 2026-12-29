/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermListSets
public import QED.FourLoop.GroupV.TermListTests
public import QED.FourLoop.GroupV.SectorHost

/-!
# The hosts and the terms of a set on them

The 17 hosts have four photon lines and seven electron lines; `hostPhotons` are the photons over the
electron lines. A list of terms on the hosts stands for a set of diagrams (`RepresentsSet`) if it
passes two finite tests. Then the set is given by a table of integrals on the hosts
(`RepresentsSet.exists_table`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open QED.DimReg.GaussCert (Sec Scal Prob)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- **The photons over the electron lines of the 17 hosts.** -/
def hostPhotons : Fin 17 → Fin 7 → Finset Photon := ![
  ![{0}, {0, 1}, {1}, {1, 2}, {2}, {2, 3}, {3}],
  ![{0}, {0, 1}, {1}, {1, 2}, {1, 2, 3}, {2, 3}, {3}],
  ![{0}, {0, 1}, {1}, {1, 2}, {1, 2, 3}, {2, 3}, {2}],
  ![{0}, {0, 1}, {1}, {1, 2}, {1, 2, 3}, {1, 3}, {3}],
  ![{0}, {0, 1}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {2, 3}, {3}],
  ![{0}, {0, 1}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {2, 3}, {2}],
  ![{0}, {0, 1}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {1, 3}, {3}],
  ![{0}, {0, 1}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {1, 3}, {1}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {2, 3}, {3}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {2, 3}, {2}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {1, 3}, {3}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {1, 2}, {2}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {1, 3}, {1}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {1, 2, 3}, {1, 2}, {1}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 2}, {0, 2, 3}, {2, 3}, {2}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 2, 3}, {2, 3}, {2}],
  ![{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 3}, {1, 3}, {1}]]

/-- An order of the electron lines in which each photon is active for a single interval. -/
def hostLineOrder : Fin 17 → Fin 7 → ℕ := ![
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6]]

/-- The photons over the lines as binary numbers: photon `i` is the digit `i`. -/
def hostPhotonBits : Fin 17 → List ℕ := ![
  [1, 3, 2, 6, 4, 12, 8],
  [1, 3, 2, 6, 14, 12, 8],
  [1, 3, 2, 6, 14, 12, 4],
  [1, 3, 2, 6, 14, 10, 8],
  [1, 3, 7, 6, 14, 12, 8],
  [1, 3, 7, 6, 14, 12, 4],
  [1, 3, 7, 6, 14, 10, 8],
  [1, 3, 7, 6, 14, 10, 2],
  [1, 3, 7, 15, 14, 12, 8],
  [1, 3, 7, 15, 14, 12, 4],
  [1, 3, 7, 15, 14, 10, 8],
  [1, 3, 7, 15, 14, 6, 4],
  [1, 3, 7, 15, 14, 10, 2],
  [1, 3, 7, 15, 14, 6, 2],
  [1, 3, 7, 5, 13, 12, 4],
  [1, 3, 7, 15, 13, 12, 4],
  [1, 3, 7, 15, 11, 10, 2]]

/-- The binary numbers are the sets of the hosts. -/
theorem hostPhotonBits_spec : ∀ k, ∀ m ∈ hostPhotonBits k,
    m ≠ 0 ∧ ∃ j, hostPhotons k j = Finset.univ.filter fun i : Photon => m.testBit i.val :=
        by decide +kernel

/-- Different lines of a host have different photons, no line is without photons, and in the order
`hostLineOrder` each photon is active for a single interval. -/
theorem hostPhotons_spec : ∀ k, Function.Injective (hostPhotons k) ∧ (∀ j,
    (hostPhotons k j).Nonempty) ∧ Function.Injective (hostLineOrder k) ∧
    ∀ i j l, hostLineOrder k i ≤ hostLineOrder k j → hostLineOrder k j ≤ hostLineOrder k l →
        hostPhotons k i ∩ hostPhotons k l ⊆ hostPhotons k j := by decide +kernel

/-- The value of a single label. -/
theorem labelValue_labelMonomial {q M : ℕ} (E : QED.DimReg.GaussForm 4 (4 + q + M)) (d : ℝ) (n :
    Fin (4 + q + M) → ℤ) :
    labelValue E d (labelMonomial n) = E.val (Fin.castAddEmb M) d (-1) n := by
  simp [labelValue, labelMonomial]

/-- The label of a stored sector: only the type of the exponents changes. -/
theorem val_sectorForm {q M : ℕ} (S : Sec) (hN : S.N = 4 + q) (hM : S.M = M) (d s t : ℝ) (n :
    Fin (4 + q + M) → ℤ) :
    (sectorForm q M S t).val (Fin.castAddEmb M) d s n =
      (S.form 4 t).val S.lines d s fun i => n (Fin.cast (by rw [hN, hM]) i) := by
  obtain ⟨N, M', l⟩ := S
  simp only at hN hM
  subst hN hM
  rfl

/-- **The value of a label of the table is the stored one**, at a point `t` on the mass shell. -/
theorem labelValue_eq_val {q M : ℕ} (s₀ s₁ : ℤ) (secs : List Sec) (k : ℕ) (d t : ℝ) (n : Fin (4 +
    q + M) → ℤ)
    (hN : ((Prob.mk 4 s₀ s₁ secs).sec k).N = 4 + q) (hM : ((Prob.mk 4 s₀ s₁ secs).sec k).M = M)
    (ht : (Prob.mk 4 s₀ s₁ secs).sq t = -1) :
    labelValue (sectorForm q M ((Prob.mk 4 s₀ s₁ secs).sec k) t) d (labelMonomial n) =
      (Prob.mk 4 s₀ s₁ secs).val d t k fun i => n (Fin.cast (by rw [hN, hM]) i) := by
  rw [labelValue_labelMonomial, val_sectorForm _ hN hM, Prob.val, ht]

/-- **The list `C` of terms on the hosts stands for the set `s`.** -/
structure RepresentsSet (s : SetIndex) (C : List (Fin 17 × ReadingTerm)) : Prop where
  expands : IsExpansion wickWords s (C.map Prod.snd)
  good : ∀ κ ∈ C, κ.2.FitsHost (hostPhotons κ.1) ∧ κ.2.2.countP ReadingFactor.isPauli = 1

/-- A list that passes the two finite tests stands for the set. -/
theorem RepresentsSet.of_tests {s : SetIndex} {C : List (Fin 17 × ReadingTerm)} {g :
    List (ℕ × List Photon × List Bool)}
    (hm : mergesB (integerTerms s) (C.map Prod.snd) g = true)
    (hg : (C.all fun κ => fitsHostB (hostPhotonBits κ.1) κ.2) = true) : RepresentsSet s C where
  expands := IsExpansion.of_merges s _ _ _ (merges_of_mergesB _ _ _ hm) (isProper_of_mem_termsOfSet
      s)
    (isExpansion_termsOfSet wickWords s)
  good κ hκ :=
      fitsHost_of_fitsHostB (hostPhotons κ.1) (hostPhotonBits κ.1) κ.2 (hostPhotonBits_spec κ.1)
    (List.all_eq_true.mp hg κ hκ)

/-- **A set as a table of integrals.** If the list `C` of terms on the hosts stands for the set `s`,
then there is a table of integrals that agrees with the words of the set, and its sum is given by
every combination `S` of labels that passes the finite test `IsStoredSum`. -/
theorem RepresentsSet.exists_table {s : SetIndex} {C : List (Fin 17 × ReadingTerm)} (hC :
    RepresentsSet s C)
    (secs : Fin 17 → Sec) (t : ℝ)
    (D : Fin 17 → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ)
    (h : ∀ k, IsWordSector 7 3 (secs k) (hostPhotons k) (hostLineOrder k))
    (hD : ∀ k, IsDotTable (sectorForm 7 3 (secs k) t) (D k)) :
    ∃ P : ValueTable, P.Agrees wickWords s ∧ ∀ S, IsStoredSum hostPhotons D C S → ∀ d : ℝ,
      P.sum d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
        ∑ k, labelValue (sectorForm 7 3 (secs k) t) d (S k d) := by
  have F k := hasLines_sectorForm 7 3 (secs k) (hostPhotons k) (hostLineOrder k) (h k) t
  exact ⟨termTable F D C, agrees_termTable F D hD s C (fun κ hκ => (hC.good κ hκ).1) hC.expands,
    fun S hS => sum_termTable_of_isStoredSum F D C S hC.good hS⟩

end

end QED.FourLoop.GroupV.Word

end
