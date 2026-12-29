/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ReadingTerms
public import QED.FourLoop.GroupV.WordLines
public import QED.FourLoop.GroupV.ValueTable
import Mathlib.Data.List.Sections

/-!
# The table of integrals of a set

A list of terms, each on a host whose lines are the lines of its words, gives a table of integrals
(`termTable`): one entry for each choice of the names of the photons, of a term, and of a word from
each of its factors.

* `agrees_termTable`: if the terms expand the reading of a set, then the table has the density of
  the set as its integrand.
* `sum_termTable_of_isStoredSum`: its sum is the value of a combination of labels of the hosts,
  which is found by a finite computation of traces.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open scoped Classical
open QED.DimReg.DilVal
open QED.FourLoop.ProperTime (dimBand)

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The table with the entries of a list. -/
def ValueTable.ofList (l : List (HostProduct × (ℝ → ℂ))) : ValueTable where
  n := l.length
  term i := (l.get i).1
  coeff i := (l.get i).2

/-- The choices of one word from each factor. -/
def ReadingTerm.wordChoices (κ : ReadingTerm) : List (List WeightedWord) :=
    (κ.2.map ReadingFactor.words).sections

/-- The product of the factors in front of the readings. -/
def ReadingTerm.unit (d : ℝ) (κ : ReadingTerm) : ℝ := (κ.2.map (ReadingFactor.unit d)).prod

/-- The words of a choice. -/
def chosenWords (r : List WeightedWord) : Fin r.length → List (Point 4) := fun a => (r.get a).2.2

/-- **The conditions for a term on a host**: finitely many tests. -/
structure ReadingTerm.FitsHost {q : ℕ} (mask : Fin q → Finset Photon) (κ : ReadingTerm) : Prop where
  fine : ∀ x ∈ κ.2, x.IsProper
  once : ∀ i : Photon, (κ.2.map fun x => if i ∈ x.word then 1 else 0).sum = 1
  fits : ∀ x ∈ κ.2, ∀ u ∈ x.words, LinesIn mask u.2.2

section ValueTable

variable {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)} {mask : Fin n → Fin q →
    Finset Photon} (F : ∀ k, HasLines (E k) (mask k))
  (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)

/-- A choice of words on the host `k`, for the names `π` of the photons. -/
def choiceProduct (k : Fin n) (r : List WeightedWord) (π : Equiv.Perm Photon) : HostProduct where
  n := 1
  base _ := (F k).host (lineLoad (mask k) (chosenWords r))
  poly _ d := ∏ a, readingPoly (D k) (chosenWords r a) (r.get a).2.1 d
  names := (Equiv.uniqueSigma fun _ : Fin 1 => Fin 4).trans π

/-- The coefficient of a choice of words. -/
def choiceCoeff (κ : ReadingTerm) (r : List WeightedWord) (d : ℝ) : ℂ :=
  ((normFactor d * (κ.1 * κ.unit d) * (r.map fun x => (x.1 : ℝ) * (-1) ^ lineCount x.2.2).prod :
      ℝ) : ℂ)

/-- **The table of a list of terms on hosts.** -/
def termTable (C : List (Fin n × ReadingTerm)) : ValueTable :=
  ValueTable.ofList ((Finset.univ : Finset (Equiv.Perm Photon)).toList.flatMap fun π =>
      C.flatMap fun κ => κ.2.wordChoices.map fun r =>
    (choiceProduct F D κ.1 r π, choiceCoeff κ.2 r))

end ValueTable

/-- Combinations of labels: Laurent polynomials in the variables of the host; the label `n` is the
monomial with exponents `n`. -/
abbrev LabelSum (K : ℕ) := AddMonoidAlgebra ℝ (Fin K → ℤ)

/-- The label `n`. A line is its own label, a variable in a numerator is the inverse. -/
def labelMonomial {K : ℕ} (n : Fin K → ℤ) : LabelSum K := AddMonoidAlgebra.single n 1

/-- A numerator as a combination of labels. -/
def numeratorLabels {K : ℕ} (P : MvPolynomial (Fin K) ℝ) : LabelSum K :=
    MvPolynomial.aeval (fun b => labelMonomial (-Pi.single b 1)) P

section LabelSum

variable {q M : ℕ} (mask : Fin q → Finset Photon) (D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q +
    M)) ℝ)

/-- The lines of one word: its photons and its electron lines. -/
def wordPowers (M : ℕ) (v : List (Point 4)) : Fin (4 + q + M) → ℤ :=
  Fin.addCases (Fin.addCases (fun i => if Point.photon i ∈ v then 1 else 0)
    fun j => (((Finset.range (lineCount v)).filter fun e => photonsOver v e = mask j).card :
        ℤ)) fun _ => 0

/-- One word of a factor as a combination of labels. -/
def wordLabels (d : ℝ) (x : WeightedWord) : LabelSum (4 + q + M) :=
  ((x.1 : ℝ) * (-1) ^ lineCount x.2.2) • (labelMonomial (wordPowers mask M x.2.2) *
      numeratorLabels (readingPoly D x.2.2 x.2.1 d))

/-- **A factor as a combination of labels**, without `ReadingFactor.unit`: one Laurent polynomial
for all places of the unit points and of
the transfer point. -/
def factorLabels (d : ℝ) (x : ReadingFactor) : LabelSum (4 + q + M) :=
    (x.words.map (wordLabels mask D d)).sum

/-- A term: the product of its factors, with `1/4` for each factor that is not a Pauli vertex. -/
def termLabels (d : ℝ) (κ : ReadingTerm) : LabelSum (4 + q + M) :=
  ((κ.1 * (κ.2.map ReadingFactor.ratUnit).prod : ℚ) : ℝ) • (κ.2.map (factorLabels mask D d)).prod

/-- The value of a combination of labels. -/
def labelValue (E : GaussForm 4 (4 + q + M)) (d : ℝ) (x : LabelSum (4 + q + M)) : ℂ :=
  x.coeff.sum fun n c => (c : ℂ) * E.val (Fin.castAddEmb M) d (-1) n

end LabelSum

/-- **The finite test of the traces**: on each host the terms add up to the stored combination `S k
d` of labels, for every real `d`. -/
def IsStoredSum {n q M : ℕ} (mask : Fin n → Fin q → Finset Photon) (D : Fin n → Fin 5 → Fin 5 →
    MvPolynomial (Fin (4 + q + M)) ℝ)
    (C : List (Fin n × ReadingTerm)) (S : Fin n → ℝ → LabelSum (4 + q + M)) : Prop :=
  ∀ d k, ((C.filter fun κ => κ.1 = k).map fun κ => termLabels (mask κ.1) (D κ.1) d κ.2).sum = S k d

/-- The value of a combination of labels is linear. -/
theorem labelValue_add_smul {q M : ℕ} (E : GaussForm 4 (4 + q + M)) (d : ℝ) (x y : LabelSum (4 + q +
    M))
    (r : ℝ) :
    labelValue E d (x + y) = labelValue E d x + labelValue E d y ∧ labelValue E d (r • x) = r *
        labelValue E d x := by
  let f : ((Fin (4 + q + M) → ℤ) →₀ ℝ) →ₗ[ℝ] ℂ :=
    Finsupp.linearCombination ℝ (fun n => E.val (Fin.castAddEmb M) d (-1) n)
  have hf (z : LabelSum (4 + q + M)) : labelValue E d z = f z.coeff := by
    simp only [labelValue, f, Finsupp.linearCombination_apply, Complex.real_smul]
  constructor
  · simp only [hf, AddMonoidAlgebra.coeff_add, map_add]
  · simp only [hf, AddMonoidAlgebra.coeff_smul, map_smul, Complex.real_smul]

/-- A numerator monomial gives one label with all of its exponents negated. -/
private theorem numerator_monomial {K : ℕ} (α : Fin K →₀ ℕ) (c : ℝ) :
    numeratorLabels (MvPolynomial.monomial α c) =
      AddMonoidAlgebra.single (-(fun b => (α b : ℤ))) c := by
  classical
  have hexp : (∑ b ∈ α.support, α b • -Pi.single b (1 : ℤ)) = -(fun b => (α b : ℤ)) := by
    funext b
    simp only [Finset.sum_apply, Pi.neg_apply,
      smul_neg, nsmul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · intro hb
      simp [Finsupp.notMem_support_iff.mp hb]
  rw [numeratorLabels, MvPolynomial.aeval_monomial, Finsupp.prod]
  let f := AddMonoidAlgebra.of ℝ (Fin K → ℤ)
  change AddMonoidAlgebra.single 0 c *
    (∏ b ∈ α.support, f (Multiplicative.ofAdd (-Pi.single b 1)) ^ α b) = _
  simp only [← map_pow, ← map_prod, ← ofAdd_nsmul, ← ofAdd_sum, hexp]
  change AddMonoidAlgebra.single 0 c * labelMonomial (-(fun b => (α b : ℤ))) = _
  simp [labelMonomial]

/-- **An integral with a polynomial as numerator is the value of its combination of labels.** -/
theorem polyVal_eq_labelValue {q M : ℕ} (E : GaussForm 4 (4 + q + M)) (d : ℝ)
    (ν : Fin (4 + q + M) → ℤ) (P : MvPolynomial (Fin (4 + q + M)) ℝ) :
    E.polyVal (Fin.castAddEmb M) d (-1) ν P = labelValue E d (labelMonomial ν *
        numeratorLabels P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
      have he : ν + (-(fun b => (α b : ℤ))) = fun b => ν b - α b := by
        funext b
        simp [sub_eq_add_neg]
      simp only [numerator_monomial, labelMonomial, AddMonoidAlgebra.single_mul_single, one_mul, he]
      rw [labelValue, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      change ((MvPolynomial.monomial α c).coeff.sum fun a r =>
        (r : ℂ) * E.val (Fin.castAddEmb M) d (-1) (fun b => ν b - a b)) = _
      exact MvPolynomial.sum_monomial_eq (by simp)
  | add P exponent hP hQ =>
      rw [QED.DimReg.GaussCert.polyVal_add, hP, hQ]
      have hadd : numeratorLabels (P + exponent) = numeratorLabels P + numeratorLabels exponent :=
          map_add _ _ _
      rw [hadd, mul_add, (labelValue_add_smul E d _ _ 0).1]

/-- Each cut of a run is paired with its original factor and fits the same host. -/
private theorem wordChoices_forall {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm} (h :
    κ.FitsHost mask)
    {r : List WeightedWord} (hr : r ∈ κ.wordChoices) :
    r.Forall₂ (fun u p => u ∈ p.words ∧ p.IsProper ∧ LinesIn mask u.2.2) κ.2 := by
  have hm : r.Forall₂ (fun u (p : ReadingFactor) => u ∈ p.words) κ.2 := by
    simpa only [ReadingTerm.wordChoices, List.mem_sections, List.forall₂_map_right_iff] using hr
  refine List.forall₂_of_length_eq_of_get hm.length_eq fun i hi hj => ?_
  have hc := hm.get hi hj
  have hpt := List.get_mem κ.2 ⟨i, hj⟩
  exact ⟨hc, h.fine _ hpt, h.fits _ hpt _ hc⟩

/-- A cut has the photon membership of its original factor. -/
private theorem photon_mem_words_iff (p : ReadingFactor) (hpt : p.IsProper) (u : WeightedWord) (hu :
    u ∈ p.words) (i : Photon) :
    Point.photon i ∈ u.2.2 ↔ i ∈ p.word := by
  rw [← List.count_pos_iff, (ReadingFactor.isReadable_of_mem_words p hpt u hu).2 i]
  by_cases hi : i ∈ p.word <;> simp [hi]

/-- Exactly one word of the run contains each photon. -/
private theorem sum_photon_mem_chosenWords {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) {r : List WeightedWord} (hr : r ∈ κ.wordChoices) (i : Photon) :
    ∑ a : Fin r.length, (if Point.photon i ∈ chosenWords r a then 1 else 0 : ℕ) = 1 := by
  have he : (r.map fun u => if Point.photon i ∈ u.2.2 then (1 : ℕ) else 0) =
      κ.2.map fun p => if i ∈ p.word then 1 else 0 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (wordChoices_forall h hr).imp fun u p ⟨hu, hpt, _⟩ =>
        by simp only [photon_mem_words_iff p hpt u hu i]
  change (∑ a : Fin r.length, (if Point.photon i ∈ r[a.val].2.2 then 1 else 0 : ℕ)) = 1
  rw [Fin.sum_univ_fun_getElem r (fun u => if Point.photon i ∈ u.2.2 then (1 : ℕ) else 0), he]
  exact h.once i

/-- All powers on a run's host are sums of the corresponding word powers. -/
private theorem linePowers_chosenWords {q M : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) {r : List WeightedWord} (hr : r ∈ κ.wordChoices) :
    linePowers q M (lineLoad mask (chosenWords r)) = ∑ a, wordPowers mask M (chosenWords r a) := by
  funext b
  rw [Finset.sum_apply]
  refine Fin.addCases (fun b => ?_) (fun j => ?_) b
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) b
    · rw [powers_photon]
      have he := congrArg (fun z : ℕ => (z : ℤ)) (sum_photon_mem_chosenWords h hr i)
      simpa only [wordPowers, Fin.addCases_left, Nat.cast_sum, apply_ite, Nat.cast_one,
          Nat.cast_zero]
        using he.symm
    · rw [powers_electron]
      simp [wordPowers, lineLoad]
  · rw [powers_numerator]
    simp [wordPowers]

/-- A sum over a flattened list is the sum over each of its component lists. -/
private theorem sum_flatMap_list {α R : Type*} [AddMonoid R] (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]

/-- Distribute the product over all choices, preserving their list multiplicities. -/
private theorem prod_map_sum_eq {α R : Type*} [CommSemiring R] (f : α → R) (l : List (List α)) :
    (l.map fun a => (a.map f).sum).prod = (l.sections.map fun r => (r.map f).prod).sum := by
  induction l with
  | nil => simp [List.sections]
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sections, List.map_flatMap, List.map_map,
        Function.comp_def, sum_flatMap_list, List.sum_map_mul_right, List.sum_map_mul_left, ih]

/-- The table indices recover the nested sum over permutations, terms, and runs. -/
private theorem sum_termTable_eq {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)}
    {mask : Fin n → Fin q → Finset Photon} (F : ∀ k, HasLines (E k) (mask k))
    (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)
    (C : List (Fin n × ReadingTerm)) (d : ℝ) (f : HostProduct → ℂ) :
    (∑ i, (termTable F D C).coeff i d * f ((termTable F D C).term i)) =
      ∑ π : Equiv.Perm Photon, (C.map fun κ => (κ.2.wordChoices.map fun r =>
        choiceCoeff κ.2 r d * f (choiceProduct F D κ.1 r π)).sum).sum := by
  have hl (l : List (HostProduct × (ℝ → ℂ))) :
      (∑ i, (ValueTable.ofList l).coeff i d * f ((ValueTable.ofList l).term i)) =
        (l.map fun z => z.2 d * f z.1).sum :=
    Fin.sum_univ_fun_getElem l (fun z => z.2 d * f z.1)
  rw [termTable, hl]
  simp only [List.map_flatMap, sum_flatMap_list, List.map_map, Function.comp_def,
      Finset.sum_map_toList]

/-- Label evaluation sends a list sum to the sum of the evaluated labels. -/
private theorem labelValue_list_sum {q M : ℕ} (E : GaussForm 4 (4 + q + M)) (d : ℝ)
    {α : Type*} (l : List α) (f : α → LabelSum (4 + q + M)) :
    labelValue E d (l.map f).sum = (l.map fun a => labelValue E d (f a)).sum := by
  induction l with
  | nil => simp [labelValue]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, (labelValue_add_smul E d _ _ 0).1, ih]

/-- Adding exponents multiplies their Laurent monomials. -/
private theorem labelMonomial_sum {α : Type*} {K : ℕ} (s : Finset α) (f : α → Fin K → ℤ) :
    labelMonomial (∑ a ∈ s, f a) = ∏ a ∈ s, labelMonomial (f a) := by
  change AddMonoidAlgebra.of ℝ _ (Multiplicative.ofAdd (∑ a ∈ s, f a)) = _
  rw [ofAdd_sum, map_prod]
  rfl

/-- The product of cut labels collects their scalar weights, exponents, and numerators. -/
private theorem prod_wordLabels {q M : ℕ} (mask : Fin q → Finset Photon)
    (D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ) (d : ℝ) (r : List WeightedWord) :
    (r.map (wordLabels mask D d)).prod =
      (r.map fun u => (u.1 : ℝ) * (-1) ^ lineCount u.2.2).prod •
        (labelMonomial (∑ a, wordPowers mask M (chosenWords r a)) *
          numeratorLabels (∏ a, readingPoly D (chosenWords r a) (r.get a).2.1 d)) := by
  unfold wordLabels
  simp only [Algebra.smul_def]
  have hs := map_list_prod (algebraMap ℝ (LabelSum (4 + q + M)))
    (r.map fun u => (u.1 : ℝ) * (-1) ^ lineCount u.2.2)
  simp only [List.map_map, Function.comp_def] at hs
  rw [List.prod_map_mul, List.prod_map_mul, ← hs, labelMonomial_sum]
  rw [← Fin.prod_univ_fun_getElem r (fun u => labelMonomial (wordPowers mask M u.2.2)),
    ← Fin.prod_univ_fun_getElem r (fun u => numeratorLabels (readingPoly D u.2.2 u.2.1 d))]
  unfold numeratorLabels
  rw [map_prod]
  rfl

/-- The product of units has one dimension-dependent factor per Pauli vertex. -/
private theorem prod_unit (l : List ReadingFactor) (d : ℝ) :
    (l.map (ReadingFactor.unit d)).prod =
      (8 * (d - 1) * (d - 2))⁻¹ ^ l.countP ReadingFactor.isPauli *
          (((l.map ReadingFactor.ratUnit).prod : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.countP_cons, Rat.cast_mul, pow_add]
    cases p with
    | mass => simp [ReadingFactor.unit, ReadingFactor.ratUnit, ReadingFactor.isPauli]; ring
    | vertex mag => cases mag <;> simp [ReadingFactor.unit, ReadingFactor.ratUnit,
        ReadingFactor.isPauli] <;> ring

section TableSum

variable {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)} {mask : Fin n → Fin q → Finset Photon}
  (F : ∀ k, HasLines (E k) (mask k)) (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)

/-- The numerical value of a run is independent of the photon permutation. -/
private theorem value_choiceProduct (k : Fin n) (r : List WeightedWord) (π : Equiv.Perm Photon) (d :
    ℝ) :
    (choiceProduct F D k r π).value d =
      labelValue (E k) d (labelMonomial (linePowers q M (lineLoad (mask k) (chosenWords r))) *
        numeratorLabels (∏ a, readingPoly (D k) (chosenWords r a) (r.get a).2.1 d)) := by
  change (∏ _i : Fin 1, (E k).polyVal (Fin.castAddEmb M) d (-1)
    (linePowers q M (lineLoad (mask k) (chosenWords r))) (∏ a,
        readingPoly (D k) (chosenWords r a) (r.get a).2.1 d)) = _
  rw [Fin.prod_univ_one]
  exact polyVal_eq_labelValue (E k) d _ _

/-- The coefficient of a run times its value is its evaluated label product with the term prefactor.
-/
private theorem choiceCoeff_mul_value (k : Fin n) (κ : ReadingTerm)
    (h : κ.FitsHost (mask k)) (r : List WeightedWord) (hr : r ∈ κ.wordChoices) (π :
        Equiv.Perm Photon) (d : ℝ) :
    choiceCoeff κ r d * (choiceProduct F D k r π).value d =
      ((normFactor d * (κ.1 * κ.unit d) : ℝ) : ℂ) *
        labelValue (E k) d (r.map (wordLabels (mask k) (D k) d)).prod := by
  rw [value_choiceProduct F D, linePowers_chosenWords h hr, prod_wordLabels,
      (labelValue_add_smul (E k) d _ 0 _).2, choiceCoeff]
  push_cast
  ring

/-- Summing the values of all runs gives the product of the factors' label sums. -/
private theorem sum_wordChoices (k : Fin n) (κ : ReadingTerm)
    (h : κ.FitsHost (mask k)) (hκ : κ.2.countP ReadingFactor.isPauli = 1) (π :
        Equiv.Perm Photon) (d : ℝ) :
    (κ.wordChoices.map fun r => choiceCoeff κ r d * (choiceProduct F D k r π).value d).sum =
      ((normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
        labelValue (E k) d (termLabels (mask k) (D k) d κ) := by
  rw [List.map_congr_left (choiceCoeff_mul_value F D k κ h · · π d), List.sum_map_mul_left,
    ← labelValue_list_sum]
  have hsections : (κ.2.map (factorLabels (mask k) (D k) d)).prod =
      (κ.wordChoices.map fun r => (r.map (wordLabels (mask k) (D k) d)).prod).sum := by
    unfold ReadingTerm.wordChoices factorLabels
    simpa only [List.map_map, Function.comp_def] using
      prod_map_sum_eq (wordLabels (mask k) (D k) d) (κ.2.map ReadingFactor.words)
  have hunit : κ.unit d = (8 * (d - 1) * (d - 2))⁻¹ * (((κ.2.map ReadingFactor.ratUnit).prod : ℚ) :
      ℝ) := by
    rw [ReadingTerm.unit, prod_unit, hκ, pow_one]
  rw [← hsections, hunit, termLabels, (labelValue_add_smul (E k) d _ 0 _).2]
  push_cast
  ring

end TableSum

/-- **The sum of the table**, for terms with exactly one Pauli vertex. All 24 names of the photons
give the same value. -/
theorem sum_termTable {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)}
    {mask : Fin n → Fin q → Finset Photon} (F : ∀ k, HasLines (E k) (mask k))
    (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)
    (C : List (Fin n × ReadingTerm))
    (hC : ∀ κ ∈ C, κ.2.FitsHost (mask κ.1) ∧ κ.2.2.countP ReadingFactor.isPauli = 1) (d : ℝ) :
    (termTable F D C).sum d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
      (C.map fun κ => labelValue (E κ.1) d (termLabels (mask κ.1) (D κ.1) d κ.2)).sum := by
  rw [ValueTable.sum, sum_termTable_eq F D C d (fun p => p.value d)]
  have he (π : Equiv.Perm Photon) :
      (C.map fun κ => (κ.2.wordChoices.map fun r => choiceCoeff κ.2 r d *
        (choiceProduct F D κ.1 r π).value d).sum).sum =
        ((normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
          (C.map fun κ => labelValue (E κ.1) d (termLabels (mask κ.1) (D κ.1) d κ.2)).sum := by
    rw [List.map_congr_left (fun κ hκ =>
      sum_wordChoices F D κ.1 κ.2 (hC κ hκ).1 (hC κ hκ).2 π d), List.sum_map_mul_left]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial_succ, nsmul_eq_mul, Complex.ofReal_mul]
  ring

/-- Summing a list by its host preserves every term and its multiplicity. -/
private theorem sum_by_host {α β R : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid R]
    (l : List α) (host : α → β) (f : α → R) :
    (l.map f).sum = ∑ k, ((l.filter fun a => host a = k).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he (k : β) : (((a :: l).filter fun a => host a = k).map f).sum =
        (if host a = k then f a else 0) + ((l.filter fun a => host a = k).map f).sum := by
      by_cases h : host a = k <;> simp [h]
    simp only [List.map_cons, List.sum_cons, he, Finset.sum_add_distrib, ih]
    simp

/-- **The sum of the table with the stored combinations of labels.** -/
theorem sum_termTable_of_isStoredSum {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)}
    {mask : Fin n → Fin q → Finset Photon} (F : ∀ k, HasLines (E k) (mask k))
    (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)
    (C : List (Fin n × ReadingTerm)) (S : Fin n → ℝ → LabelSum (4 + q + M))
    (hC : ∀ κ ∈ C, κ.2.FitsHost (mask κ.1) ∧ κ.2.2.countP ReadingFactor.isPauli = 1)
    (hStored : IsStoredSum mask D C S) (d : ℝ) :
    (termTable F D C).sum d =
      ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) * ∑ k, labelValue (E k) d (S k d) :=
          by
  rw [sum_termTable F D C hC d]
  congr 1
  rw [sum_by_host C Prod.fst]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hStored d k, labelValue_list_sum]
  rw [List.map_congr_left (fun κ (hκ : κ ∈ C.filter fun x => x.1 = k) => ?_)]
  have hk : κ.1 = k := of_decide_eq_true (List.mem_filter.mp hκ).2
  rw [hk]

/-- The coefficient and reading of one cut, before the line signs introduced by the host. -/
private def wordTerm (d : ℝ) (t : Times) (u : WeightedWord) : ℝ :=
  (u.1 : ℝ) * readingValue u.2.2 u.2.1 d t

/-- The product of factor times contains each photon time exactly once. -/
private theorem prod_times_eq {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) (t : Times) :
    (κ.2.map fun p => ∏ i ∈ p.word.toFinset, t i).prod = ∏ i, t i := by
  rw [← Fin.prod_univ_fun_getElem κ.2 (fun p => ∏ i ∈ p.word.toFinset, t i)]
  have hfactor (p : ReadingFactor) : (∏ i ∈ p.word.toFinset, t i) =
      ∏ i : Photon, t i ^ (if i ∈ p.word then 1 else 0 : ℕ) := by
    rw [← Finset.prod_ite_mem_eq]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ p.word <;> simp [hi]
  simp_rw [hfactor]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_fun_getElem κ.2
    (fun p => if i ∈ p.word then (1 : ℕ) else 0), h.once i, pow_one]

/-- Renaming the factors of a term is equivalent to renaming the times. -/
private theorem val_rename_eq {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) (π : Equiv.Perm Photon) (d : ℝ) (t : Times) :
    (κ.rename π).val wickWords d t = κ.val wickWords d (t ∘ π) := by
  simp only [ReadingTerm.val, ReadingTerm.rename, List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun p hpt => (ReadingFactor.rename_spec π p (h.fine p hpt)).2.2 d t)]

/-- Expanding the factor values gives the product of times times the sum of run readings. -/
private theorem val_eq_sum_wordChoices {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) (d : ℝ) (t : Times) :
    κ.val wickWords d t = ((∏ i, t i : ℝ) : ℂ) *
      (((κ.1 * κ.unit d : ℝ) : ℂ) * (κ.wordChoices.map fun r => ((r.map (wordTerm d t)).prod :
          ℂ)).sum) := by
  have hsections : (κ.2.map fun p => weightedSum p.words d t).prod =
      (κ.wordChoices.map fun r => (r.map (wordTerm d t)).prod).sum := by
    have hs := prod_map_sum_eq (wordTerm d t) (κ.2.map ReadingFactor.words)
    unfold ReadingTerm.wordChoices weightedSum
    unfold wordTerm at hs ⊢
    simpa only [List.map_map, Function.comp_def] using hs
  have hprod := map_list_prod Complex.ofRealHom
    (κ.2.map fun p => (∏ i ∈ p.word.toFinset, t i) * (p.unit d * weightedSum p.words d t))
  have hsum := map_list_sum Complex.ofRealHom (κ.wordChoices.map fun r =>
      (r.map (wordTerm d t)).prod)
  simp only [List.map_map, Function.comp_def, Complex.ofRealHom_eq_coe] at hprod hsum
  rw [ReadingTerm.val, List.map_congr_left (fun p hpt =>
      ReadingFactor.val_eq_weightedSum p (h.fine p hpt) d t), ← hprod,
    List.prod_map_mul, List.prod_map_mul, prod_times_eq h, ← ReadingTerm.unit, hsections]
  simp only [Complex.ofReal_mul, Complex.ofReal_ratCast, hsum]
  ring

/-- The cuts in a run satisfy the fairness and host conditions of their factors. -/
private theorem chosenWords_isReadable {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) {r : List WeightedWord} (hr : r ∈ κ.wordChoices) (a : Fin r.length) :
    IsReadable (r.get a).2.1 (chosenWords r a) ∧ LinesIn mask (chosenWords r a) := by
  have hm := wordChoices_forall h hr
  obtain ⟨hu, hf, hfit⟩ := hm.get a.isLt (hm.length_eq ▸ a.isLt)
  exact ⟨(ReadingFactor.isReadable_of_mem_words _ hf _ hu).1, hfit⟩

/-- The one occurrence of each photon gives the sharing condition on the run. -/
private theorem sharePhotons_chosenWords {q : ℕ} {mask : Fin q → Finset Photon} {κ : ReadingTerm}
    (h : κ.FitsHost mask) {r : List WeightedWord} (hr : r ∈ κ.wordChoices) :
        SharePhotons (chosenWords r) := by
  have hu (i : Photon) : ∃! a : Fin r.length, Point.photon i ∈ chosenWords r a := by
    have hc : (Finset.univ.filter fun a : Fin r.length => Point.photon i ∈ chosenWords r a).card =
        1 := by
      simpa only [Finset.sum_boole, Nat.cast_id] using sum_photon_mem_chosenWords h hr i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.card_eq_one_iff_existsUnique.mp hc
  refine ⟨fun i => ⟨(hu i).choose, (hu i).choose_spec.1⟩, ?_⟩
  intro a b i ha hb
  exact ((hu i).choose_spec.2 a ha).trans ((hu i).choose_spec.2 b hb).symm

/-- Multiplying the host reading by the coefficient signs cancels both line signs. -/
private theorem signs_mul_prod_readingValue (r : List WeightedWord) (d : ℝ) (t : Times) :
    (r.map fun u => (u.1 : ℝ) * (-1) ^ lineCount u.2.2).prod *
      (∏ a, (-1) ^ lineCount (chosenWords r a) * readingValue (chosenWords r a) (r.get a).2.1 d t) =
      (r.map (wordTerm d t)).prod := by
  have hpt : (∏ a, (-1) ^ lineCount (chosenWords r a) *
      readingValue (chosenWords r a) (r.get a).2.1 d t) =
      (r.map fun u => (-1) ^ lineCount u.2.2 * readingValue u.2.2 u.2.1 d t).prod :=
    Fin.prod_univ_fun_getElem r (fun u => (-1) ^ lineCount u.2.2 * readingValue u.2.2 u.2.1 d t)
  rw [hpt, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  have hs : (-1 : ℝ) ^ lineCount u.2.2 * (-1) ^ lineCount u.2.2 = 1 := by
    rw [← mul_pow]
    simp
  unfold wordTerm
  rw [mul_assoc, ← mul_assoc ((-1 : ℝ) ^ lineCount u.2.2), hs, one_mul]

section TableDensity

variable {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)} {mask : Fin n → Fin q → Finset Photon}
  (F : ∀ k, HasLines (E k) (mask k)) (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)

/-- A single-host run projects at the times ordered by the photon permutation. -/
private theorem density_choiceProduct (k : Fin n) (r : List WeightedWord) (π :
    Equiv.Perm Photon) (d : ℝ) (t : Times) :
    (choiceProduct F D k r π).density d t =
        ((F k).host (lineLoad (mask k) (chosenWords r))).projected d
      (∏ a, readingPoly (D k) (chosenWords r a) (r.get a).2.1 d) (t ∘ π) := by
  change (∏ a : Fin 1,
      ((choiceProduct F D k r π).base a).projected d ((choiceProduct F D k r π).poly a d)
    (fun j => t ((choiceProduct F D k r π).names ⟨a, j⟩))) = _
  rw [Fin.prod_univ_one]
  rfl

/-- The run lies on its host, so projection gives the product of its signed readings. -/
private theorem density_choiceProduct_eq (k : Fin n) (hD : IsDotTable (E k) (D k))
    (κ : ReadingTerm) (h : κ.FitsHost (mask k)) (r : List WeightedWord) (hr :
        r ∈ κ.wordChoices) (π : Equiv.Perm Photon)
    (d : ℝ) (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) :
    (choiceProduct F D k r π).density d t =
      ((∏ a, (-1) ^ lineCount (chosenWords r a) *
          readingValue (chosenWords r a) (r.get a).2.1 d (t ∘ π) : ℝ) : ℂ) := by
  have hf (a : Fin r.length) := (chosenWords_isReadable h hr a).1
  obtain ⟨c, hc⟩ :=
      HasLines.exists_liveTogether (F k) (chosenWords r) (sharePhotons_chosenWords h hr) (fun a =>
          (hf a).ends)
    (fun a => (hf a).covered) (fun a => (chosenWords_isReadable h hr a).2)
  have htπ : t ∘ π ∈ orth Photon := mem_orth.mpr fun i => mem_orth.mp ht (π i)
  rw [density_choiceProduct F D k r π d t]
  exact hc.projected_prod_readingPoly hD (fun a => (r.get a).2.1) hf hd htπ

/-- Each table entry contributes the ordinary cut readings times the term prefactor. -/
private theorem choiceCoeff_mul_density (k : Fin n) (hD : IsDotTable (E k) (D k))
    (κ : ReadingTerm) (h : κ.FitsHost (mask k)) (r : List WeightedWord) (hr :
        r ∈ κ.wordChoices) (π : Equiv.Perm Photon)
    (d : ℝ) (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) :
    choiceCoeff κ r d * (choiceProduct F D k r π).density d t =
      ((normFactor d * (κ.1 * κ.unit d) : ℝ) : ℂ) * ((r.map (wordTerm d (t ∘ π))).prod : ℂ) := by
  rw [density_choiceProduct_eq F D k hD κ h r hr π d hd t ht, choiceCoeff, ← Complex.ofReal_mul,
    mul_assoc, signs_mul_prod_readingValue, Complex.ofReal_mul]

/-- The expanded term and its table runs agree after accounting for the common time product. -/
private theorem density_term_eq_sum
    (k : Fin n) (hD : IsDotTable (E k) (D k)) (κ : ReadingTerm) (h : κ.FitsHost (mask k)) (π :
        Equiv.Perm Photon)
    (d : ℝ) (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) :
    (normFactor d : ℂ) * (κ.rename π).val wickWords d t = ((∏ i, t i : ℝ) : ℂ) *
      (κ.wordChoices.map fun r => choiceCoeff κ r d * (choiceProduct F D k r π).density d t).sum :=
          by
  have htime : (∏ i, (t ∘ π) i) = ∏ i, t i := π.prod_comp Finset.univ t (by simp)
  rw [val_rename_eq h, val_eq_sum_wordChoices h, htime,
    List.map_congr_left (fun r hr => choiceCoeff_mul_density F D k hD κ h r hr π d hd t ht),
    List.sum_map_mul_left]
  simp only [Complex.ofReal_mul]
  ring

end TableDensity

/-- **The table of the terms of a set agrees with the words of the set.** No trace is computed here.
-/
theorem agrees_termTable {n q M : ℕ} {E : Fin n → GaussForm 4 (4 + q + M)}
    {mask : Fin n → Fin q → Finset Photon} (F : ∀ k, HasLines (E k) (mask k))
    (D : Fin n → Fin 5 → Fin 5 → MvPolynomial (Fin (4 + q + M)) ℝ)
    (hD : ∀ k, IsDotTable (E k) (D k)) (s : SetIndex) (C : List (Fin n × ReadingTerm))
    (hC : ∀ κ ∈ C, κ.2.FitsHost (mask κ.1)) (hExp : IsExpansion wickWords s (C.map Prod.snd)) :
    (termTable F D C).Agrees wickWords s := by
  intro d hd t ht
  let τ : ℂ := ((∏ i, t i : ℝ) : ℂ)
  have hτ : τ ≠ 0 := by
    have hpt : 0 < ∏ i, t i := Finset.prod_pos fun i _ => mem_orth.mp ht i
    change ((↑(∏ i, t i : ℝ)) : ℂ) ≠ 0
    exact_mod_cast hpt.ne'
  rw [density, logDensity, hExp d t, sum_termTable_eq F D C d (fun p => p.density d t)]
  apply (div_eq_iff hτ).2
  rw [mul_comm _ τ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun κ hκ =>
    density_term_eq_sum F D κ.1 (hD κ.1) κ.2 (hC κ hκ) π d hd t ht)

end

end QED.FourLoop.GroupV.Word

end
