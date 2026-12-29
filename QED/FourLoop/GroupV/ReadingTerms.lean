/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FactorRename
public import QED.FourLoop.GroupV.FactorMirror

/-!
# The reading of a set as a sum of terms

The Pauli reading of a set of diagrams is a sum of products of factors over all names of the photons
(`IsExpansion`). Terms that differ by the names of the photons or by mirror images of factors may be
collected (`IsExpansion.of_merges`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A rational number times a product of factors. -/
abbrev ReadingTerm := ℚ × List ReadingFactor

/-- The value of a term. -/
def ReadingTerm.val (W : WordValues) (d : ℝ) (t : Times) (κ : ReadingTerm) : ℂ := (κ.1 : ℂ) *
    (κ.2.map fun q => q.val W d t).prod

/-- A term with new names of the photons. -/
def ReadingTerm.rename (f : Photon → Photon) (κ : ReadingTerm) : ReadingTerm := (κ.1,
    κ.2.map (ReadingFactor.rename f))

/-- **The set `s` is the sum of the terms `C` over all 24 names of the photons.** -/
def IsExpansion (W : WordValues) (s : SetIndex) (C : List ReadingTerm) : Prop := ∀ d t,
  (∑ c : Sides, if IsInSet s c then renormalizedMoment W d t c Finset.univ else 0) =
    ∑ π : Equiv.Perm Photon, (C.map fun κ => (κ.rename π).val W d t).sum

/-- New names and mirror images of the factors with flag `true`. -/
def ReadingTerm.move (f : Photon → Photon) (b : List Bool) (κ : ReadingTerm) : ReadingTerm :=
  (κ.1, List.zipWith (fun q b => if b then (q.rename f).mirror else q.rename f) κ.2 b)

/-- **A move of terms**: the certificate `g` sends each term of `C` to a term of `C'`, by
new names of the photons and mirror images of factors, and the coefficients add up. -/
def Merges (C C' : List ReadingTerm) (g : List (ℕ × (Photon → Photon) × List Bool)) : Prop :=
  g.length = C.length ∧ (∀ x ∈ C.zip g, Function.Injective x.2.2.1 ∧ x.2.2.2.length = x.1.2.length ∧
    ∃ h : x.2.1 < C'.length, (x.1.move x.2.2.1 x.2.2.2).2.Perm (C'[x.2.1]).2) ∧
  ∀ j (h : j < C'.length), (((C.zip g).filter fun x => x.2.1 = j).map fun x => x.1.1).sum =
      (C'[j]).1

/-- The coefficient-free value of a factor list summed over all photon names. -/
private def factorSum (d : ℝ) (t : Times) (qs : List ReadingFactor) : ℂ :=
  ∑ π : Equiv.Perm Photon, (qs.map fun q => (q.rename π).val wickWords d t).prod

/-- The coefficient-free sums with their coefficients. -/
private def termSum (d : ℝ) (t : Times) (C : List ReadingTerm) : ℂ :=
  (C.map fun κ => (κ.1 : ℂ) * factorSum d t κ.2).sum

/-- The expansion can sum over names separately for each term. -/
private theorem sum_terms_by_factor (d : ℝ) (t : Times) (C : List ReadingTerm) :
    (∑ π : Equiv.Perm Photon, (C.map fun κ => (κ.rename π).val wickWords d t).sum) =
      termSum d t C := by
  unfold termSum
  induction C with
  | nil => simp
  | cons κ C ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih]
    simp [ReadingTerm.rename, ReadingTerm.val, factorSum, Finset.mul_sum, Function.comp_def]

/-- Mirroring a fine factor after its first renaming preserves the value at the second renaming. -/
private theorem moved_factor_value (σ π : Equiv.Perm Photon) (q : ReadingFactor)
    (hq : q.IsProper) (b : Bool) (d : ℝ) (t : Times) :
    ((if b then (q.rename σ).mirror else q.rename σ).rename π).val wickWords d t =
      (q.rename (σ.trans π)).val wickWords d t := by
  have hcomp : (q.rename σ).rename π = q.rename (σ.trans π) := by
    cases q <;> simp [ReadingFactor.rename, Function.comp_def]
  cases b with
  | false => exact congrArg (fun q' : ReadingFactor => q'.val wickWords d t) hcomp
  | true =>
    change ((q.rename σ).mirror.rename π).val wickWords d t = _
    have hf := (ReadingFactor.rename_spec σ q hq).1
    have hm := ReadingFactor.mirror_spec (q.rename σ) hf
    rw [(ReadingFactor.rename_spec π _ hm.1).2.2 d t, hm.2,
        ← (ReadingFactor.rename_spec π _ hf).2.2 d t, hcomp]

/-- A move composes the initial naming with the final permutation for every factor. -/
private theorem moved_product (σ π : Equiv.Perm Photon) (qs : List ReadingFactor)
    (bs : List Bool) (hlen : bs.length = qs.length) (hf : ∀ q ∈ qs, q.IsProper)
    (d : ℝ) (t : Times) :
    ((List.zipWith (fun q b => if b then (q.rename σ).mirror else q.rename σ) qs bs).map
      fun q => (q.rename π).val wickWords d t).prod =
      (qs.map fun q => (q.rename (σ.trans π)).val wickWords d t).prod := by
  induction qs generalizing bs with
  | nil => simp
  | cons q qs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = qs.length := Nat.succ.inj hlen
      have hq := hf q (List.mem_cons_self)
      have hqs (p : ReadingFactor) (hpt : p ∈ qs) : p.IsProper := hf p (List.mem_cons_of_mem _ hpt)
      simp only [List.zipWith_cons_cons, List.map_cons, List.prod_cons]
      rw [moved_factor_value σ π q hq b d t, ih bs hlen' hqs]

/-- An injective move preserves the factor sum by reindexing the photon permutations. -/
private theorem moved_factorSum (κ : ReadingTerm) (f : Photon → Photon) (bs : List Bool)
    (hinj : Function.Injective f) (hlen : bs.length = κ.2.length) (hf : ∀ q ∈ κ.2, q.IsProper)
    (d : ℝ) (t : Times) : factorSum d t (κ.move f bs).2 = factorSum d t κ.2 := by
  let σ : Equiv.Perm Photon := Equiv.ofBijective f hinj.bijective_of_finite
  let eval (π : Equiv.Perm Photon) : ℂ := (κ.2.map fun q => (q.rename π).val wickWords d t).prod
  calc
    factorSum d t (κ.move f bs).2 = ∑ π : Equiv.Perm Photon, eval (σ.trans π) := by
      apply Finset.sum_congr rfl
      intro π _
      exact moved_product σ π κ.2 bs hlen hf d t
    _ = factorSum d t κ.2 := by
      change _ = ∑ π : Equiv.Perm Photon, eval π
      simpa only [Equiv.equivCongr_refl_right, Equiv.symm_symm] using
        (σ.symm.equivCongr (Equiv.refl Photon)).sum_comp eval

/-- Factor order does not affect the products of values. -/
private theorem perm_factorSum (d : ℝ) (t : Times) {qs rs : List ReadingFactor} (h : qs.Perm rs) :
    factorSum d t qs = factorSum d t rs := by
  apply Finset.sum_congr rfl
  intro π _
  exact (h.map fun q => (q.rename π).val wickWords d t).prod_eq

/-- An indexed sum of selected entries is the sum over the filtered list. -/
private theorem sum_indexed_filter {α M : Type} [AddCommMonoid M] (xs : List α)
    (p : α → Prop) [DecidablePred p] (F : α → M) :
    (∑ i : Fin xs.length, if p xs[i.val] then F xs[i.val] else 0) =
      ((xs.filter fun x => decide (p x)).map F).sum := by
  rw [Fin.sum_univ_fun_getElem xs (fun x => if p x then F x else 0)]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih]

/-- Group the input terms by destination and use the coefficient sum for each group. -/
private theorem merged_termSum
    {C C' : List ReadingTerm} {g : List (ℕ × (Photon → Photon) × List Bool)}
    (hm : Merges C C' g) (hf : ∀ κ ∈ C, ∀ q ∈ κ.2, q.IsProper) (d : ℝ) (t : Times) :
    termSum d t C = termSum d t C' := by
  obtain ⟨hlen, hmoves, hcoeff⟩ := hm
  let xs := C.zip g
  have firsts : xs.map Prod.fst = C := List.map_fst_zip hlen.ge
  let moveAt (i : Fin xs.length) := hmoves xs[i.val] (List.getElem_mem i.isLt)
  let dest (i : Fin xs.length) : Fin C'.length := ⟨xs[i.val].2.1, (moveAt i).2.2.choose⟩
  have weights (i : Fin xs.length) :
      factorSum d t xs[i.val].1.2 = factorSum d t C'[(dest i).val].2 := by
    have hfi := hf xs[i.val].1 (List.of_mem_zip (List.getElem_mem i.isLt)).1
    exact (moved_factorSum xs[i.val].1 xs[i.val].2.2.1 xs[i.val].2.2.2
      (moveAt i).1 (moveAt i).2.1 hfi d t).symm.trans
        (perm_factorSum d t (moveAt i).2.2.choose_spec)
  have coeff (j : Fin C'.length) :
      (∑ i ∈ Finset.univ.filter (fun i => dest i = j), (xs[i.val].1.1 : ℂ)) = (C'[j.val].1 : ℂ) :=
          by
    rw [Finset.sum_filter]
    simp_rw [show ∀ i, dest i = j ↔ xs[i.val].2.1 = j.val from fun _ => Fin.ext_iff]
    rw [sum_indexed_filter xs (fun x => x.2.1 = j.val) (fun x => (x.1.1 : ℂ))]
    have hc := congrArg (fun q : ℚ => (q : ℂ)) (hcoeff j.val j.isLt)
    simpa only [xs, Rat.cast_list_sum, List.map_map, Function.comp_def] using hc
  calc
    termSum d t C = ∑ i : Fin xs.length, (xs[i.val].1.1 : ℂ) * factorSum d t xs[i.val].1.2 := by
      rw [Fin.sum_univ_fun_getElem xs (fun x => (x.1.1 : ℂ) * factorSum d t x.1.2)]
      change termSum d t C = (xs.map ((fun κ : ReadingTerm => (κ.1 : ℂ) *
          factorSum d t κ.2) ∘ Prod.fst)).sum
      rw [← List.map_map, firsts]
      rfl
    _ = ∑ j : Fin C'.length, ∑ i ∈ Finset.univ.filter (fun i => dest i = j),
        (xs[i.val].1.1 : ℂ) * factorSum d t xs[i.val].1.2 :=
      (Finset.sum_fiberwise Finset.univ dest _).symm
    _ = ∑ j : Fin C'.length, (C'[j.val].1 : ℂ) * factorSum d t C'[j.val].2 := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i => dest i = j),
            (xs[i.val].1.1 : ℂ) * factorSum d t C'[j.val].2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [weights i, (Finset.mem_filter.mp hi).2]
        _ = _ := by rw [← Finset.sum_mul, coeff j]
    _ = termSum d t C' :=
      Fin.sum_univ_fun_getElem C' (fun κ => (κ.1 : ℂ) * factorSum d t κ.2)

/-- **Terms may be moved and collected.** This holds for the words of Wick's rule, because mirror
images are used. -/
theorem IsExpansion.of_merges (s : SetIndex) (C C' : List ReadingTerm) (g : List (ℕ × (Photon →
    Photon) × List Bool))
    (hm : Merges C C' g) (hf : ∀ κ ∈ C, ∀ q ∈ κ.2, q.IsProper) (hexp : IsExpansion wickWords s C) :
    IsExpansion wickWords s C' := by
  intro d t
  have h := hexp d t
  rw [sum_terms_by_factor d t C] at h
  rw [sum_terms_by_factor d t C', ← merged_termSum hm hf d t]
  exact h

end

end QED.FourLoop.GroupV.Word

end
