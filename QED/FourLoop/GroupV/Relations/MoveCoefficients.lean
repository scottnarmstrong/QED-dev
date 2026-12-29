/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveExpansionComparison
public import QED.FourLoop.GroupV.Relations.MoveTestLanes

/-!
# Move Coefficients

Compares coefficients of the packed expansion with the entries of the corresponding linear form.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

variable {α β : Type*}

/-- The exponent vector of a monomial in fourteen variables. -/
private abbrev Degree := Fin 14 →₀ ℕ

/-- Returns the list of shifts associated with the exponents of a monomial. -/
private def shiftList (e : Degree) : List ℤ := List.ofFn fun a => -(e a : ℤ)

private theorem shiftList_inj : Function.Injective shiftList := by
  intro e f h
  have he := List.ofFn_injective h
  ext a
  have h' : -(e a : ℤ) = -(f a : ℤ) := congrFun he a
  omega

private theorem shiftList_range (d : ℕ → ℕ) :
    (List.range 14).map (fun a => -(d a : ℤ)) = List.ofFn (fun a : Fin 14 => -(d a : ℤ)) := by
  have h := List.ofFn_getElem_eq_map (List.range 14) (fun a => -(d a : ℤ))
  simpa only [List.length_range, List.getElem_range, Fin.val_cast] using h.symm

private theorem fast_shift (k : ℕ) : keyShift k = shiftList (exponents k) := by
  rw [keyShift, shiftList_range]
  simp only [shiftList, exponents_apply]

/-- Reads the exponents from the key in the original expansion. -/
private noncomputable def slowDegree (k : ℕ) : Degree :=
  Finsupp.equivFunOnFinite.symm (fun a : Fin 14 => dgt (k / 16) a)

private theorem slow_shift (k : ℕ) :
    (List.range 14).map (fun b => -(dgt (k / 16) b : ℤ)) = shiftList (slowDegree k) := by
  rw [shiftList_range]
  simp only [shiftList, slowDegree, Finsupp.equivFunOnFinite_symm_apply_apply]

private theorem slowMon (k : ℕ) : keyMon 14 1 k = MvPolynomial.monomial (slowDegree k) 1 := by
  simp only [keyMon, one_pow, slowDegree, dgt_succ]

/-- Turns monomial degrees and coefficients into linear-form entries. -/
private def entries (l : List α) (e : α → Degree) (c : α → ℤ) : List Ent :=
  l.map fun u => (shiftList (e u), 14, false, c u)

/-- Sums monomials whose degrees and coefficients are given by two functions. -/
private noncomputable def monSum (l : List α) (e : α → Degree) (c : α → ℤ) :
    MvPolynomial (Fin 14) ℝ :=
  (l.map fun u => MvPolynomial.monomial (e u) (c u : ℝ)).sum

private theorem coeff_total (l : List α) (e : α → Degree) (c : α → ℤ) (d : Degree) :
    (monSum l e c).coeff d = (total (entries l e c) (shiftList d) 14 false : ℝ) := by
  induction l with
  | nil => simp [monSum, total, entries]
  | cons u l ih =>
    by_cases he : e u = d <;>
      simp [monSum, total, entries, shiftList_inj.eq_iff, he] at ih ⊢ <;>
      exact ih

private theorem total_neg (l : List α) (e : α → Degree) (c : α → ℤ) (s : List ℤ) :
    total (entries l e fun u => -c u) s 14 false = -total (entries l e c) s 14 false := by
  induction l with
  | nil => simp [total, entries]
  | cons u l ih =>
    by_cases h : shiftList (e u) = s <;>
      simp only [total, entries, List.map_cons, List.filter_cons, beq_iff_eq, h,
        beq_self_eq_true, Bool.and_true, List.sum_cons, ite_true, ite_false, neg_add] at ih ⊢ <;>
      rw [ih]

private theorem sameL_monomials {l : List α} {m : List β} {e : α → Degree} {f : β → Degree}
    {c : α → ℤ} {b : β → ℤ} (h : monSum l e c = monSum m f b) :
    sameL (-1) 1 (entries l e fun u => -c u) (entries m f b) = true := by
  rw [sameL, List.all_eq_true]
  intro u hu
  have he : ∃ d : Degree, u.1 = shiftList d ∧ u.2.1 = 14 ∧ u.2.2.1 = false := by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨e x, rfl, rfl, rfl⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨f x, rfl, rfl, rfl⟩
  obtain ⟨d, hd, ha, ht⟩ := he
  rw [hd, ha, ht, total_neg, neg_one_mul, neg_neg, one_mul, beq_iff_eq]
  have hh := congrArg (fun p : MvPolynomial (Fin 14) ℝ => p.coeff d) h
  rw [coeff_total, coeff_total] at hh
  exact_mod_cast hh

/-- Identifies the coefficients of the packed move with those of the original linear form. -/
theorem move_sameL {E : List ℕ} {L : List (ℕ × ℤ)}
    (h : wordSum E keyPoly = evalL 14 1 L) :
    sameL (-1) 1
      ((E.map imageLane).map fun u => (u.sh, 14, false, sgn u.neg * u.c))
      (L.map fun u => ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ), 14, false, u.2))
        = true := by
  have hfast : wordSum E keyPoly = monSum E (fun x => exponents (wordKey x)) wordCoeff := by
    unfold wordSum monSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [keyPoly, ← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 14) ℝ),
      MvPolynomial.C_mul_monomial, mul_one]
  have hslow : evalL 14 1 L = monSum L (fun x => slowDegree x.1) Prod.snd := by
    unfold evalL monSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [slowMon, MvPolynomial.C_mul_monomial, mul_one]
  rw [hfast, hslow] at h
  have ha : (E.map imageLane).map (fun u => (u.sh, 14, false, sgn u.neg * u.c)) =
      entries E (fun x => exponents (wordKey x)) (fun x => -wordCoeff x) := by
    rw [List.map_map, entries]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, imageLane_sh, imageLane_coeff, fast_shift]
  have hb : L.map (fun u => ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ), 14, false, u.2))
    =
      entries L (fun x => slowDegree x.1) Prod.snd := by
    rw [entries]
    apply List.map_congr_left
    intro x _
    rw [slow_shift]
  rw [ha, hb]
  exact sameL_monomials h

end QED.FourLoop.GroupV.Relations.MoveTestProof
