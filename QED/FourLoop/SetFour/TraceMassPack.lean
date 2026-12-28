/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceMassRead
public import QED.FourLoop.SetFour.TracePackEq

/-!
# The packed comparison for the loop without inner photon

The numbers are those of the run with all words: the modulus `2 ^ N - 1` for an odd `N` above
`9800`, fields of `50` bits, the dimension and the variables `6` and `9` in the number, all other
variables and the mass in the key.

* `OneFits`: the conditions on the entries of the lists;
* `eq_onePoly_of_packHom`: **equal packed values give equal polynomials**;
* `isOne_of_packHom`: **equal packed values give the list for every real dimension and every mass**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table

namespace QED.FourLoop.TraceModel

/-- The keys of the variables. -/
def oneKey : Option (Option (Fin 14)) → ℕ := readKey onePl 6 9

/-- The widths of the variables. -/
def oneWidth : Option (Option (Fin 14)) → ℕ := readWidth onePl 50 6 200 9 1400

/-- How the labels of the run are read. -/
def oneReader : TraceKernel.Read :=
  .mk 17322647393861592951 17365879132096823295 6 8 200 9 8 1400 79

/-- The sum of the labels of a list of entries. -/
noncomputable def oneList (l : List (ℕ × Polynomial ℤ)) : ℕ →₀ Polynomial ℤ :=
  (l.map fun e => Finsupp.single e.1 e.2).sum

/-- **The conditions on the entries**: the digits of each label are at most the largest exponents,
the two packed variables have digits from `2` on, there are at most four powers of the dimension,
and the coefficients fit into the fields. -/
structure OneFits (l : List (ℕ × Polynomial ℤ)) : Prop where
  digit : ∀ e ∈ l, OneRead e.1
  six : ∀ e ∈ l, 2 ≤ dgt e.1 6
  nine : ∀ e ∈ l, 2 ≤ dgt e.1 9
  degree : ∀ e ∈ l, e.2.natDegree < 4
  size : ∀ j, (l.map fun e => |e.2.coeff j| * 2 ^ (79 - lineSum e.1)).sum ≤ 2 ^ 49

theorem onePl_injective : Function.Injective onePl := by decide

/-- The coefficients of one label. -/
theorem coeff_oneTerm (κ : ℕ) (P : Polynomial ℤ) (m : Option (Option (Fin 14)) →₀ ℕ) :
    (readTerm onePl 79 oneC κ P).coeff m =
      if m.some = (readExp onePl oneC κ).some then P.coeff (m none) * 2 ^ (79 - lineSum κ)
      else 0 := by
  classical
  have hz : readExp onePl oneC κ none = 0 := rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [readTerm_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp [add_mul]
  | monomial n c =>
    have h1 : (Polynomial.monomial n c).aeval (X none : PolyM) =
        monomial (Finsupp.single none n) c := by
      rw [Polynomial.aeval_monomial, monomial_eq, eq_intCast, eq_intCast]
      simp
    rw [readTerm, h1, monomial_mul_monomial, coeff_monomial, Polynomial.coeff_monomial]
    have h2 : Finsupp.single none n + readExp onePl oneC κ = m ↔
        m.some = (readExp onePl oneC κ).some ∧ n = m none := by
      constructor
      · rintro rfl
        refine ⟨?_, ?_⟩
        · ext t
          simp
        · simp [hz]
      · rintro ⟨h3, rfl⟩
        ext (_ | t)
        · simp [hz]
        · have := DFunLike.congr_fun h3 t
          simpa using this.symm
    by_cases h3 : m.some = (readExp onePl oneC κ).some
    · by_cases h4 : n = m none
      · rw [ite_eq_left (h2.2 ⟨h3, h4⟩), ite_eq_left h3, ite_eq_left h4]
      · rw [ite_eq_right fun h => h4 (h2.1 h).2, ite_eq_left h3, ite_eq_right h4, zero_mul]
    · rw [ite_eq_right fun h => h3 (h2.1 h).1, ite_eq_right h3]

theorem onePoly_eq_sum (l : List (ℕ × Polynomial ℤ)) : readPoly onePl 79 oneC (oneList l) =
    (l.map fun e => readTerm onePl 79 oneC e.1 e.2).sum := by
  change readHom onePl 79 oneC _ = _
  rw [oneList, map_list_sum, List.map_map]
  exact congrArg _ (List.map_congr_left fun e _ => readPoly_single 79 oneC e.1 e.2)

theorem coeff_onePoly (l : List (ℕ × Polynomial ℤ)) (m : Option (Option (Fin 14)) →₀ ℕ) :
    (readPoly onePl 79 oneC (oneList l)).coeff m =
      (l.map fun e => (readTerm onePl 79 oneC e.1 e.2).coeff m).sum := by
  rw [onePoly_eq_sum, ← lcoeff_apply (R := ℤ), map_list_sum, List.map_map]
  rfl

/-- The coefficients of the polynomial of the lists. -/
theorem abs_coeff_onePoly {l : List (ℕ × Polynomial ℤ)} (h : OneFits l)
    (m : Option (Option (Fin 14)) →₀ ℕ) :
    |(readPoly onePl 79 oneC (oneList l)).coeff m| ≤ 2 ^ 49 := by
  refine le_trans ?_ (h.size (m none))
  rw [coeff_onePoly]
  clear h
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [coeff_oneTerm]
    split_ifs
    · rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ _) (by positivity)]
    · rw [abs_zero]
      positivity

/-- The degrees of the polynomial of the lists. -/
theorem degree_onePoly {l : List (ℕ × Polynomial ℤ)} (h : OneFits l)
    {m : Option (Option (Fin 14)) →₀ ℕ}
    (hm : (readPoly onePl 79 oneC (oneList l)).coeff m ≠ 0) :
    m none < 4 ∧ (∀ t, m (some t) < 16) ∧ m (some (some 6)) < 7 ∧ m (some (some 9)) < 7 := by
  rw [coeff_onePoly] at hm
  obtain ⟨c, hc, h0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  rw [coeff_oneTerm] at h0
  split_ifs at h0 with h1
  · have h2 (t) : m (some t) = oneC t - dgt e.1 (onePl t) := DFunLike.congr_fun h1 t
    have h3 : ∀ t, oneC t < 16 := by decide
    refine ⟨?_, fun t => ?_, ?_, ?_⟩
    · exact (Polynomial.le_natDegree_of_ne_zero (left_ne_zero_of_mul h0)).trans_lt
        (h.degree e he)
    · have := h3 t
      rw [h2]
      omega
    · have h4 : 2 ≤ dgt e.1 (onePl (some 6)) := h.six e he
      have h5 : oneC (some 6) = 8 := rfl
      rw [h2, h5]
      omega
    · have h4 : 2 ≤ dgt e.1 (onePl (some 9)) := h.nine e he
      have h5 : oneC (some 9) = 8 := rfl
      rw [h2, h5]
      omega
  · exact absurd rfl h0

/-- **Equal packed values give equal polynomials.** -/
theorem eq_onePoly_of_packHom {N : ℕ} (hN : 9800 < N) (ho : Odd N) {T : PolyM}
    (hT : T * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum)
    {l : List (ℕ × Polynomial ℤ)} (hl : OneFits l)
    (h : packHom (2 ^ N - 1) oneKey oneWidth T =
      packHom (2 ^ N - 1) oneKey oneWidth (readPoly onePl 79 oneC (oneList l))) :
    T = readPoly onePl 79 oneC (oneList l) := by
  obtain ⟨h1, h2, h3⟩ := mass_bounds hT
  have h16 : ∀ j, degMass j < 16 := by decide
  refine eq_of_fields (B := 50) (K := {none, some (some 6), some (some 9)}ᶜ)
    (pos := fun i => i.elim 0 onePl) (i₀ := none) (i₁ := some (some 6)) (i₂ := some (some 9))
    (n₀ := 4) (n₁ := 7) (n₂ := 7) (c := 2 ^ 37) (c' := 2 ^ 49) ?_ (by decide) (by decide)
    (by decide) (compl_compl _) ?_ ?_ rfl rfl rfl (fun m hm => ?_) (fun m hm => ?_) h1
    (abs_coeff_onePoly hl) (by norm_num) hN ho h
  · intro i hi j hj hij
    rcases i with _ | i
    · simp at hi
    rcases j with _ | j
    · simp at hj
    exact congrArg some (onePl_injective hij)
  · decide +kernel
  · decide +kernel
  · refine ⟨fun i hi => ?_, (h3 m hm).trans_lt (by norm_num),
      (h2 m hm (some 6)).trans_lt (by decide), (h2 m hm (some 9)).trans_lt (by decide)⟩
    rcases i with _ | i
    · simp at hi
    · exact (h2 m hm i).trans_lt (h16 i)
  · obtain ⟨h4, h5, h6, h7⟩ := degree_onePoly hl hm
    refine ⟨fun i hi => ?_, h4, h6, h7⟩
    rcases i with _ | i
    · simp at hi
    · exact h5 i

/-- **Equal packed values give the list for every real dimension and every mass.** On the right is
the value that the program reads from the lists. -/
theorem isOne_of_packHom {N : ℕ} (hN : 9800 < N) (ho : Odd N) {T : PolyM}
    (hT : T * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum)
    {l : List (ℕ × Polynomial ℤ)} (hl : OneFits l)
    (h : packHom (2 ^ N - 1) oneKey oneWidth T =
      (l.map fun e => AddMonoidAlgebra.single (oneReader.key e.1)
        (2 ^ oneReader.pos e.1 *
          ((e.2.eval (2 ^ 50 : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    IsOne d (oneList l) := by
  have h1 : ∀ e ∈ l, ∀ t, dgt e.1 (onePl t) ≤ oneC t := fun e he t => by
    rcases t with _ | j
    · exact Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
    · exact hl.digit e he j
  have h2 := packHom_readPoly (M := 2 ^ N - 1) (B := 50) (A := 79) (a₁ := 6) (a₂ := 9)
    (w₁ := 200) (w₂ := 1400) (c₁ := 8) (c₂ := 8) (t₁ := some 6) (t₂ := some 9)
    (K := 17322647393861592951) (mask := 17365879132096823295) onePl_injective (by decide) rfl rfl
    rfl rfl (by decide +kernel) (by decide +kernel) l h1
  have h3 := eq_onePoly_of_packHom hN ho hT hl (h.trans h2.symm)
  refine isOne_of_poly (fun κ hκ => ?_) (h3 ▸ hT) d
  have h4 : ∃ e ∈ l, e.1 = κ := by
    by_contra h5
    push Not at h5
    refine Finsupp.mem_support_iff.1 hκ ?_
    have h6 : oneList l κ = (l.map fun e => Finsupp.single e.1 e.2 κ).sum := by
      rw [oneList, ← Finsupp.applyAddHom_apply, map_list_sum, List.map_map]
      rfl
    rw [h6]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_eq_of_ne (h5 e he).symm
  obtain ⟨e, he, rfl⟩ := h4
  exact hl.digit e he

end QED.FourLoop.TraceModel

end
