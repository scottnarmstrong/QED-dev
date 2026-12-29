/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveKeys

/-!
# Move Expansion

Interprets the packed expansion of a product of forms as a multivariate polynomial.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

private theorem nthL_eq {α : Type} (l : List (List α)) (i : ℕ) : nthL l i = l.getD i [] := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => exact (ih []).trans (by rw [List.getD_nil, List.getD_nil])
    | cons a l => exact ih l

/-- A form that passes the check has the stated expansion as a polynomial in the variables. -/
theorem checked_form {M : Mv} {f0 a : ℕ} (h : M.ok f0 = true) (ha : a < 14) :
    let f := M.fs.getD a []
    let g := (M.m.form a).2
    formMass f ≤ 40 ∧
    (∀ u ∈ f, ∃ i < 15, u.kc.1 = keyI i) ∧
    (∀ u ∈ g, u.1 < 16) ∧
    (∀ i < 15, (((f.map Ft.kc).filter fun u => u.1 == keyI i).map Prod.snd).sum =
      if i = 0 then fcoef g 0 + fcoef g 1 else fcoef g (i + 1)) := by
  have hb : ((List.range 14).all fun a => (M.m.form a).2.all fun u => decide (u.1 < 16))
    = true := by
    simp only [Mv.ok, Bool.and_eq_true] at h
    tauto
  have hf : ((List.range 14).all fun a =>
      let f := (M.fs.getD a []).map Ft.kc
      let g := (M.m.form a).2
      decide ((f.map Prod.fst).Pairwise (· < ·)) &&
      (f.all fun u => (List.range 15).any fun i => decide (u.1 = keyI i)) &&
      decide ((f.map fun u => u.2.natAbs).sum ≤ 40) &&
      (List.range 15).all fun i => decide (((f.filter fun u => u.1 == keyI i).map Prod.snd).sum =
        if i = 0 then fcoef g 0 + fcoef g 1 else fcoef g (i + 1))) = true := by
    simp only [Mv.ok, Bool.and_eq_true] at h
    tauto
  have H := List.all_eq_true.mp hf a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.map_map] at H
  refine ⟨H.1.2, ?_, ?_, H.2⟩
  · intro u hu
    exact H.1.1.2 _ (List.mem_map_of_mem hu)
  · intro u hu
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb a (List.mem_range.mpr ha))
      u hu)

/-- Interprets a list of packed terms as a polynomial in fourteen variables. -/
noncomputable def formPoly (f : List Ft) : MvPolynomial (Fin 14) ℝ :=
  (f.map fun u => (u.kc.2 : MvPolynomial (Fin 14) ℝ) * keyPoly (stepKey u)).sum

private theorem wordSum_factor {R : Type*} [CommRing R] (l : List ℕ) (F : ℕ → R) (c : R) :
    wordSum l (fun k => c * F k) = c * wordSum l F := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [wordSum_cons, ih]; ring

private theorem wordSum_congr {R : Type*} [Ring R] (l : List ℕ) {F G : ℕ → R}
    (h : ∀ x ∈ l, F (wordKey x) = G (wordKey x)) : wordSum l F = wordSum l G := by
  unfold wordSum
  exact congrArg List.sum (List.map_congr_left fun x hx => by rw [h x hx])

/-- Interprets the packed expansion as the product of the corresponding form polynomials. -/
theorem expT_correct {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true) (is : List ℕ)
    (hi : ∀ i ∈ is, i < 14) (hl : is.length ≤ 6) :
    mass (expT M.fs is) ≤ 40 ^ is.length ∧
    GoodKeys (SmallKey is.length) (expT M.fs is) ∧
    wordSum (expT M.fs is) keyPoly = (is.map (fun a => formPoly (M.fs.getD a []))).prod := by
  induction is with
  | nil =>
    have he : expT M.fs [] = [word 0 1 0] := rfl
    obtain ⟨hk, hp, hn⟩ := word_digits 0 1 0 (by decide) (by decide)
    simp only [he, mass_cons, mass_nil, wordMass, hp, hn, wordCoeff, wordSum_cons, wordSum_nil,
      hk, keyPoly_zero, goodKeys_cons, List.length_nil, List.map_nil, List.prod_nil, pow_zero]
    exact ⟨by decide, ⟨⟨[], by decide, by simp, rfl⟩, by simp [GoodKeys]⟩, by simp⟩
  | cons a is ih =>
    have hl' : is.length < 6 := by simp only [List.length_cons] at hl; omega
    obtain ⟨hm, hkeys, hval⟩ := ih (fun i hi' => hi i (List.mem_cons_of_mem _ hi')) hl'.le
    let f := M.fs.getD a []
    let E := expT M.fs is
    obtain ⟨hf, hs, _, _⟩ := checked_form hM (hi a List.mem_cons_self)
    have hb : formMass f * mass E ≤ 40 ^ (is.length + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul hf hm
    have hsmall : formMass f * mass E < 4294967296 :=
      hb.trans_lt ((Nat.pow_le_pow_right (by decide : 0 < (40 : ℕ)) hl).trans_lt (by decide))
    have halign (u : Ft) (hu : u ∈ f) : Aligned u := by
      obtain ⟨i, _, h⟩ := hs u hu
      exact (step_aligned h).2
    have hstep (u : Ft) (hu : u ∈ f) : GoodKeys (fun k => SmallKey (is.length + 1) (k + stepKey u))
      E := by
      obtain ⟨i, hlt, h⟩ := hs u hu
      rw [(step_aligned h).1]
      exact fun x hx => smallKey_step (hkeys x hx) hlt
    have hexp : expT M.fs (a :: is) = mulT f E := by
      change mulT (nthL M.fs a) E = _
      rw [nthL_eq]
    rw [hexp]
    obtain ⟨hm', hval', hk'⟩ := mulT_correct (SmallKey (is.length + 1))
      keyPoly f E halign hsmall hstep
    refine ⟨hm'.trans_le hb, hk', ?_⟩
    rw [hval', List.map_cons, List.prod_cons, ← hval]
    have he : (f.map fun u => (u.kc.2 : MvPolynomial (Fin 14) ℝ) *
        wordSum E (fun k => keyPoly (k + stepKey u))) =
        f.map (fun u => ((u.kc.2 : MvPolynomial (Fin 14) ℝ) * keyPoly (stepKey u)) *
          wordSum E keyPoly) := by
      apply List.map_congr_left
      intro u hu
      obtain ⟨i, hlt, h⟩ := hs u hu
      rw [(step_aligned h).1]
      have hw := wordSum_congr E (F := fun k => keyPoly (k + unitKey i))
        (G := fun k => keyPoly (unitKey i) * keyPoly k)
        (fun x hx => keyPoly_step hl' (hkeys x hx) hlt)
      rw [hw, wordSum_factor, mul_assoc]
    rw [he, formPoly, List.sum_map_mul_right]

end QED.FourLoop.GroupV.Relations.MoveTestProof
