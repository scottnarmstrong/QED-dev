/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveExpansion

/-!
# Move Expansion Comparison

Compares the packed product of the forms with the expansion used by the row checker.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

/-- Sums the coefficients of the packed terms with the given key. -/
def bucket (l : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (l.map fun u => if u.1 = k then u.2 else 0).sum

private theorem bucket_filter (l : List (ℕ × ℤ)) (k : ℕ) :
    bucket l k = ((l.filter fun u => u.1 == k).map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases he : u.1 = k <;>
      simp [bucket, he, show (l.map fun u => if u.1 = k then u.2 else 0).sum =
        ((l.filter fun u => u.1 == k).map Prod.snd).sum from ih]

private theorem fcoef_bucket (l : List (ℕ × ℤ)) (k : ℕ) : fcoef l k = bucket l k := by
  unfold fcoef lsum bucket
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  by_cases h : u.1 = k
  · simp [h]
  · have hb : Nat.beq u.1 k = false := Bool.eq_false_iff.mpr fun ht => h (Nat.beq_eq.mp ht)
    simp [hb, h]

private theorem grouped_sum {R : Type*} [Ring R] (l : List (ℕ × ℤ)) (n : ℕ)
    (K : ℕ → ℕ) (hK : Function.Injective K) (F : ℕ → R)
    (hl : ∀ u ∈ l, ∃ i < n, u.1 = K i) :
    (l.map fun u => (u.2 : R) * F u.1).sum = ∑ i ∈ range n, (bucket l (K i) : R) * F (K i) := by
  induction l with
  | nil => simp [bucket]
  | cons u l ih =>
    obtain ⟨j, hj, h⟩ := hl u List.mem_cons_self
    have he (i : ℕ) : bucket (u :: l) (K i) =
        (if i = j then u.2 else 0) + bucket l (K i) := by
      simp only [bucket, List.map_cons, List.sum_cons, h, hK.eq_iff, eq_comm (a := j)]
    simp only [List.map_cons, List.sum_cons, he, Int.cast_add, add_mul, sum_add_distrib,
      ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)), h]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp [hj]

/-- Combines adjacent terms where the packed expansion contains the same key. -/
private def collapse (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.map fun u => (keyI (u.1 - 1), u.2)

private theorem bucket_collapse (l : List (ℕ × ℤ)) (i : ℕ) :
    bucket (collapse l) (keyI i) = if i = 0 then fcoef l 0 + fcoef l 1 else fcoef l (i + 1) := by
  simp only [fcoef_bucket]
  by_cases he : i = 0
  · subst i
    simp only []
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [collapse, bucket, List.map_cons, List.map_map, List.sum_cons,
        keyI_inj.eq_iff] at ih ⊢
      rw [ih]
      split_ifs <;> omega
  · rw [ite_eq_right he]
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [collapse, bucket, List.map_cons, List.map_map, List.sum_cons,
        keyI_inj.eq_iff] at ih ⊢
      rw [ih]
      split_ifs <;> omega

private theorem keyI_wordKey (i : ℕ) : wordKey (keyI i) = unitKey i := by
  rw [keyI_eq, wordKey]
  omega

private theorem keyMon_form {j : ℕ} (hj : j < 16) :
    keyMon 14 1 (formKey j) = keyPoly (wordKey (keyI (j - 1))) := by
  rw [keyI_wordKey]
  rcases j with _ | _ | b
  · rw [show formKey 0 = 0 by rfl, keyMon_zero, show unitKey (0 - 1) = 0 by rfl, keyPoly_zero]
  · rw [show formKey 1 = 16 ^ 0 by rfl, keyMon_pow (by decide : 0 ≤ 14),
      show unitKey (1 - 1) = 0 by rfl, keyPoly_zero]
    simp [digVar]
  · change keyMon 14 1 (16 ^ (b + 1)) = keyPoly (unitKey (b + 1))
    have hb : b < 14 := by omega
    rw [keyMon_pow (by omega : b + 1 ≤ 14), keyPoly_var hb]
    simp [digVar, hb]

private theorem formPoly_eval {M : Mv} {f0 a : ℕ} (hM : M.ok f0 = true) (ha : a < 14) :
    formPoly (M.fs.getD a []) = evalL 14 1 (M.m.fs.getD a []) := by
  obtain ⟨_, hkeys, hslow, hcoeff⟩ := checked_form hM ha
  let g := (M.m.form a).2
  let f := M.fs.getD a []
  let F := fun k => keyPoly (wordKey k)
  have hf : ∀ u ∈ f.map Ft.kc, ∃ i < 15, u.1 = keyI i := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hkeys v hv
  have hg : ∀ u ∈ collapse g, ∃ i < 15, u.1 = keyI i := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact ⟨v.1 - 1, by have := hslow v hv; omega, rfl⟩
  have H : (∑ i ∈ range 15, (bucket (f.map Ft.kc) (keyI i) : MvPolynomial (Fin 14) ℝ) * F (keyI i))
    =
      ∑ i ∈ range 15, (bucket (collapse g) (keyI i) : MvPolynomial (Fin 14) ℝ) * F (keyI i) := by
    apply sum_congr rfl
    intro i hi
    rw [bucket_collapse, bucket_filter, hcoeff i (mem_range.mp hi)]
  have hmap : (f.map fun u => (u.kc.2 : MvPolynomial (Fin 14) ℝ) * keyPoly (stepKey u)) =
      (f.map Ft.kc).map (fun u => (u.2 : MvPolynomial (Fin 14) ℝ) * F u.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  change formPoly f = _
  rw [formPoly, hmap, grouped_sum _ _ _ keyI_inj _ hf, H, ← grouped_sum _ _ _ keyI_inj _ hg,
    fs_getD, evalL]
  rw [collapse, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply, F]
  rw [keyMon_form (hslow u hu), map_intCast]

private theorem prod_counts {R : Type*} [CommMonoid R] {is : List ℕ} {n : ℕ} (F : ℕ → R)
    (hi : ∀ a ∈ is, a < n) : (is.map F).prod = ∏ a ∈ range n, F a ^ is.count a := by
  induction is with
  | nil => simp
  | cons a is ih =>
    simp only [List.map_cons, List.prod_cons, ih (fun i h => hi i (List.mem_cons_of_mem _ h))]
    have he (i : ℕ) : (a :: is).count i = (if i = a then 1 else 0) + is.count i := by
      by_cases h : i = a
      · subst i; simp [Nat.add_comm]
      · simp [h, Ne.symm h]
    simp only [he, pow_add, prod_mul_distrib, apply_ite, pow_one, pow_zero]
    rw [prod_ite_eq' _ _ _, ite_eq_left (mem_range.mpr (hi a List.mem_cons_self))]

/-- Shows that the two constructions give the same expansion after collecting coefficients. -/
theorem expansions_equal {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true) {is : List ℕ}
    (hi : ∀ a ∈ is, a < 14) (hl : is.length ≤ 6)
    (hs : ∀ a ∈ is, a < M.m.fs.length) :
    wordSum (expT M.fs is) keyPoly = evalL 14 1 (expn M.m.fs (wOf is)) := by
  have hd : digSum M.m.fs.length (wOf is) = is.length := by
    rw [digSum_eq, Fin.sum_univ_eq_sum_range]
    simp only [wOf_digit hi hl]
    exact sum_counts hs
  have he : ∀ a < M.m.fs.length, dgt (wOf is) a ≠ 0 → IsForm 14 (M.m.fs.getD a []) := by
    intro a _ ha
    have hm : a ∈ is := by
      by_contra hn
      exact ha ((wOf_digit hi hl a).trans (List.count_eq_zero_of_not_mem hn))
    obtain ⟨_, _, hb, _⟩ := checked_form hM (hi a hm)
    rw [fs_getD]
    intro u hu
    obtain ⟨⟨i, c⟩, hv, rfl⟩ := List.mem_map.mp hu
    have h := hb (i, c) hv
    cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, by omega, rfl⟩
  rw [(expn_eval (K := 14) (t := 1) _ _ he (by omega)).1, (expT_correct hM is hi hl).2.2]
  simp only [wOf_digit hi hl]
  rw [← prod_counts _ hs]
  apply congrArg List.prod
  exact List.map_congr_left fun a ha => formPoly_eval hM (hi a ha)

end QED.FourLoop.GroupV.Relations.MoveTestProof
