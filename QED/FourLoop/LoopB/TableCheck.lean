/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableBare
public import QED.FourLoop.SetFour.TraceSum

/-!
# The checked sum of the lists of the group IV(b)

* `bareParts`: the lists of a group with the coefficients `d - 3` and `d - 1`;
* `slope_lt`: the derivative of the labels without inner photon has labels with fourteen digits;
* `merged`: a successful check for each group gives merged lists;
* `bareAt_re_packed`: **the combination of values is the value of the packed target**, if the checks
  succeed and the lists are those of the words.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel (Tab Tabs)
open QED.FourLoop.TraceModel QED.FourLoop.LoopB.Link
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopB.Table

/-- The lists of the words with inner photon times `d - 3`, and the derivative of the lists of the
words without inner photon times `d - 1`. -/
def bareParts (n m : ℕ) (two : Fin 3 → Tabs) (one : Tabs) : Parts :=
  .plain (.mk false 1 [3]) n (two 0) <| .plain (.mk false 1 [3]) n (two 1) <|
  .plain (.mk false 1 [3]) n (two 2) <| .deriv (.mk false 1 [1]) 6 9 10 m one .nil

theorem terms_bareParts (n m : ℕ) (two : Fin 3 → Tabs) (one : Tabs) :
    combine (bareParts n m two one).terms =
      scale (Polynomial.X - 3) (∑ E, sumLabels (two E)) +
        scale (Polynomial.X - 1) (slope 6 9 10 (sumLabels one)) := by
  have h1 : (Coef.mk false 1 [3]).poly = Polynomial.X - 3 := by simp [Coef.poly]
  have h2 : (Coef.mk false 1 [1]).poly = Polynomial.X - 1 := by simp [Coef.poly]
  have h : (bareParts n m two one).terms =
      [((Coef.mk false 1 [3]).poly, sumLabels (two 0)),
       ((Coef.mk false 1 [3]).poly, sumLabels (two 1)),
       ((Coef.mk false 1 [3]).poly, sumLabels (two 2)),
       ((Coef.mk false 1 [1]).poly, slope 6 9 10 (sumLabels one))] := rfl
  rw [h, h1, h2]
  simp only [combine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_three, map_add, add_assoc]

/-- **The labels of the derivative have fourteen digits.** -/
theorem slope_lt {L : ℕ →₀ Polynomial ℤ} (hL : ∀ κ ∈ L.support, OneLabel κ) (κ : ℕ)
    (h : slope 6 9 10 L κ ≠ 0) : κ < 16 ^ 14 := by
  classical
  have h1 : κ ∈ (slope 6 9 10 L).support := Finsupp.mem_support_iff.2 h
  rw [slope, Finsupp.sum] at h1
  obtain ⟨κ', hκ', h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h1)
  have ho := hL κ' hκ'
  set r := κ' % 2 ^ 60 with hr
  have hr0 : r < 16 ^ 14 := lt_of_dgt (by rw [hr]; exact Nat.mod_lt _ (by norm_num))
    (by rw [hr, dgt_mod κ' (by omega), ho.zero])
  have hlt (i : Fin 14) (hi : topOne i = 3) : r + 16 ^ i.val < 16 ^ 14 := by
    have h3 : dgt κ' i ≤ topOne i + 6 := ho.under i
    have h4 : dgt r i ≤ 14 := by rw [hr, dgt_mod κ' (by omega)]; omega
    refine lt_of_dgt ?_ ?_
    · have : 16 ^ i.val ≤ 16 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [QED.DimReg.GaussCert.dgt_add h4, hr, dgt_mod κ' (by omega), ho.zero,
        ite_eq_right (by omega)]
  by_contra h3
  refine Finsupp.mem_support_iff.1 h2 ?_
  have h4 (r : ℕ) (hr : r < 16 ^ 14) (P : Polynomial ℤ) : Finsupp.single r P κ = 0 :=
    Finsupp.single_eq_of_ne fun e => h3 (e ▸ hr)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply]
  rw [h4 (r + 16 ^ 6) (hlt 6 rfl), h4 (r + 16 ^ 9) (hlt 9 rfl), h4 (r + 16 ^ 10) (hlt 10 rfl),
    h4 _ hr0]
  simp

/-- **A successful check for each group gives the merged lists.** The group `g` has the family
`(l.get g).1` and the packed target `(l.get g).2`. -/
theorem merged {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14})
    {l : List (ℕ × Tab)}
    {two : Fin 3 → Fin l.length → Tabs} {one : Fin l.length → Tabs} {n m : ℕ}
    (hf : ∀ g E, two E g = .nil ∨ (l.get g).1 = famOf E)
    (hf1 : ∀ g, one g = .nil ∨ (l.get g).1 = 4)
    (h2 : ∀ g E, ∀ κ ∈ (sumLabels (two E g)).support, κ < 16 ^ 14 ∧ Under (top E) κ)
    (h1 : ∀ g, ∀ κ ∈ (sumLabels (one g)).support, OneLabel κ)
    (h : ∀ g, checkParts (o (l.get g).1) (bareParts n m (fun E => two E g) (one g)) 1
      (l.get g).2 = true) :
    Merged Finset.univ (fun g => (l.get g).1) (fun E g => sumLabels (two E g))
      (fun g => sumLabels (one g)) fun g => labels (l.get g).2 where
  two_fam g _ E := (hf g E).imp (fun h => by rw [h]; rfl) id
  one_fam g _ := (hf1 g).imp (fun h => by rw [h]; rfl) id
  two_label g _ E := h2 g E
  one_label g _ := h1 g
  eq g _ := by
    have h3 : (bareParts n m (fun E => two E g) (one g)).Ok :=
      ⟨⟨by norm_num, slope_lt (h1 g)⟩, trivial⟩
    have h4 := checkParts_eq (ho _) h3 (h g)
    rw [terms_bareParts, scale_eq, scale_eq, scale_eq, back_eq] at h4
    rw [h4]
    ext1 κ
    simp

/-- **The combination of values** is the value of the packed target. -/
theorem bareAt_re_packed {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14})
    {l : List (ℕ × Tab)}
    {two : Fin 3 → Fin l.length → Tabs} {one : Fin l.length → Tabs} {n m : ℕ} {d : ℝ} (hd : d ≠ 3)
    (hf : ∀ g E, two E g = .nil ∨ (l.get g).1 = famOf E)
    (hf1 : ∀ g, one g = .nil ∨ (l.get g).1 = 4)
    (h2 : ∀ g E, ∀ κ ∈ (sumLabels (two E g)).support, κ < 16 ^ 14 ∧ Under (top E) κ)
    (h1 : ∀ g, ∀ κ ∈ (sumLabels (one g)).support, OneLabel κ)
    (h : ∀ g, checkParts (o (l.get g).1) (bareParts n m (fun E => two E g) (one g)) 1
      (l.get g).2 = true)
    (ht : ∀ E, IsTwo E d (∑ g, sumLabels (two E g))) (hs : IsOne d (∑ g, sumLabels (one g))) :
    (bareAt d 1).re = factor / (d - 3) *
      (QED.Algebra.RowCert.sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget l)).re := by
  rw [bareAt_eq hd (merged ho hf hf1 h2 h1 h) ht hs, Complex.re_ofReal_mul, sideVal_packTarget]

end QED.FourLoop.LoopB.Table

end

end
