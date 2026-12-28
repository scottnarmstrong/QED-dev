/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTable
public import QED.DimReg.GaussCert.MoveRows

/-!
# Changes of the loop momenta as templates of a certificate by labels

In a certificate by labels a relation is a fixed list of terms, its template. The label of a term
is the seed plus a shift, or the image of the seed plus a shift. For a leaf `l` of a change `M` the
image of the seed `κ` is `M.im N κ`, the label with the powers of the lines, and the terms are

* the label itself, that is the seed plus `M.F - 16 ^ N`, with the word `l.a`;
* for each `(e, a)` in `l.words` the image minus `e`, with the word `a`.

Terms with the coefficient zero are left out. For a symmetry one of the labels in the second group
can be the label itself. The template then has two terms with this label, and `Leaf.terms` has one.

* `MoveMap.im_lt`: the range of a seed and of its image;
* `MoveMap.relF_eq`: **the template is the relation, at every accepted seed**;
* `MoveMap.sum_eq`: the same with descriptions of the terms, as in a table of terms;
* `Leaf.words_spec`: the lowerings and the words are in the range that the certificates need.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

open Finset
open QED.Algebra.RowCert
open QED.Algebra.CompactCert (dgt force_eq)

/-- The image of a seed: the label with the powers of the lines and with the second family. -/
def MoveMap.im (M : MoveMap) (N κ : ℕ) : ℕ := shiftDigs M.C κ M.G - 16 ^ N

/-- The lowerings and the words of a list of terms, without the coefficients that are zero. -/
def wordsT : Terms → List (ℕ × ℕ)
  | .nil => []
  | .lin e a r => if a = zeroW then wordsT r else (e, a) :: wordsT r
  | .pw _ _ _ r => wordsT r

/-- The lowerings and the words of the terms of the expansion, without the coefficients that are
zero. -/
def Leaf.words (l : Leaf) : List (ℕ × ℕ) := wordsT (.lin l.e l.a' l.t)

/-- The polynomials of the labels `c - e`. -/
noncomputable def lowF (c : ℕ) (L : List (ℕ × ℕ)) : ℕ →₀ Pol2 :=
  (L.map fun u => Finsupp.single (c - u.1) (wordPol u.2)).sum

theorem lowF_lin (c e a : ℕ) (r : Terms) : lowF c (wordsT (.lin e a r)) =
    Finsupp.single (c - e) (wordPol a) + lowF c (wordsT r) := by
  rw [wordsT]
  split_ifs with h
  · rw [h, wordPol_zeroW, Finsupp.single_zero, zero_add]
  · rw [lowF, List.map_cons, List.sum_cons, lowF]

theorem wordPol_wordZ {x y : ℤ} (h : smallZ x y = true) :
    wordPol (wordZ x y) = (x : Pol2) + (y : Pol2) * px := by
  obtain ⟨h1, h2, h3⟩ := wordZ_spec h
  rw [wordPol, h1, h2, h3]
  simp

/-- The terms with the shifts `b - e` have the labels `c - e`. -/
theorem from_lowF {e U κ b c : ℕ} (hb : b + κ = U + c) (hκ : κ < U) :
    ∀ {T : List (ℕ × ℤ × ℤ)} {t : Terms}, sameT e T t = true → (∀ u ∈ T, u.1 ≤ c) →
      ((Terms.from b t).list.map fun s => Finsupp.single (κ + s.1 - U) s.2).sum =
        lowF c (wordsT t)
  | [], t, h, _ => by
    cases t with
    | nil => rfl
    | lin => exact absurd h Bool.false_ne_true
    | pw => exact absurd h Bool.false_ne_true
  | u :: T, t, h, hT => by
    have hT' : ∀ v ∈ T, v.1 ≤ c := fun v hv => hT v (List.mem_cons_of_mem _ hv)
    rcases sameT_cons h with ⟨-, h2⟩ | ⟨-, -, r, h3, rfl⟩
    · exact from_lowF hb hκ h2 hT'
    · have h1 := hT u List.mem_cons_self
      have h4 : (Terms.from b (.lin u.1 (wordZ (-u.2.1) (-u.2.2)) r)).list =
        (b - u.1, wordPol (wordZ (-u.2.1) (-u.2.2))) :: (Terms.from b r).list := rfl
      rw [h4, List.map_cons, List.sum_cons, from_lowF hb hκ h3 hT', lowF_lin,
        show κ + (b - u.1) - U = c - u.1 by omega]

section Main

variable {P : Prob} {N Nl B : ℕ} {fr : Bool} {m : Chg} {M : MoveMap} {l : Leaf} {κ : ℕ}

/-- The image of a seed is the label with the powers of the lines. -/
theorem LeafAt.im_eq {T : List (ℕ × ℤ × ℤ)} (h : LeafAt P N Nl B fr m M l κ T) :
    M.im N κ = m.base N (κ + m.k * 16 ^ N) := by
  have h1 : shiftDigs M.C κ M.G - κ + κ = _ := h.b
  have h2 := h.lt
  rw [MoveMap.im]
  omega

theorem LeafAt.list_eq {T : List (ℕ × ℤ × ℤ)} (h : LeafAt P N Nl B fr m M l κ T) :
    ((l.terms M.F M.C M.G κ).list.map fun s => Finsupp.single (κ + s.1 - 16 ^ N) s.2).sum =
      Finsupp.single (κ + (M.F - 16 ^ N)) (wordPol l.a) + lowF (M.im N κ) l.words := by
  have hb := h.b
  have hlt := h.lt
  have hc := h.im_eq
  have hF : κ + M.F - 16 ^ N = κ + (M.F - 16 ^ N) := by
    refine Nat.add_sub_assoc ?_ κ
    rw [h.F, add_mul, one_mul]
    exact Nat.le_add_left _ _
  have hF' : 16 ^ N ≤ M.F := by
    rw [h.F, add_mul, one_mul]
    exact Nat.le_add_left _ _
  rw [← hc] at hb
  rw [Leaf.terms_eq, Leaf.words, lowF_lin]
  generalize Nat.sub (shiftDigs M.C κ M.G) κ = b at hb ⊢
  have h1 := from_lowF hb hlt h.ok.same fun u hu => hc ▸ (h.labs u hu).1
  split_ifs with h2
  · have h3 : wordPol l.a'' = wordPol l.a + wordPol l.a' := by
      rw [h.a'', h.a, h.ok.word, wordPol_wordZ h.small', wordPol_wordZ h.small,
        wordPol_wordZ h.ok.small]
      push_cast
      ring
    rw [Terms.list, List.map_cons, List.sum_cons, h1, hF, h3, Finsupp.single_add, add_assoc,
      show M.im N κ - l.e = κ + (M.F - 16 ^ N) by omega]
  · rw [Terms.list, Terms.list, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h1, hF]
    congr 2
    -- the coefficient is zero, or the lowering occurs in the expansion
    by_cases h5 : ∃ u ∈ T, u.1 = l.e
    · obtain ⟨u, hu, h6⟩ := h5
      have h7 := (h.labs u hu).1
      rw [← hc, h6] at h7
      change Finsupp.single (κ + (b - l.e) - 16 ^ N) _ = _
      rw [show κ + (b - l.e) - 16 ^ N = M.im N κ - l.e by omega]
    · have h6 : l.a' = zeroW := by
        rw [h.ok.word, selfT_zero fun u hu h6 => h5 ⟨u, hu, h6⟩]
        exact wordZ_zero
      rw [h6, wordPol_zeroW, Finsupp.single_zero, Finsupp.single_zero]

/-- The range of an accepted seed and of its image. -/
theorem MoveMap.im_lt (h : P.ChgOk m) (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hNl : (P.sec m.k).N = Nl) (hNl' : (P.sec m.k').N = Nl) (hM : M.ok N B fr m = true)
    (hl : l.ok N fr m.D M.c m.fs = true) (hκ : l.c.ok (4 * N) κ = true) :
    κ < 16 ^ N ∧ M.im N κ < B * 16 ^ N := by
  obtain ⟨T, h1⟩ := M.leafAt h hK hK' hNl hNl' hM hl hκ
  refine ⟨h1.lt, ?_⟩
  simp only [MoveMap.ok, Bool.and_eq_true, Nat.blt_eq] at hM
  rw [h1.im_eq, ← Nat.div_lt_iff_lt_mul (by positivity), m.base_div]
  exact hM.2.1

/-- **The template is the relation**, at every accepted seed. -/
theorem MoveMap.relF_eq (h : P.ChgOk m) (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hNl : (P.sec m.k).N = Nl) (hNl' : (P.sec m.k').N = Nl) (hM : M.ok N B fr m = true)
    (hl : l.ok N fr m.D M.c m.fs = true) (hκ : l.c.ok (4 * N) κ = true) {S : Sys} {j : ℕ}
    (hU : S.U = 16 ^ N) (hS : S.T j κ = l.terms M.F M.C M.G κ) :
    relF S j κ =
      Finsupp.single (κ + (M.F - 16 ^ N)) (wordPol l.a) + lowF (M.im N κ) l.words := by
  obtain ⟨T, h1⟩ := M.leafAt h hK hK' hNl hNl' hM hl hκ
  rw [relF, hU, hS, h1.list_eq]

/-- **The descriptions `td` of the terms of the leaf give the relation** at every accepted seed. -/
theorem MoveMap.sum_eq (h : P.ChgOk m) (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hNl : (P.sec m.k).N = Nl) (hNl' : (P.sec m.k').N = Nl) (hM : M.ok N B fr m = true)
    (hl : l.ok N fr m.D M.c m.fs = true) (hκ : l.c.ok (4 * N) κ = true) {S : Sys} {j : ℕ}
    (hU : S.U = 16 ^ N) (hS : S.T j κ = l.terms M.F M.C M.G κ) {td : ℕ → TermD}
    (h0 : (td 0).img = false ∧ (td 0).sh = ((M.F - 16 ^ N : ℕ) : ℤ) ∧ (td 0).pol κ = wordPol l.a)
    (h1 : ∀ (i : ℕ) (hi : i < l.words.length), (td (i + 1)).img = true ∧
      (td (i + 1)).sh = -((l.words[i]).1 : ℤ) ∧ (td (i + 1)).pol κ = wordPol (l.words[i]).2) :
    ∑ i ∈ range (l.words.length + 1),
      Finsupp.single ((td i).lab κ (M.im N κ)) ((td i).pol κ) = relF S j κ := by
  rw [M.relF_eq h hK hK' hNl hNl' hM hl hκ hU hS, sum_range_succ', add_comm]
  congr 1
  · rw [TermD.lab, h0.1, h0.2.1, h0.2.2, ite_eq_right Bool.false_ne_true, ← Nat.cast_add,
      Int.toNat_natCast]
  · rw [lowF, list_sum_range _ (0, 0)]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨h3, h4, h5⟩ := h1 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, TermD.lab, h3,
      h4, h5, ite_eq_left rfl]
    congr 1
    omega

/-- A property of the lowerings and the words of the terms of a leaf. -/
theorem wordsT_spec {e : ℕ} {G : ℕ → ℕ → Prop} : ∀ {T : List (ℕ × ℤ × ℤ)} {t : Terms},
    sameT e T t = true → (∀ u ∈ T, smallZ (-u.2.1) (-u.2.2) = true →
      G u.1 (wordZ (-u.2.1) (-u.2.2))) → ∀ v ∈ wordsT t, G v.1 v.2
  | [], t, h, _ => by
    cases t with
    | nil => exact fun v hv => absurd hv List.not_mem_nil
    | lin => exact absurd h Bool.false_ne_true
    | pw => exact absurd h Bool.false_ne_true
  | u :: T, t, h, hT => by
    have hT' := fun w hw => hT w (List.mem_cons_of_mem _ hw)
    rcases sameT_cons h with ⟨-, h2⟩ | ⟨-, h2, r, h3, rfl⟩
    · exact wordsT_spec h2 hT'
    · have ih := wordsT_spec h3 hT'
      rw [wordsT]
      split_ifs
      · exact ih
      · exact fun v hv => (List.mem_cons.1 hv).elim (fun h4 => h4 ▸ hT u List.mem_cons_self h2)
          (ih v)

/-- **The lowerings and the words of a leaf**: the lowerings are below `16 ^ N`, the words are
those of coefficients `x + y t`, and `y = 0` if `fr` is `false`. -/
theorem Leaf.words_spec (h : P.ChgOk m) (hK : (P.sec m.k).K = N) (hK' : (P.sec m.k').K = N)
    (hM : M.ok N B fr m = true) (hl : l.ok N fr m.D M.c m.fs = true) :
    ∀ v ∈ l.words, v.1 < 16 ^ N ∧
      ∃ x y : ℤ, smallZ x y = true ∧ v.2 = wordZ x y ∧ (fr = true ∨ y = 0) := by
  simp only [MoveMap.ok, Bool.and_eq_true] at hM
  rw [LineC.eq_of_same hM.2.2.2.2.2.2.1] at hl
  simp only [Leaf.ok, force_eq, Bool.and_eq_true, Nat.ble_eq] at hl
  obtain ⟨l1, -, l3, -, -, -, l7⟩ := hl
  obtain ⟨-, hw0⟩ := DigC.fit_sound l1 l3
  obtain ⟨T, hT⟩ := termsOk l7
  have hw0' : ∀ a ∈ m.ls.map Prod.fst, dgt l.w a = 0 := fun a ha => by
    obtain ⟨w, h2, rfl⟩ := List.mem_map.1 ha
    refine hw0 _ ((h.line w h2).1.trans_le ?_) ha
    rw [← hK]
    exact Nat.le_add_right _ _
  have hkeys := (P.expn_keys (t := 0) h hw0' (by rw [hK]; omega)).2
  rw [hK, hK'] at hkeys
  have hlow : ∀ u ∈ T, u.1 < 16 ^ N := hT.mem (fun e => e < 16 ^ N) fun u hu => by
    have := (hkeys u hu).2
    rw [pow_succ'] at this
    omega
  have hfree : ∀ u ∈ T, fr = true ∨ -u.2.2 = 0 := fun u hu =>
    (hT.free u hu).imp_right neg_eq_zero.2
  have h1 := wordsT_spec (G := fun e a => e < 16 ^ N ∧ ∃ x y : ℤ, smallZ x y = true ∧
    a = wordZ x y ∧ (fr = true ∨ y = 0)) hT.same fun u hu hs =>
      ⟨hlow u hu, _, _, hs, rfl, hfree u hu⟩
  rw [Leaf.words, wordsT]
  split_ifs with h2
  · exact h1
  · refine fun v hv => (List.mem_cons.1 hv).elim (fun h4 => ?_) (h1 v)
    subst h4
    refine ⟨?_, _, _, hT.small, hT.word, ?_⟩
    · change l.e < 16 ^ N
      by_contra h5
      refine h2 ?_
      rw [hT.word, selfT_zero fun u hu h6 => h5 (by rw [← h6]; exact hlow u hu)]
      exact wordZ_zero
    · cases fr with
      | true => exact .inl rfl
      | false =>
        exact .inr (neg_eq_zero.2 (selfT_snd fun u hu =>
          (hT.free u hu).resolve_left Bool.false_ne_true))

end Main

end QED.DimReg.GaussCert
