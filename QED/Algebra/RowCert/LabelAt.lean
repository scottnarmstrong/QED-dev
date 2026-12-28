/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelNull
public import QED.Algebra.RowCert.LabelOrders

/-!
# Reductions modulo another power than the number of orders of the multipliers

In `ReducesIn` the box `P` gives the polynomials of the multipliers and also the power `y^E` of the
remainder. Here the remainder has a power `y^r` of its own. So the multipliers can have more orders
in the second variable than the remainder has, or fewer. The labels of the remainder satisfy a
condition `C`; it is not stated where these labels come from.

* `ReducesAt`: the statement;
* `LabelTestAt`: what the test of a sum has to give;
* `reducesAt_of_labels`, `reducesAt_of_terms`, `reducesAt_of_pieces`, `reducesAt_of_tables`,
  `reducesAt_of_label_blocks`: the theorems `reduces_of_labels` and so on, with the power `y^r`;
* `labelTestAt_orders`: the test for multipliers with `e` orders, in a box with `e + 1` orders. The
  polynomial of a label is zero, or it is a multiple of `y^r` and the label satisfies a condition.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq force force_eq)
open ByLabel (Kn Labs Term R0 R20)

/-- **The blocks are reduced to zero modulo `y^r`**, and each label of the remainder satisfies
`C`. -/
def ReducesAt (P : Box) (S : Sys) (r : ℕ) (C : ℕ → Prop) (l : ℕ → List (ℕ × Side))
    (m : ℕ) : Prop :=
  ∀ G : ℕ → Prop, S.FitsAt P G → (∀ i < m, ∀ b ∈ l i, ∀ u ∈ b.2, G u.1) →
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, C L) ∧
      ∀ (I : ℕ → ℂ) (x y : ℂ), S.Sound G I x y →
        ∑ i ∈ Finset.range m, sidesVal P I x y (l i) =
          y ^ r * f.sum fun L p => ev x y p * I L

/-- **What the test of a sum has to give**: the polynomial of an accepted label is a multiple of
`y^r`, and the label satisfies `D` if the polynomial is not zero. The stored labels are larger
by `c`. -/
def LabelTestAt (P Q : Box) (r : ℕ) (S : Sys) (l : ℕ → List (ℕ × Side)) (m c : ℕ)
    (isZ : ℕ → ℕ → Bool) (D : ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (s κ g : ℕ → ℕ), (∀ j < n, S.ok (s j) (κ j) = true) → ∀ L < 2 ^ 64, ∀ v,
    isZ (c + L) v = true →
      IsNum P v (totalF Q S l m (range n) s κ (fun j => Q.pol (g j)) L) →
        py ^ r ∣ totalF Q S l m (range n) s κ (fun j => Q.pol (g j)) L ∧
          (totalF Q S l m (range n) s κ (fun j => Q.pol (g j)) L ≠ 0 → D L)

/-! ### From the sums of the labels to the reduction -/

section Labels

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ} {ι : Type*} {J : Finset ι}
  {o κ : ι → ℕ} {g : ι → Pol2}

/-- **The reduction from the sums for the labels**, modulo `y^r`. -/
theorem reducesAt_of_labels {r : ℕ} (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true)
    {C : ℕ → Prop} (h : ∀ L, S.zero L = true ∨ py ^ r ∣ totalF P S l m J o κ g L ∧
      (totalF P S l m J o κ g L ≠ 0 → C L)) :
    ReducesAt P S r C l m := by
  classical
  intro G hF hG
  set F := totalF P S l m J o κ g with hFd
  -- the labels that occur
  have hmem {L : ℕ} (hL : F L ≠ 0) : G L := by
    rw [hFd, totalF_apply] at hL
    by_contra hn
    have hb (i : ℕ) (hi : i ∈ range m) : blockF P (l i) L = 0 := by_contra fun hb => by
      obtain ⟨b, hb, u, hu, e⟩ := exists_of_blockF hb
      exact hn (e ▸ hG i (mem_range.1 hi) b hb u hu)
    have hr (j : ι) (hj : j ∈ J) : g j * relF S (o j) (κ j) L = 0 := by
      rw [relF_apply, List.sum_eq_zero fun p hp => ?_, mul_zero]
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      split_ifs with e
      · by_contra h0
        exact hn (e ▸ (hF.term (hok j hj) ht h0).1)
      · rfl
    exact hL (by rw [Finset.sum_eq_zero hb, Finset.sum_eq_zero hr, add_zero])
  -- the quotients by `y^r`
  have hq (L : ℕ) : ∃ q : Pol2, (q ≠ 0 → F L ≠ 0 ∧ C L) ∧
      (S.zero L = true ∨ F L = py ^ r * q) := by
    by_cases h0 : F L = 0
    · exact ⟨0, by simp, .inr (by rw [h0, mul_zero])⟩
    · rcases h L with hz | ⟨⟨q, hq⟩, hC⟩
      · exact ⟨0, by simp, .inl hz⟩
      · exact ⟨q, fun _ => ⟨h0, hC h0⟩, .inr hq⟩
  choose q hq1 hq2 using hq
  refine ⟨Finsupp.onFinset F.support q fun L hL => Finsupp.mem_support_iff.2 (hq1 L hL).1,
    fun L hL => (hq1 L (by simpa using hL)).2, fun I x y hS => ?_⟩
  have e1 : evL I x y F = ∑ i ∈ range m, sidesVal P I x y (l i) := by
    rw [hFd, totalF, map_add, map_sum, map_sum]
    simp only [evL_blockF, evL_smul, evL_relF]
    rw [Finset.sum_eq_zero (s := J) fun j hj => by rw [hS.rel _ _ (hok j hj), mul_zero], add_zero]
  rw [← e1, evL_apply, Finsupp.sum, Finsupp.onFinset_sum _ fun L => by rw [map_zero, zero_mul],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rcases hq2 L with hz | e
  · rw [hS.zero L (hmem (Finsupp.mem_support_iff.1 hL)) hz, mul_zero, mul_zero, mul_zero]
  · rw [e, map_mul, map_pow, ev_py, mul_assoc]

end Labels

section Run

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}
  {act : ℕ → ℕ → ℕ → Kn → Kn} {a w u : ℕ → ℕ}

/-- **The reduction from the terms**, modulo `y^r`. -/
theorem reducesAt_of_terms {r : ℕ} {ι τ : Type*} {J : Finset ι} {o κ : ι → ℕ} {g : ι → Pol2}
    {A : Finset τ} {lab w : τ → ℕ} {val : τ → Pol2} {Ls : Finset ℕ} {pl : ℕ → Finset τ}
    {C : ℕ → Prop} (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true)
    (hA : totalF P S l m J o κ g = ∑ x ∈ A, Finsupp.single (lab x) (val x))
    (hpl : ∀ L ∈ Ls, ∀ x ∈ pl L, x ∈ A ∧ lab x = L)
    (hw : ∀ x ∈ A, w x = 0 → val x = 0)
    (hsum : ∑ x ∈ A, w x ≤ ∑ L ∈ Ls, ∑ x ∈ pl L, w x)
    (h : ∀ L ∈ Ls, S.zero L = true ∨ (∑ x ∈ pl L, val x = totalF P S l m J o κ g L →
      py ^ r ∣ totalF P S l m J o κ g L ∧ (totalF P S l m J o κ g L ≠ 0 → C L))) :
    ReducesAt P S r C l m := by
  classical
  have hdisj : (Ls : Set ℕ).PairwiseDisjoint pl := fun L hL L' hL' hne =>
    disjoint_left.2 fun p hp hp' => hne ((hpl L hL p hp).2.symm.trans (hpl L' hL' p hp').2)
  have hsub : Ls.biUnion pl ⊆ A := fun p hp => by
    obtain ⟨L, hL, hp⟩ := mem_biUnion.1 hp
    exact (hpl L hL p hp).1
  -- a term without a place is zero
  have hout : ∀ p ∈ A, p ∉ Ls.biUnion pl → val p = 0 := by
    intro p hp hn
    refine hw p hp ?_
    have h1 := sum_sdiff (f := w) hsub
    rw [sum_biUnion hdisj] at h1
    have h2 : ∑ q ∈ A \ Ls.biUnion pl, w q = 0 := by omega
    exact sum_eq_zero_iff.1 h2 p (mem_sdiff.2 ⟨hp, hn⟩)
  refine reducesAt_of_labels (J := J) (o := o) (κ := κ) (g := g) hok fun L => ?_
  have e : totalF P S l m J o κ g L = ∑ x ∈ A with lab x = L, val x := by
    rw [hA, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [← sum_filter]
  by_cases hL : L ∈ Ls
  · refine (h L hL).imp id fun hd => hd ?_
    rw [e]
    refine sum_subset (fun p hp => mem_filter.2 (hpl L hL p hp)) fun p hp hn => ?_
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine hout p hp1 fun hb => ?_
    obtain ⟨L', hL', hp'⟩ := mem_biUnion.1 hb
    have e : L' = L := (hpl L' hL' p hp').2.symm.trans hp2
    exact hn (e ▸ hp')
  · right
    rw [e, sum_eq_zero fun p hp => ?_]
    · exact ⟨dvd_zero _, fun h0 => absurd rfl h0⟩
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine hout p hp1 fun hb => ?_
    obtain ⟨L', hL', hp'⟩ := mem_biUnion.1 hb
    exact hL ((hpl L' hL' p hp').2.symm.trans hp2 ▸ hL')

/-- **Accepted pieces prove a reduction**, modulo `y^r`. -/
theorem reducesAt_of_pieces {Q : Box} {r : ℕ} (h : Acts act a w u) {isZ : ℕ → ℕ → Bool}
    {zero : ℕ → Bool} {X k C c : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (hr : ∀ i < k, ByLabel.checkBy act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true)
    (hb : C ≤ b 0 + 1) (hb' : b k < C + 2 ^ 64) (hc : c * 2 ^ 26 < T64)
    (hzero : ∀ L < 2 ^ 64, zero (C + L) = true → S.zero L = true)
    {ι : Type*} {J : Finset ι} {o κ : ι → ℕ} {g : ι → Pol2}
    (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true)
    {A : Finset ℕ} {lab : ℕ → ℕ} {val : ℕ → Pol2} {D : ℕ → Prop}
    (test : ∀ L < 2 ^ 64, ∀ v, isZ (C + L) v = true → IsNum P v (totalF Q S l m J o κ g L) →
      py ^ r ∣ totalF Q S l m J o κ g L ∧ (totalF Q S l m J o κ g L ≠ 0 → D L))
    (hA : totalF Q S l m J o κ g = ∑ x ∈ A, Finsupp.single (lab x) (val x))
    (ha : ∀ x L, x + 2 ^ 20 < X → L < 2 ^ 64 → a x = C + L → x ∈ A ∧ lab x = L)
    (hv : ∀ x ∈ A, (w x = 0 → val x = 0) ∧ IsNum P (u x) (val x) ∧ u x % T64 ≤ c * w x)
    (hsum : ∑ x ∈ A, w x ≤ ∑ i ∈ range k, W i) :
    ReducesAt Q S r D l m := by
  obtain ⟨hB, Ls, pl, h1⟩ := exists_isPiece h hr
  have hC {L : ℕ} (hL : L ∈ Ls) : C ≤ L ∧ C + (L - C) = L ∧ L - C < 2 ^ 64 := by
    have := h1.range L hL
    omega
  have hinj : Set.InjOn (fun L => L - C) (Ls : Set ℕ) := fun L hL L' hL' e => by
    have h2 := hC (mem_coe.1 hL)
    have h3 := hC (mem_coe.1 hL')
    have e' : L - C = L' - C := e
    omega
  have hp {L : ℕ} (hL : L ∈ Ls) {x : ℕ} (hx : x ∈ pl L) : x ∈ A ∧ lab x = L - C := by
    obtain ⟨h2, h3⟩ := h1.place L hL x hx
    obtain ⟨-, h4, h5⟩ := hC hL
    exact ha x (L - C) h2 h5 (h3.trans h4.symm)
  refine reducesAt_of_terms (J := J) (g := g) (A := A) (w := w) (Ls := Ls.image fun L => L - C)
    (pl := fun L => pl (C + L)) hok hA (fun L' hL' x hx => ?_) (fun x hx => (hv x hx).1)
    ?_ fun L' hL' => ?_
  · obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    rw [(hC hL).2.1] at hx
    exact hp hL hx
  · rw [sum_image hinj]
    refine hsum.trans (h1.weight.symm.le.trans (sum_le_sum fun L hL => ?_))
    rw [(hC hL).2.1]
  · obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    obtain ⟨-, h4, h5⟩ := hC hL
    rw [h4]
    refine (h1.test L hL).imp (fun hz => hzero _ h5 (by rwa [h4])) fun ⟨hz, _⟩ e => ?_
    have h6 := Nat.mul_le_mul_left c (h1.small L hL)
    have h7 := (IsNum.sum_weight (fun x hx => (hv x (hp hL hx).1).2) (by omega)).1
    rw [e] at h7
    exact test _ h5 _ (by rwa [h4]) h7

/-- **The check by labels proves a reduction**, modulo `y^r`. The hypotheses are those of
`reduces_of_tables`. -/
theorem reducesAt_of_tables {B : Box} {r : ℕ} {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (test : LabelTestAt P B r S l m R20 isZ D)
    -- the tables
    {row : ℕ → ByLabel.Row} {term : ℕ → ByLabel.Term} {n : ℕ}
    -- the descriptions
    {td : ℕ → TermD} {Q : Finset ℕ} {im o rel g : ℕ → ℕ}
    -- the lists
    {k : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < k, ByLabel.checkBy (tabAct P.cfg row term) isZ (ByLabel.zeroR S.zero)
      ((n + ((List.range m).flatMap l).length + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b k < R20 + 2 ^ 64)
    (none : ∀ q < 2 ^ 20, q ∉ Q → term q = .none)
    (runs : ∀ q ∈ Q, q < 2 ^ 20 ∧ (td q).Runs P.cfg (term q))
    (good : ∀ q ∈ Q, (td q).Good P)
    (seed : ∀ j < n + ((List.range m).flatMap l).length,
      (row j).κ < 2 ^ 62 ∧ im j < 2 ^ 62)
    (key : ∀ j < n + ((List.range m).flatMap l).length, (row j).K = (row j).κ + o j * R0)
    (key' : ∀ j < n + ((List.range m).flatMap l).length, (row j).K' = im j + o j * R0)
    (mul : ∀ j < n + ((List.range m).flatMap l).length, IsMul P (row j).y (B.pol (g j)))
    (ok : ∀ j < n, S.ok (rel j) (row j).κ = true)
    (tpl : ∀ j < n, tplF td Q (o j) (row j).κ (im j) = relF S (rel j) (row j).κ)
    (block : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      B.pol (g (n + i)) • tplF td Q (o (n + i)) (row (n + i)).κ (im (n + i)) =
        blockF B [((List.range m).flatMap l)[i]])
    (total : ∑ j ∈ range (n + ((List.range m).flatMap l).length),
      ∑ q ∈ Q with (td q).o = o j, (td q).wt (row j).κ ≤ ∑ i ∈ range k, W i) :
    ReducesAt B S r D l m := by
  classical
  set N := n + ((List.range m).flatMap l).length with hN
  -- the terms of all rows
  set A₀ := (range N ×ˢ Q).filter fun p => (td p.2).o = o p.1 with hA₀
  have hcode {p : ℕ × ℕ} (hp : p ∈ A₀) : p.1 < N ∧ p.2 ∈ Q ∧ (td p.2).o = o p.1 ∧
      (p.1 * 2 ^ 20 + p.2) / 2 ^ 20 = p.1 ∧ (p.1 * 2 ^ 20 + p.2) % 2 ^ 20 = p.2 := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    have := (runs _ h4).1
    exact ⟨mem_range.1 h3, h4, h2, by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * 2 ^ 20 + p.2) (A₀ : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    have h1 := hcode (mem_coe.1 hp)
    have h2 := hcode (mem_coe.1 hq)
    have e' : p.1 * 2 ^ 20 + p.2 = q.1 * 2 ^ 20 + q.2 := e
    exact Prod.ext (by rw [← h1.2.2.2.1, e', h2.2.2.2.1]) (by rw [← h1.2.2.2.2, e', h2.2.2.2.2])
  have hdouble {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) :
      ∑ x ∈ A₀.image fun p => p.1 * 2 ^ 20 + p.2, F (x / 2 ^ 20) (x % 2 ^ 20) =
        ∑ j ∈ range N, ∑ q ∈ Q with (td q).o = o j, F j q := by
    rw [sum_image hinj, sum_congr rfl fun p hp => by
      rw [(hcode hp).2.2.2.1, (hcode hp).2.2.2.2], hA₀, sum_filter, sum_product]
    exact sum_congr rfl fun j _ => (sum_filter _ _).symm
  refine reducesAt_of_pieces (c := tagT) (C := R20) (J := range n) (o := rel)
    (κ := fun j => (row j).κ) (g := fun j => B.pol (g j)) (Q := B)
    (act := tabAct P.cfg row term)
    (a := fun x => if x % 2 ^ 20 ∈ Q then
      (if (td (x % 2 ^ 20)).img then (row (x / 2 ^ 20)).K' else (row (x / 2 ^ 20)).K) +
        (td (x % 2 ^ 20)).d else 0)
    (w := fun x => (td (x % 2 ^ 20)).wt (row (x / 2 ^ 20)).κ)
    (u := fun x => (td (x % 2 ^ 20)).num (row (x / 2 ^ 20)).κ (row (x / 2 ^ 20)).y
      (P.cfg.M2 - (row (x / 2 ^ 20)).y))
    (A := A₀.image fun p => p.1 * 2 ^ 20 + p.2)
    (lab := fun x => (td (x % 2 ^ 20)).lab (row (x / 2 ^ 20)).κ (im (x / 2 ^ 20)))
    (val := fun x => (td (x % 2 ^ 20)).pol (row (x / 2 ^ 20)).κ * B.pol (g (x / 2 ^ 20)))
    ?_ run start stop (by rw [tagT, T64_eq]; norm_num)
    (fun L _ hz => by
      rwa [ByLabel.zeroR, CompactCert.force_eq, Nat.sub_eq, Nat.add_sub_cancel_left] at hz)
    (fun j hj => ok j (mem_range.1 hj))
    (test n rel (fun j => (row j).κ) g ok) ?_ ?_ ?_ ?_
  · -- the action
    intro j q L ih e m v hq hr
    have e1 : (j * 2 ^ 20 + q) / 2 ^ 20 = j := by omega
    have e2 : (j * 2 ^ 20 + q) % 2 ^ 20 = q := by omega
    simp only [e1, e2]
    by_cases hQ : q ∈ Q
    · rw [ite_eq_left hQ]
      exact (runs q hQ).2 _ _ _ _ _ _ _ _ _ _ hr
    · have hr' : (term q).run P.cfg (row j).κ (row j).K (row j).K' (row j).y
        (P.cfg.M2 - (row j).y) L ih e m v = true := hr
      rw [none q hq hQ] at hr'
      exact absurd hr' Bool.false_ne_true
  · -- the terms are those of the blocks and the relations
    rw [hdouble fun j q => Finsupp.single ((td q).lab (row j).κ (im j))
      ((td q).pol (row j).κ * B.pol (g j))]
    have h1 (j : ℕ) : ∑ q ∈ Q with (td q).o = o j, Finsupp.single ((td q).lab (row j).κ (im j))
        ((td q).pol (row j).κ * B.pol (g j)) =
          B.pol (g j) • tplF td Q (o j) (row j).κ (im j) := by
      rw [tplF, smul_sum]
      exact sum_congr rfl fun q _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
    simp only [h1]
    rw [hN, sum_range_add, add_comm, totalF]
    congr 1
    · have h2 : ∑ i ∈ range m, blockF B (l i) = blockF B ((List.range m).flatMap l) := by
        clear * -
        induction m with
        | zero => simp [blockF]
        | succ m ih => rw [sum_range_succ, ih, List.range_succ, List.flatMap_append,
            List.flatMap_singleton, blockF, blockF, blockF, List.map_append, List.sum_append]
      have h3 : blockF B ((List.range m).flatMap l) =
          ((((List.range m).flatMap l)).map fun c => blockF B [c]).sum := by
        simp [blockF]
      rw [h2, h3, list_sum_range _ (0, [])]
      refine sum_congr rfl fun i hi => ?_
      rw [block i (mem_range.1 hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (mem_range.1 hi), Option.getD_some]
    · exact sum_congr rfl fun j hj => by rw [tpl j (mem_range.1 hj)]
  · -- a term with a label of the list belongs to its row
    intro x L hx hL he
    have hj : x / 2 ^ 20 < N := by omega
    have hQ : x % 2 ^ 20 ∈ Q := by
      by_contra hQ
      rw [ite_eq_right hQ] at he
      simp only [R20] at he
      omega
    rw [ite_eq_left hQ] at he
    obtain ⟨s1, s2⟩ := seed _ hj
    have h1 : (td (x % 2 ^ 20)).o = o (x / 2 ^ 20) ∧
        (((if (td (x % 2 ^ 20)).img then im (x / 2 ^ 20) else (row (x / 2 ^ 20)).κ : ℕ) : ℤ) +
          (td (x % 2 ^ 20)).sh = L) := by
      rw [key _ hj, key' _ hj] at he
      refine TermD.eq_of_add (good _ hQ) (by split_ifs <;> assumption) hL ?_
      rw [← he]
      split_ifs <;> rfl
    refine ⟨mem_image.2 ⟨(x / 2 ^ 20, x % 2 ^ 20), mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 hj, hQ⟩, h1.1⟩, by simp only; omega⟩, ?_⟩
    rw [TermD.lab, h1.2, Int.toNat_natCast]
  · -- the numbers of the terms
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2, -, h4, h5⟩ := hcode hp
    simp only [h4, h5]
    have h6 := good _ h2
    exact ⟨fun h0 => by rw [h6.zero _ h0, zero_mul], h6.num _ _ _ (mul _ h1)⟩
  · rw [hdouble fun j q => (td q).wt (row j).κ]
    exact total

/-- **A certificate by labels proves a reduction**, modulo `y^ρ`. The hypotheses are those of
`reduces_of_label_blocks`. -/
theorem reducesAt_of_label_blocks {P B : Box} {ρ : ℕ} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    {c : Cfg} (mul : ∀ g, IsMul P (c.norm g) (B.pol g))
    {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop} (test : LabelTestAt P B ρ S l m R20 isZ D)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr : ℕ} {T : BT Term} {dT : B32 (B8 Term)}
    {inf : ℕ → ByLabel.Inf} {n N Wt nT : ℕ} {u : ℕ → ℕ}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood c inf j (R.at dR tr j))
    (weight : ∑ j ∈ range N, (inf (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (hb : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length), (R.at dR tr (n + i)).tpl = u i ∧
      c.norm ((List.range m).flatMap l)[i].1 / T64 = (R.at dR tr (n + i)).y / T64)
    (terms : nT ≤ 2 ^ 20 ∧ ∀ q, nT ≤ q → q < 2 ^ 20 → T.at dT 2048 q = .none)
    -- the templates
    {nO : ℕ} {q k : ℕ → ℕ} {F : ℕ → ℕ → ℕ →₀ Pol2}
    (tpl : ∀ o < nO, q o + k o ≤ nT ∧ IsTpl P (fun x => T.at dT 2048 x) o (q o) (k o)
      (inf o).img (inf o).ws (fun κ => ∃ j, (inf o).ok κ j = true) (F o))
    (sum : ∑ o ∈ range nO, k o = nT)
    (seed : ∀ o κ j, (inf o).ok κ j = true → o < nO ∧ κ < 2 ^ 62 ∧ (inf o).img κ < 2 ^ 62)
    (rel : ∀ o κ, ∀ j < n, (inf o).ok κ j = true → ∃ r, S.ok r κ = true ∧ F o κ = relF S r κ)
    (block : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      ∀ κ, (inf (u i)).ok κ (n + i) = true →
        B.pol ((List.range m).flatMap l)[i].1 • F (u i) κ =
          blockF B [((List.range m).flatMap l)[i]])
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.checkBy (ByLabel.act P.cfg R dR tr T dT) isZ (ByLabel.zeroR S.zero)
      ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesAt B S ρ D l m := by
  classical
  obtain ⟨td, h1, h2⟩ := exists_descr tpl sum
  subst count
  have h3 : ∀ j < n + ((List.range m).flatMap l).length, (R.at dR tr j).tpl < nO ∧
      (R.at dR tr j).κ < 2 ^ 62 ∧ (inf (R.at dR tr j).tpl).img (R.at dR tr j).κ < 2 ^ 62 :=
    fun j hj => seed _ _ _ (rows j hj).ok
  have h4 : ∀ j, ∃ r, j < n → S.ok r (R.at dR tr j).κ = true ∧
      F (R.at dR tr j).tpl (R.at dR tr j).κ = relF S r (R.at dR tr j).κ := by
    intro j
    by_cases hn : j < n
    · obtain ⟨r, hr⟩ := rel _ _ j hn (rows j (by omega)).ok
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose r hr using h4
  refine reducesAt_of_tables (row := fun j => R.at dR tr j) (term := fun x => T.at dT 2048 x)
    (td := td) (Q := range nT) (o := fun j => (R.at dR tr j).tpl)
    (im := fun j => (inf (R.at dR tr j).tpl).img (R.at dR tr j).κ) (rel := r)
    (g := fun j => if h : j - n < ((List.range m).flatMap l).length ∧ n ≤ j then
      (((List.range m).flatMap l)[j - n]'h.1).1 else (R.at dR tr j).word c)
    test run start stop (fun x hx hx' => terms.2 x (not_lt.1 fun h => hx' (mem_range.2 h)) hx)
    (fun x hx => ⟨(mem_range.1 hx).trans_le terms.1, (h1 x (mem_range.1 hx)).1⟩)
    (fun x hx => (h1 x (mem_range.1 hx)).2) (fun j hj => (h3 j hj).2)
    (fun j hj => (rows j hj).key) (fun j hj => (rows j hj).key') ?_ (fun j hj => (hr j hj).1)
    ?_ ?_ ?_
  · intro j hj
    have h5 := (rows j hj).isMul mul
    split_ifs with h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.2
      refine h5.of_norm mul ?_
      simpa only [Nat.add_sub_cancel_left] using (hb i (by omega)).2
    · exact h5
  · intro j hj
    have hj' : j < n + ((List.range m).flatMap l).length := by omega
    exact ((h2 _ (h3 j hj').1 _ ⟨j, (rows j hj').ok⟩).1).trans (hr j hj).2
  · intro i hi
    have hj : n + i < n + ((List.range m).flatMap l).length := by omega
    have h5 := (rows _ hj).ok
    have h6 := (h2 _ (h3 _ hj).1 _ ⟨_, h5⟩).1
    have h7 := block i hi (R.at dR tr (n + i)).κ (by rw [← (hb i hi).1]; exact h5)
    rw [← (hb i hi).1] at h7
    rw [h6, ← h7]
    simp only [Nat.add_sub_cancel_left, hi, Nat.le_add_right, and_self, dite_true]
  · refine (sum_congr rfl fun j hj => ?_).trans_le (weight.trans_le total)
    have hj := mem_range.1 hj
    exact (h2 _ (h3 j hj).1 _ ⟨j, (rows j hj).ok⟩).2

end Run

/-! ### The test with `e + 1` orders -/

/-- The product of a polynomial below the degree `e` and one of the degree one. -/
theorem LowY.mul_succ {e : ℕ} {f g : Pol2} (hf : LowY e f) (hg : LowY 2 g) :
    LowY (e + 1) (f * g) := by
  rw [lowY_iff] at *
  intro j hj
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have hp := mem_antidiagonal.1 hp
  by_cases h : e ≤ p.1
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

variable {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-- The polynomial of a label has at most the degree `e`, for multipliers with `e` orders. -/
theorem lowY_totalF_succ {B : Box} (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (n : ℕ)
    (r κ g : ℕ → ℕ) (L : ℕ) :
    LowY (B.E + 1) (totalF B S l m (range n) r κ (fun j => B.pol (g j)) L) := by
  rw [totalF_apply]
  refine (LowY.sum fun i hi => ?_).add (LowY.sum fun j _ => (LowY.pol B _).mul_succ ?_)
  · rw [blockF, list_sum_apply]
    refine LowY.list_sum fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    rw [Finsupp.smul_apply, smul_eq_mul, list_sum_apply]
    refine (LowY.pol B _).mul_succ (LowY.list_sum fun q hq => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    rw [Finsupp.single_apply]
    split_ifs
    · have hu' : ∀ v ∈ u.2, v.2.1 ≤ 1 := fun v hv => by
        have h1 := List.all_eq_true.1 deg b (List.mem_flatMap.2 ⟨i, by simpa using hi, hb⟩)
        exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1 u hu) v hv)
      exact (lowY_polP _ hu').sub (lowY_polP _ hu')
    · exact .zero 2
  · rw [relF_apply]
    refine LowY.list_sum fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    split_ifs
    · exact lowY_of_terms _ t ht
    · exact .zero 2

/-- **The test for multipliers with `e` orders**, in a box with `e + 1` orders. The polynomial of
an accepted label is zero, or it is a multiple of `y^r` and the label satisfies `conv`. -/
theorem labelTestAt_orders {P : Box} {e r : ℕ} (hP : P.ok = true) (he : P.E = e + 1) (h1 : 1 ≤ r)
    (hr : r ≤ P.E) (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (conv : ℕ → Bool) :
    LabelTestAt P (P.withE e) r S l m ByLabel.R20
      (ByLabel.zeroBy P.cfg.isZ (P.withE r).cfg.isZ (ByLabel.zeroR conv))
        fun L => conv L = true := by
  intro n s κ g _ L _ v hz hv
  rw [ByLabel.zeroBy, rec_eq, rec_eq] at hz
  split_ifs at hz with h2 h3
  · have h4 := hv.of_isZ hP h2
    rw [he] at h4
    rw [(lowY_totalF_succ (B := P.withE e) deg n s κ g L).eq_zero h4]
    exact ⟨dvd_zero _, fun h => absurd rfl h⟩
  · refine ⟨(hv.withE hr).of_isZ (Box.withE_ok hP h1) h3, fun _ => ?_⟩
    rwa [ByLabel.zeroR, CompactCert.force_eq, Nat.sub_eq, Nat.add_sub_cancel_left] at hz

end QED.Algebra.RowCert

end
