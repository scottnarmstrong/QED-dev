/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelRun

/-!
# The run over the labels with tables of rows and terms

A row has a seed `κ`, the number `o` of its template and a multiplier. A term has a shift, the
number `o` of its template and a coefficient which depends on the seed. The label and the template
are tested together: a row has the number `κ + o R`, a term the number `s + (2^20 - o) R`, and the
sum is `2^20 R + L` only if the templates are the same and `L = κ + s`.

* `TermD`, `TermD.Runs`, `TermD.Good`: the description of a term, and what it means that the
  function in the table is described correctly;
* `reduces_of_tables`: **the check by labels proves a reduction**, if the tables pass their checks.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open ByLabel (Kn Labs check R0 R20)

/-- The bound of the tag of a term with the weight `1`. -/
def tagT : ℕ := 2 ^ 12 * 50331648

/-- The description of a term. -/
structure TermD where
  /-- The number of the template. -/
  o : ℕ
  /-- The label is counted from the image of the seed. -/
  img : Bool
  /-- The shift. -/
  sh : ℤ
  /-- The weight, for a seed. -/
  wt : ℕ → ℕ
  /-- The number of the term, for a seed, a multiplier and its negative. -/
  num : ℕ → ℕ → ℕ → ℕ
  /-- The coefficient, for a seed. -/
  pol : ℕ → Pol2

/-- The number that stands in the table for the shift and the template. -/
def TermD.d (t : TermD) : ℕ := (t.sh + (2 ^ 20 - t.o) * R0).toNat

/-- The term of the table acts as the description says. -/
def TermD.Runs (c : Cfg) (t : TermD) (f : ByLabel.Term) : Prop := ∀ κ K K' y y' L ih e m v,
  f.run c κ K K' y y' L ih e m v = true →
    ih (e ||| (((if t.img then K' else K) + t.d) ^^^ L)) (m + t.wt κ) (v + t.num κ y y') = true

/-- The number stands for the product of the coefficient and the multiplier. Its tag is bounded by
the weight, and the coefficient is zero if the weight is zero. -/
structure TermD.Good (P : Box) (t : TermD) : Prop where
  /-- The number of the template. -/
  num_lt : t.o < 2 ^ 20
  /-- The shift. -/
  sh_lt : |t.sh| < 2 ^ 62
  /-- The weight. -/
  zero : ∀ κ, t.wt κ = 0 → t.pol κ = 0
  /-- The number of the term. -/
  num : ∀ κ y f, IsMul P y f → IsNum P (t.num κ y (P.cfg.M2 - y)) (t.pol κ * f) ∧
    t.num κ y (P.cfg.M2 - y) % T64 ≤ tagT * t.wt κ

/-- The label of a term, for a seed and its image. -/
def TermD.lab (t : TermD) (κ κ' : ℕ) : ℕ := ((if t.img then κ' else κ : ℕ) + t.sh).toNat

/-- **The test of the label is also a test of the template.** -/
theorem TermD.eq_of_add {P : Box} {t : TermD} (h : t.Good P) {z o L : ℕ} (hz : z < 2 ^ 62)
    (hL : L < 2 ^ 64) (e : z + o * R0 + t.d = R20 + L) :
    t.o = o ∧ (z : ℤ) + t.sh = L := by
  have h1 := h.num_lt
  have h2 := abs_lt.1 h.sh_lt
  have e1 : (t.d : ℤ) = t.sh + (2 ^ 20 - t.o) * R0 := by
    rw [TermD.d]
    refine Int.toNat_of_nonneg ?_
    simp only [R0]
    omega
  have e2 : (z : ℤ) + o * R0 + t.d = R20 + L := by exact_mod_cast e
  rw [e1] at e2
  simp only [R0, R20] at e2
  omega

/-- The polynomials for the labels in the template `o` at a seed. The numbers of the terms are
`Q`. -/
noncomputable def tplF (td : ℕ → TermD) (Q : Finset ℕ) (o κ κ' : ℕ) : ℕ →₀ Pol2 :=
  ∑ q ∈ Q with (td q).o = o, Finsupp.single ((td q).lab κ κ') ((td q).pol κ)

/-- The action of a term of the table on the sums. -/
noncomputable def tabAct (c : Cfg) (row : ℕ → ByLabel.Row) (term : ℕ → ByLabel.Term)
    (j q L : ℕ) : Kn → Kn :=
  (term q).run c (row j).κ (row j).K (row j).K' (row j).y (c.M2 - (row j).y) L

theorem act_eq (c : Cfg) (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (tr : ℕ)
    (T : BT ByLabel.Term) (dT : B32 (B8 ByLabel.Term)) : ByLabel.act c R dR tr T dT =
      tabAct c (fun j => R.at dR tr j) fun q => T.at dT 2048 q := rfl

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-- **The check by labels proves a reduction.** The rows are those of the relations, `j < n`, and
then those of the blocks. The hypotheses are the finite checks:

* `test`, `run`, `start`, `stop`: the lists of labels with their bounds, and the test of a sum;
* `none`, `runs`, `good`: the table of terms, for all numbers below `2^20`;
* `seed`, `key`, `key'`, `mul`, `ok`: the table of rows;
* `tpl`: the template of a row is its relation at the seed;
* `block`: the template of a row of a block is the whole block;
* `total`: the sum of all weights.

The box `P` does the arithmetic, and the multipliers and the conclusion belong to the box `B`. The
labels of the remainder are in the lists. A term which is not in the lists has the weight zero,
and then its exact coefficient is zero, not only its value modulo `y^E`. -/
theorem reduces_of_tables {B : Box} {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (test : LabelTest P B S l m R20 isZ D)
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
    ReducesIn B S (fun L => RemS S l m L ∧ D L ∧ Listed R20 k ls L) l m := by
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
  refine reduces_of_pieces (c := tagT) (C := R20) (J := range n) (o := rel)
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
    (fun j hj => ok j (mem_range.1 hj)) (fun j _ => LowY.pol B _)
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

end QED.Algebra.RowCert

end
