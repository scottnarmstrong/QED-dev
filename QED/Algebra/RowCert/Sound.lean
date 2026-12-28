/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Num
public import QED.Algebra.RowCert.Tree
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Certificates by rows: soundness of a piece

Let `I L` be the values of the labels in a commutative ring, with elements `x` and `y`. A tree of
residues stands for the sum of `f_L(x, y) I L` over its labels, for polynomials `f_L` whose numbers
are the residues. If the rows are relations between the values, then a piece which is accepted
leads from a tree which stands for `a` to a tree which stands for `a`, up to an element of
`remGroup`: a multiple of `y^E` whose other factor is a combination of values with polynomial
coefficients.

* `Sys.Fits`: the conditions on the terms of the relations which do not depend on the values.
* `Sys.Sound`: the rows are relations between the values, and the labels which are left out have
  the value zero.
* `piece_sound`: the statement for a piece.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq)

variable {K : Type*} [CommRing K]

/-! ### The terms of a relation -/

/-- The value of a relation at the seed `κ`: the sum of its terms, for the values `I` of the labels
and the values `x`, `y` of the variables. -/
noncomputable def Terms.sum (I : ℕ → K) (x y : K) (U κ : ℕ) : Terms → K
  | nil => 0
  | lin s a r => ev x y (wordPol a) * I (κ + s - U) + r.sum I x y U κ
  | pw s a k r => ev x y (powPol a k) * I (κ + s - U) + r.sum I x y U κ

/-- The number of terms. -/
def Terms.len : Terms → ℕ
  | nil => 0
  | lin _ _ r => r.len + 1
  | pw _ _ _ r => r.len + 1

/-- All terms satisfy a condition, `A s a` or `B s a k`. Terms with the word of `0` are left out.
-/
def Terms.All (A : ℕ → ℕ → Prop) (B : ℕ → ℕ → ℕ → Prop) : Terms → Prop
  | nil => True
  | lin s a r => (a ≠ zeroW → A s a) ∧ r.All A B
  | pw s a k r => B s a k ∧ r.All A B

/-- The conditions on the terms of the relations: there are at most `1024`, all labels satisfy `G`,
the labels with a coefficient that contains `y` satisfy `Q`, and the powers of `x` fit into the
box. -/
structure Sys.Fits (S : Sys) (P : Box) (G Q : ℕ → Prop) : Prop where
  /-- The number of terms. -/
  len : ∀ o κ, S.ok o κ = true → (S.T o κ).len ≤ 1024
  /-- The labels and the degrees. -/
  all : ∀ o κ, S.ok o κ = true → (S.T o κ).All
    (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
      (digY a ≠ 32768 → Q (κ + s - S.U)))
    fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S

/-- The rows are relations between the values `I`, and the labels which are left out have the value
zero. -/
structure Sys.Sound (S : Sys) (G : ℕ → Prop) (I : ℕ → K) (x y : K) : Prop where
  /-- The relations. -/
  rel : ∀ o κ, S.ok o κ = true → (S.T o κ).sum I x y S.U κ = 0
  /-- The labels with the value zero. -/
  zero : ∀ L, G L → S.zero L = true → I L = 0

/-! ### The remainder -/

/-- The multiples of `y^E` by a combination of values with polynomial coefficients, for labels
which satisfy `Q`. -/
def remGroup (E : ℕ) (Q : ℕ → Prop) (I : ℕ → K) (x y : K) : AddSubgroup K where
  carrier := {a | ∃ r : ℕ →₀ Pol2, (∀ L ∈ r.support, Q L) ∧
    a = y ^ E * r.sum fun L f => ev x y f * I L}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    classical
    rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    refine ⟨r + s, fun L hL => ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hL) with h | h
      exacts [hr L h, hs L h]
    · rw [Finsupp.sum_add_index' (by simp) (by intro L f g; rw [map_add, add_mul]), mul_add]
  neg_mem' := by
    rintro a ⟨r, hr, rfl⟩
    refine ⟨-r, fun L hL => hr L (by rwa [Finsupp.support_neg] at hL), ?_⟩
    rw [Finsupp.sum_neg_index (by simp), Finsupp.sum, Finsupp.sum, ← mul_neg,
      ← Finset.sum_neg_distrib]
    simp only [map_neg, neg_mul]

/-- The number `v` at the label `L` stands for `a = f(x, y) I L`, its tag is at most `n`, and `f`
has powers of `y` from `y^E` on only if `L` satisfies `Q`. -/
def Stands (P : Box) (Q : ℕ → Prop) (I : ℕ → K) (x y : K) (n L v : ℕ) (a : K) : Prop :=
  ∃ f : Pol2, IsNum P v f ∧ v % T64 ≤ n ∧ (¬ Q L → ∀ i j, P.E ≤ j → co f i j = 0) ∧
    a = ev x y f * I L

variable {P : Box} {S : Sys} {G Q : ℕ → Prop} {I : ℕ → K} {x y : K} {n m L v w : ℕ} {a b : K}

theorem pol2_ext {f : Pol2} (h : ∀ i j, co f i j = 0) : f = 0 := by
  ext j i
  exact h i j

theorem Stands.zero (n L : ℕ) : Stands P Q I x y n L 0 0 :=
  ⟨0, .zero P, Nat.zero_le _, fun _ i j _ => co_zero i j, by simp⟩

theorem Stands.mono (h : Stands P Q I x y n L v a) (hn : n ≤ m) : Stands P Q I x y m L v a := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1, h2.trans hn, h3⟩

theorem Stands.add (h : Stands P Q I x y n L v a) (h' : Stands P Q I x y m L w b)
    (hnm : n + m < T64) : Stands P Q I x y (n + m) L (v + w) (a + b) := by
  obtain ⟨f, h1, h2, h3, rfl⟩ := h
  obtain ⟨g, k1, k2, k3, rfl⟩ := h'
  have ht : v % T64 + w % T64 < T64 := by omega
  refine ⟨f + g, h1.add k1 ht, ?_, fun hL i j hj => ?_, ?_⟩
  · rw [tag_add ht]; omega
  · rw [co_add, h3 hL i j hj, k3 hL i j hj, add_zero]
  · rw [map_add, add_mul]

theorem Stands.mod (h : Stands P Q I x y n L v a) : Stands P Q I x y n L (v % P.cfg.M) a := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1.mod, by rwa [tag_mod], h3⟩

/-- **A residue which is accepted as zero stands for an element of the remainder.** -/
theorem Stands.mem (hP : P.ok = true) (h : Stands P Q I x y n L v a) (hz : P.cfg.isZ v = true) :
    a ∈ remGroup P.E Q I x y := by
  obtain ⟨f, h1, -, h3, rfl⟩ := h
  obtain ⟨r, rfl⟩ := h1.of_isZ hP hz
  by_cases hL : Q L
  · refine ⟨Finsupp.single L r, fun L' h => ?_, ?_⟩
    · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    · rw [Finsupp.sum_single_index (by simp), map_mul, map_pow, ev_py, mul_assoc]
  · have h4 : py ^ P.E * r = 0 := pol2_ext fun i j => by
      by_cases hj : P.E ≤ j
      · exact h3 hL i j hj
      · rw [co, py, Polynomial.coeff_X_pow_mul', ite_eq_right hj, Polynomial.coeff_zero]
    rw [h4, map_zero, zero_mul]
    exact AddSubgroup.zero_mem _

/-! ### Polynomials without high powers of `y` -/

/-- The polynomial has no powers of `y` from `y^E` on. -/
def LowY (E : ℕ) (f : Pol2) : Prop := ∀ i j, E ≤ j → co f i j = 0

theorem LowY.px_pow_mul {E : ℕ} {f : Pol2} (h : LowY E f) : ∀ k, LowY E (px ^ k * f)
  | 0 => by rwa [pow_zero, one_mul]
  | k + 1 => fun i j hj => by
    rw [pow_succ', mul_assoc, co_px_mul]
    split_ifs
    · rfl
    · exact h.px_pow_mul k _ j hj

theorem LowY.pol (P : Box) (g : ℕ) : LowY P.E (P.pol g) := fun i j hj => by
  rw [Box.co_pol, ite_eq_right fun h => absurd h.2 (not_lt.2 hj)]

theorem LowY.word_mul {E a : ℕ} {f : Pol2} (h : LowY E f) (ha : digY a = 32768) :
    LowY E (wordPol a * f) := fun i j hj => by
  have h1 := (h.px_pow_mul 1) i j hj
  rw [pow_one] at h1
  have h2 : wordPol a * f = (((dig1 a : ℤ) - 2 ^ 30 : ℤ) : Pol2) * f +
      (((digX a : ℤ) - 2 ^ 15 : ℤ) : Pol2) * (px * f) := by
    rw [wordPol, ha]
    norm_num
    ring
  rw [h2, co_add, co_intCast_mul, co_intCast_mul, h i j hj, h1]
  simp

theorem LowY.powPol_mul {E : ℕ} {f : Pol2} (h : LowY E f) (a k : ℕ) :
    LowY E (powPol a k * f) := fun i j hj => by
  rw [powPol, mul_assoc, co_intCast_mul, h.px_pow_mul k i j hj, mul_zero]

/-! ### One term -/

/-- The bound for the tag of one term. -/
def capT : ℕ := 2 ^ 12 * 50331648

/-- What `Cfg.addT` does with a term with the label `L` whose product with the multiplier is `v`.
-/
def Cfg.put (c : Cfg) (S : Sys) (L0 r L v : ℕ) (ih : Bool → R → (R → Bool) → Bool)
    (b : Bool) (t : R) (k : R → Bool) : Bool :=
  if L = L0 then if b = true then false else if c.isZ (r + v) = true then ih true t k else false
  else if S.zero L = true then ih b t k else ih b (t.ins (R.side (hash L)) L v) k

theorem Cfg.addT_nil (c : Cfg) (S : Sys) (κ L0 r y y' : ℕ) (b : Bool) (t : R) (k : R → Bool) :
    c.addT S κ L0 r y y' .nil b t k = if b = true then k t else false :=
  rec_eq b _ _

theorem Cfg.addT_lin (c : Cfg) (S : Sys) (κ L0 r y y' s a : ℕ) (g : Terms) (b : Bool) (t : R)
    (k : R → Bool) : c.addT S κ L0 r y y' (.lin s a g) b t k =
      if a = zeroW then c.addT S κ L0 r y y' g b t k else if wordOk a = true then
        c.put S L0 r (κ + s - S.U) (c.mulc a y y') (c.addT S κ L0 r y y' g) b t k else false := by
  unfold Cfg.addT Cfg.put
  simp only [force_eq, rec_eq, Nat.beq_eq, R.add_eq, Nat.add_eq, Nat.sub_eq]

theorem Cfg.addT_pw (c : Cfg) (S : Sys) (κ L0 r y y' s a j : ℕ) (g : Terms) (b : Bool) (t : R)
    (k : R → Bool) : c.addT S κ L0 r y y' (.pw s a j g) b t k =
      if powOk a = true then c.put S L0 r (κ + s - S.U) (c.mulk a j y y')
        (c.addT S κ L0 r y y' g) b t k else false := by
  unfold Cfg.addT Cfg.put
  simp only [force_eq, rec_eq, Nat.beq_eq, R.add_eq, Nat.add_eq, Nat.sub_eq]

/-- **One term.** Here `c₀` is what the residue `r` at the pivot stands for. It is counted as long
as `β` is `false`. -/
theorem put_sound (hP : P.ok = true) (hz : S.zero L = true → I L = 0) {L0 r : ℕ} {c₀ : K}
    (hr : Stands P Q I x y n L0 r c₀) (hv : Stands P Q I x y capT L v b) (hb : ∃ z, b = z * I L)
    (hn : n + capT < T64) {ih : Bool → R → (R → Bool) → Bool} {β : Bool} {t : R} {k : R → Bool}
    (ht : Rep (Stands P Q I x y m) t a) (hm : m + capT < T64)
    (h : P.cfg.put S L0 r L v ih β t k = true) :
    ∃ β' t' a', ih β' t' k = true ∧ Rep (Stands P Q I x y (m + capT)) t' a' ∧
      (a + (if β = true then 0 else c₀) + b) - (a' + if β' = true then 0 else c₀) ∈
        remGroup P.E Q I x y := by
  unfold Cfg.put at h
  have ht' := ht.mono fun k w c (hc : Stands P Q I x y m k w c) =>
    hc.mono (Nat.le_add_right m capT)
  split_ifs at h with h1 h2 h3 h4
  · subst h1
    refine ⟨true, t, a, h, ht', ?_⟩
    have := (hr.add hv hn).mem hP h3
    simpa [h2, add_assoc] using this
  · obtain ⟨z, rfl⟩ := hb
    refine ⟨β, t, a, h, ht', ?_⟩
    rw [hz h4, mul_zero, add_zero, sub_self]
    exact AddSubgroup.zero_mem _
  · refine ⟨β, _, a + b, h, ht.ins (R.side (hash L)) ?_ ?_ ?_, ?_⟩
    · exact hv.mono (Nat.le_add_left _ _)
    · exact fun w c hc => hc.add hv hm
    · exact fun k w c hc => hc.mono (Nat.le_add_right _ _)
    · rw [show a + (if β = true then 0 else c₀) + b - (a + b + if β = true then 0 else c₀) = 0 by
        ring]
      exact AddSubgroup.zero_mem _

/-! ### One row -/

/-- **The terms of a row.** The multiplier is read off from the number `g`. -/
theorem addT_sound (hP : P.ok = true) (hS : S.Sound G I x y) (g κ : ℕ) {L0 r : ℕ} {c₀ : K}
    (hr : Stands P Q I x y n L0 r c₀) (hn : n + capT < T64) {k : R → Bool} :
    ∀ (T : Terms) (β : Bool) (t : R) (m : ℕ) (a : K), T.All
      (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
        (digY a ≠ 32768 → Q (κ + s - S.U)))
      (fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S) →
    Rep (Stands P Q I x y m) t a → m + T.len * capT < T64 →
    P.cfg.addT S κ L0 r (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g) T β t k = true →
    ∃ t' a', k t' = true ∧ Rep (Stands P Q I x y (m + T.len * capT)) t' a' ∧
      (a + (if β = true then 0 else c₀) + ev x y (P.pol g) * T.sum I x y S.U κ) - a' ∈
        remGroup P.E Q I x y
  | .nil, β, t, m, a, _, ht, _, h => by
    rw [Cfg.addT_nil] at h
    split_ifs at h with hβ
    refine ⟨t, a, h, by simpa [Terms.len] using ht, ?_⟩
    simp [hβ, Terms.sum]
  | .lin s w T, β, t, m, a, hA, ht, hm, h => by
    rw [Cfg.addT_lin] at h
    rw [Terms.len, add_mul, one_mul] at hm ⊢
    split_ifs at h with h1 h2
    · obtain ⟨t', a', h3, h4, h5⟩ := addT_sound hP hS g κ hr hn T β t m a hA.2 ht (by omega) h
      refine ⟨t', a', h3, h4.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
      have h0 : ev x y (wordPol w) = 0 := by
        rw [ev_wordPol, h1, show dig1 zeroW = 1073741824 by decide,
          show digX zeroW = 32768 by decide, show digY zeroW = 32768 by decide]
        norm_num
      rwa [Terms.sum, h0, zero_mul, zero_add]
    · obtain ⟨hG, hx, hR⟩ := hA.1 h1
      obtain ⟨h3, h4⟩ := IsNum.mulc hP g h2 hx
      obtain ⟨β', t', a', k1, k2, k3⟩ := put_sound hP (hS.zero _ hG) hr
        (b := ev x y (wordPol w * P.pol g) * I (κ + s - S.U)) ⟨_, h3, h4, fun hL =>
          (LowY.pol P g).word_mul (not_not.1 fun hy => hL (hR hy)), rfl⟩ ⟨_, rfl⟩ hn ht
          (by omega) h
      obtain ⟨t'', a'', h5, h6, h7⟩ := addT_sound hP hS g κ hr hn T β' t' _ a' hA.2 k2
        (by omega) k1
      refine ⟨t'', a'', h5, h6.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
      convert AddSubgroup.add_mem _ k3 h7 using 1
      rw [Terms.sum, map_mul]
      ring
  | .pw s w j T, β, t, m, a, hA, ht, hm, h => by
    rw [Cfg.addT_pw] at h
    rw [Terms.len, add_mul, one_mul] at hm ⊢
    split_ifs at h with h2
    obtain ⟨hG, hx⟩ := hA.1
    obtain ⟨h3, h4⟩ := IsNum.mulk hP g h2 hx
    obtain ⟨β', t', a', k1, k2, k3⟩ := put_sound hP (hS.zero _ hG) hr
      (b := ev x y (powPol w j * P.pol g) * I (κ + s - S.U)) ⟨_, h3, h4, fun _ =>
        (LowY.pol P g).powPol_mul w j, rfl⟩ ⟨_, rfl⟩ hn ht (by omega) h
    obtain ⟨t'', a'', h5, h6, h7⟩ := addT_sound hP hS g κ hr hn T β' t' _ a' hA.2 k2
      (by omega) k1
    refine ⟨t'', a'', h5, h6.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
    convert AddSubgroup.add_mem _ k3 h7 using 1
    rw [Terms.sum, map_mul]
    ring

theorem Terms.nth_true {k : ℕ → ℕ → Bool} : ∀ (T : Terms) (p : ℕ), T.nth p k = true →
    ∃ s a, k s a = true
  | .nil, _, h => absurd h Bool.false_ne_true
  | .lin s a T, p, h => by
    rw [show (Terms.lin s a T).nth p k = _ from rec_eq (Nat.beq p 0) _ _] at h
    split_ifs at h
    · rw [force_eq, force_eq] at h
      exact ⟨s, a, h⟩
    · rw [force_eq] at h
      exact Terms.nth_true T _ h
  | .pw s a j T, p, h => by
    rw [show (Terms.pw s a j T).nth p k = _ from rec_eq (Nat.beq p 0) _ _] at h
    split_ifs at h
    rw [force_eq] at h
    exact Terms.nth_true T _ h

/-- The bound for the sum of the tags of one row. -/
def capR : ℕ := 1024 * capT

/-- **One row.** -/
theorem row_sound (hP : P.ok = true) (hF : S.Fits P G Q) (hS : S.Sound G I x y) (w : Row) {t : R}
    {k : R → Bool} (ht : Rep (Stands P Q I x y n) t a) (hn : n + capR < T64)
    (h : P.cfg.row S w t k = true) : ∃ t' a', k t' = true ∧
      Rep (Stands P Q I x y (n + capR)) t' a' ∧ a - a' ∈ remGroup P.E Q I x y := by
  have key {o κ g L0 r : ℕ} {β : Bool} {t₁ : R} {a₁ c₀ : K} (ho : S.ok o κ = true)
      (hr : Stands P Q I x y n L0 r c₀) (h₁ : Rep (Stands P Q I x y n) t₁ a₁)
      (ha : a = a₁ + if β = true then 0 else c₀) (h : P.cfg.addT S κ L0 r (P.cfg.norm g)
        (P.cfg.M2 - P.cfg.norm g) (S.T o κ) β t₁ k = true) : ∃ t' a', k t' = true ∧
      Rep (Stands P Q I x y (n + capR)) t' a' ∧ a - a' ∈ remGroup P.E Q I x y := by
    have h2 : (S.T o κ).len * capT ≤ capR := Nat.mul_le_mul_right _ (hF.len o κ ho)
    have h3 : capT ≤ capR := by decide
    obtain ⟨t', a', k1, k2, k3⟩ := addT_sound hP hS g κ hr (by omega) _ β t₁ n a₁
      (hF.all o κ ho) h₁ (by omega) h
    refine ⟨t', a', k1, k2.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
    rwa [hS.rel o κ ho, mul_zero, add_zero, ← ha] at k3
  cases w with
  | st o κ g =>
    rw [show P.cfg.row S (.st o κ g) t k = _ from rec_eq (S.ok o κ) _ _] at h
    split_ifs at h with ho
    rw [force_eq] at h
    exact key ho (Stands.zero n 0) ht (by simp) h
  | pv o κ p =>
    rw [show P.cfg.row S (.pv o κ p) t k = _ from rec_eq (S.ok o κ) _ _] at h
    split_ifs at h with ho
    obtain ⟨s, e, h⟩ := Terms.nth_true _ _ h
    rw [force_eq, R.take_eq, force_eq, force_eq] at h
    obtain ⟨b, c, rfl, h1, h2⟩ := ht.take (R.side (hash (κ + s - S.U))) (κ + s - S.U)
    refine key (β := false) ho (c₀ := b) ?_ h1 (by simp [add_comm]) h
    rcases h2 with h2 | ⟨h2, rfl⟩
    · exact h2.mod
    · change Stands P Q I x y n _ (t.val (R.side (hash (κ + s - S.U))) (κ + s - S.U) % P.cfg.M) 0
      rw [h2, Nat.zero_mod]
      exact .zero n _

/-! ### Pieces -/

theorem run_sound (hP : P.ok = true) (hF : S.Fits P G Q) (hS : S.Sound G I x y) {k : R → Bool} :
    ∀ (l : List Row) (n : ℕ) (t : R) (a : K), Rep (Stands P Q I x y n) t a →
      n + l.length * capR < T64 → P.cfg.run S l t k = true → ∃ t' a', k t' = true ∧
      Rep (Stands P Q I x y (n + l.length * capR)) t' a' ∧ a - a' ∈ remGroup P.E Q I x y
  | [], n, t, a, ht, _, h => ⟨t, a, h, by simpa using ht, by simp⟩
  | w :: l, n, t, a, ht, hn, h => by
    rw [List.length_cons, add_mul, one_mul] at hn ⊢
    obtain ⟨t', a', h1, h2, h3⟩ := row_sound hP hF hS w ht (by omega) h
    obtain ⟨t'', a'', k1, k2, k3⟩ := run_sound hP hF hS l _ t' a' h2 (by omega) h1
    refine ⟨t'', a'', k1, k2.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
    convert AddSubgroup.add_mem _ h3 k3 using 1
    ring

theorem runs_sound (hP : P.ok = true) (hF : S.Fits P G Q) (hS : S.Sound G I x y) {k : R → Bool} :
    ∀ (l : List (List Row)) (n : ℕ) (t : R) (a : K), Rep (Stands P Q I x y n) t a →
      n + l.flatten.length * capR < T64 → P.cfg.runs S l t k = true → ∃ t' a', k t' = true ∧
      Rep (Stands P Q I x y (n + l.flatten.length * capR)) t' a' ∧ a - a' ∈ remGroup P.E Q I x y
  | [], n, t, a, ht, _, h => ⟨t, a, h, by simpa using ht, by simp⟩
  | w :: l, n, t, a, ht, hn, h => by
    rw [List.flatten_cons, List.length_append, add_mul] at hn ⊢
    obtain ⟨t', a', h1, h2, h3⟩ := run_sound hP hF hS w n t a ht (by omega) h
    obtain ⟨t'', a'', k1, k2, k3⟩ := runs_sound hP hF hS l _ t' a' h2 (by omega) h1
    refine ⟨t'', a'', k1, k2.mono fun _ _ _ hc => hc.mono (by omega), ?_⟩
    convert AddSubgroup.add_mem _ h3 k3 using 1
    ring

/-- What a state stands for: the tags are at most `2^62`. -/
abbrev State (P : Box) (Q : ℕ → Prop) (I : ℕ → K) (x y : K) : R → K → Prop :=
  Rep (Stands P Q I x y (2 ^ 62))

/-- **Soundness of a piece** of less than `2^16` rows: the states before and after it stand for the
same element, up to the remainder. -/
theorem piece_sound (hP : P.ok = true) (hF : S.Fits P G Q) (hS : S.Sound G I x y)
    {l : List (List Row)} (hl : l.flatten.length < 2 ^ 16) {s s' : R}
    (hs : State P Q I x y s a) (h : P.cfg.piece S l s s' = true) :
    ∃ b, State P Q I x y s' b ∧ a - b ∈ remGroup P.E Q I x y := by
  have h0 : 2 ^ 62 + l.flatten.length * capR < T64 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hl)) _)
      (by decide)
  obtain ⟨t, b, h1, h2, h3⟩ := runs_sound hP hF hS l _ s a hs h0 h
  obtain ⟨c, h4, h5⟩ := h2.same (P' := Stands P Q I x y (2 ^ 62)) (N := remGroup P.E Q I x y)
    (fun L v b hb hz => hb.mem hP hz) (fun L v b hb hv => by
      obtain ⟨f, k1, -, k3⟩ := hb.mod
      exact ⟨f, k1, hv.le, k3⟩) h1
  refine ⟨c, h4, ?_⟩
  convert AddSubgroup.add_mem _ h3 h5 using 1
  ring

end QED.Algebra.RowCert
