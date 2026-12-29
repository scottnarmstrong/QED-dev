/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.EliminationTest
public import QED.FourLoop.GroupV.Path.SectorTest
public import QED.FourLoop.GroupV.Path.Mean
public import QED.FourLoop.GroupV.Path.Common
public import QED.Algebra.RatCert.StoredFastSound

/-!
# The labels of a sector have their stored values

A stored value is a sum of columns with rational functions as coefficients. `HasValue` says that the
integral with a given packed label has a stored value. `SectorTest.hasValue`: if the tests of a
sector are accepted and the labels from other sectors have their stored values, then the labels of
the sector have their stored values.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Topology QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.RowCert (ev)
open QED.Algebra.RatCert (eval_append)
open QED.Algebra.CompactCert (force force_eq)

/-- The value of stored functions, where each column is an integral. -/
noncomputable def storedValueAt (F : ℕ → Factor) (V : StoredValue) (d z : ℝ) : ℂ :=
  V.val F (fun κ => prob.packVal 14 d z κ) (z : ℂ) ((d : ℂ) - 4)

/-- The integral with the packed label `κ` has the stored value `V`. -/
def HasValue (l : Filter ℝ) (F : ℕ → Factor) (κ : ℕ) (V : StoredValue) : Prop :=
  Gen l fun d z => prob.packVal 14 d z κ = storedValueAt F V d z

/-! ### The factors are not zero -/

/-- The value of a polynomial with natural coefficients at `z = 2 ^ 17` and `d - 4 = 2 ^ 23`. -/
noncomputable def ShortPoly.pointValue (p : ShortPoly) : ℕ :=
  ShortPoly.rec 0 (fun r i j _ s => Nat.add (Nat.shiftLeft r (17 * i + 23 * j)) s) p

/-- The factors below the number `n` are not zero at one point. -/
noncomputable def checkFactors (F : ℕ → Factor) (n : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (Bool.not (Nat.beq (ShortPoly.pointValue (F i).p)
    (ShortPoly.pointValue (F i).n))) s) n

/-- The number `pointValue` is the value of the polynomial. -/
theorem ShortPoly.pointValue_cast : ∀ p : ShortPoly,
    ((ShortPoly.pointValue p : ℕ) : ℤ) = ev (2 ^ 17) (2 ^ 23) p.pol
  | .z => by simp [ShortPoly.pointValue, ShortPoly.pol]
  | .c r i j l => by
    have h : ShortPoly.pointValue (.c r i j l) =
      r <<< (17 * i + 23 * j) + ShortPoly.pointValue l := rfl
    rw [h, Nat.shiftLeft_eq, Nat.cast_add, pointValue_cast l, ShortPoly.pol, map_add]
    simp only [map_mul, map_pow, map_natCast, QED.Algebra.RowCert.ev_px,
      QED.Algebra.RowCert.ev_py]
    push_cast
    rw [pow_add, pow_mul, pow_mul]
    ring_nf

/-- **The factors of an accepted list are generically not zero.** -/
theorem factors_ne_zero {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {F : ℕ → Factor} :
    ∀ {n : ℕ}, checkFactors F n = true →
      Gen l fun d z => ∀ i < n, ev (z : ℂ) ((d : ℂ) - 4) (F i).pol ≠ 0
  | 0, _ => gen_true fun _ _ i hi => absurd hi i.not_lt_zero
  | n + 1, h => by
    have h1 : lazyAnd (Bool.not (Nat.beq (ShortPoly.pointValue (F n).p)
      (ShortPoly.pointValue (F n).n))) (checkFactors F n) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 : ShortPoly.pointValue (F n).p ≠ ShortPoly.pointValue (F n).n :=
      Nat.ne_of_beq_eq_false h1.1
    have h5 : QED.Algebra.RowCert.Poly.eval (2 ^ 17 : ℤ) (2 ^ 23)
        ((F n).p.poly 1 ++ (F n).n.poly (-1)) ≠ 0 := by
      rw [eval_append, ShortPoly.eval_poly, ShortPoly.eval_poly, ← ShortPoly.pointValue_cast,
        ← ShortPoly.pointValue_cast]
      intro h6
      refine h2 ?_
      push_cast at h6
      have h7 : ((ShortPoly.pointValue (F n).p : ℕ) : ℤ) = (ShortPoly.pointValue (F n).n : ℕ) := by
        linear_combination h6
      exact_mod_cast h7
    have h3 := gen_ne hl h4 (m := 0) h5
    refine (h3.and (factors_ne_zero hl h4 h1.2)).mono fun d z h i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact h.2 i hi
    · have h6 := h.1
      rw [pv, eval_append, ShortPoly.eval_poly, ShortPoly.eval_poly] at h6
      rw [Factor.pol, map_sub]
      intro h7
      refine h6 ?_
      push_cast
      linear_combination h7

/-! ### Lists -/

/-- An entry of an accepted list is accepted. -/
theorem every_of_mem {α : Type} {f : α → Bool} : ∀ {l : List (List α)}, every f l = true →
    ∀ x ∈ l.flatten, f x = true
  | [], _, x, hx => by simp at hx
  | r :: l, h, x, hx => by
    have h1 : lazyAnd (List.rec true (fun x _ t => lazyAnd (f x) t) r) (every f l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · have h2 := h1.1
      clear h1 h
      induction r with
      | nil => simp at hx
      | cons y r ih =>
        have h3 : lazyAnd (f y) (List.rec true (fun x _ t => lazyAnd (f x) t) r) = true := h2
        rw [lazyAnd_eq, Bool.and_eq_true] at h3
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h3.1, ih hx h3.2]
    · exact every_of_mem h1.2 x hx

/-! ### One sector -/

/-- The relations of integration by parts, the changes of the loop momenta and the zero sectors that
the meanings of the relations use are true. -/
structure TrueSources (t : ℕ → Template) (m : ℕ → MomentumChange) (q : ℕ → ZeroSector) : Prop where
  /-- The relations of integration by parts. -/
  relation : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i,
    TemplateTrue (prob.packVal 14 d z) z ((d : ℂ) - 4) (t i)
  /-- The changes of the loop momenta. -/
  change : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i,
    MomentumChangeTrue (prob.packVal 14 d z) z (m i)
  /-- The sectors in which all integrals are zero. -/
  zero : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i,
    ZeroSectorTrue (prob.packVal 14 d z) (q i)

/-- **The tests of the common constants** give `TrueSources`. The trees `et`, `em` and `ez` say
where each entry comes from. -/
theorem trueSources_of_tests {cs : List Chg} {t₀ : Template} {m₀ : MomentumChange} {q₀ : ZeroSector}
    {t₁ t₂ : LookupTree Template} {m₁ m₂ : LookupTree MomentumChange}
    {q₁ q₂ : LookupTree ZeroSector}
    {et : LookupTree (Option (ℕ × ℕ))} {em : LookupTree (ℕ × ℕ)} {ez : LookupTree Unit}
    (hc : ∀ c ∈ cs, c.k < 17 ∧ c.k' < 17 ∧ prob.ChgOk c)
    (ht : (LookupTree.node t₀ t₁ t₂).all2 checkTemplate et = true)
    (hm : (LookupTree.node m₀ m₁ m₂).all2 (checkChange cs) em = true)
    (hq : (LookupTree.node q₀ q₁ q₂).all2 checkZeroSectorEntry ez = true) :
    TrueSources (LookupTree.get t₀ (.node t₀ t₁ t₂)) (LookupTree.get m₀ (.node m₀ m₁ m₂))
      (LookupTree.get q₀ (.node q₀ q₁ q₂)) where
  relation _ _ h1 h2 h3 h4 := (sources_of_tests hc ht hm hq h1 h2 h3 h4).1
  change _ _ h1 h2 h3 h4 := (sources_of_tests hc ht hm hq h1 h2 h3 h4).2.1
  zero _ _ h1 h2 h3 h4 := (sources_of_tests hc ht hm hq h1 h2 h3 h4).2.2

section

variable {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange} {q : ℕ → ZeroSector}
  {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ} {R : List (List Relation)}
  {Q : List (List RelationSource)} {S : List (List StoredLabel)}

/-- The relations of an accepted sector hold for the values of the table. -/
theorem SectorTest.checkRelation (h : SectorTest F t m q p G T a b R Q S) {r : Relation}
    (hr : r ∈ R.flatten) : QED.Algebra.RatCert.Replay.checkRelation a b p r = true := by
  have h1 := h.shape
  rw [lazyAnd_eq, Bool.and_eq_true] at h1
  refine checkRelation_of_split (every_of_mem h1.2 r hr) fun g hg => ?_
  have h2 := h.groups g hg
  rw [lazyAnd_eq, Bool.and_eq_true] at h2
  exact checkRelationInGroup_of_fast (every_of_mem h1.1 r hr) (every_of_mem h2.1 r hr)

/-- The value of a stored label in the table is its stored value. -/
theorem SectorTest.tableValue_eq (h : SectorTest F t m q p G T a b R Q S) {s : StoredLabel}
    (hs : s ∈ S.flatten) (J : ℕ → ℂ) (x y : ℂ) (hF : ∀ i < 64, ev x y (F i).pol ≠ 0) :
    tableValue p G (laneValue F J x y T) x y s.L = s.V.val F J x y := by
  have h1 := h.stored
  rw [lazyAnd_eq, Bool.and_eq_true] at h1
  refine storedLabel_sound h.params (every_of_mem h1.1 s hs) (every_of_mem h1.2 s hs)
    (fun g hg => ?_) J x y hF
  have h2 := h.groups g hg
  rw [lazyAnd_eq, Bool.and_eq_true] at h2
  exact every_of_mem h2.2 s hs

/-- **The relation `r` is true for the integrals**: with any table that has the labels of `r` at
their numbers, the combination of the integrals is zero for `d` near the limit. -/
def RelationTrue (l : Filter ℝ) (r : Relation) : Prop :=
  ∀ Tb : ℕ → Label, (∀ u ∈ r.list, Tb u.2.2.id = u.2.2) → Gen l fun d z =>
    ((r.rel id).map fun u => pv u.2 d z * prob.packVal 14 d z (Tb u.1).key).sum = 0

/-- The relations with an accepted meaning are true. -/
theorem SectorTest.relationTrue {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    (hs : TrueSources t m q) (h : SectorTest F t m q p G T a b R Q S) :
    ∀ u ∈ Q.flatten, RelationTrue l u.r := fun u hu _ htb =>
  relation_of_checkSource hl hi hs.relation hs.change hs.zero rfl (every_of_mem h.sources u hu) htb

/-- **The labels of a sector have their stored values.** The assumptions are the tests of the
sector, that its relations are true and that each label from another sector has its stored value. -/
theorem SectorTest.hasValue {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    (hF : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F i).pol ≠ 0)
    (h : SectorTest F t m q p G T a b R Q S) (hR : ∀ r ∈ R.flatten, RelationTrue l r)
    {N M : ℕ} {Tb : ℕ → Label} {B : List RelationBlock} (hB : EliminationTest N M Tb R B)
    (hin : ∀ i, N ≤ i → i < M → ∃ s ∈ S.flatten, s.L = Tb i ∧ HasValue l F s.L.key s.V)
    {s : StoredLabel} (hsS : s ∈ S.flatten) (hsM : s.L.id < M) (hsT : Tb s.L.id = s.L) :
    HasValue l F s.L.key s.V := by
  have hmem (C) (hC : C ∈ B) (x) (hx : x ∈ C.2) : x.1 ∈ R.flatten :=
    hB.relations ▸ List.mem_flatMap.2 ⟨C, hC, List.mem_map_of_mem hx⟩
  have htb (C) (hC : C ∈ B) (x) (hx : x ∈ C.2) := relationKeys_mem hB.labels _ (hmem C hC x hx)
  have h1 := sector_right hl h4 hB.order (p := p)
    (fun C hC x hx => h.checkRelation (hmem C hC x hx)) htb G
    (fun g u d z => laneValue F (fun κ => prob.packVal 14 d z κ) (z : ℂ) ((d : ℂ) - 4) T g u)
    (fun i d z => prob.packVal 14 d z (Tb i).key) (fun C hC x hx => ?_) (fun i hi => ?_) hB.le
    s.L.id (by omega)
  · refine (h1.and hF).mono fun d z h2 => ?_
    rw [← hsT, h2.1, hsT]
    exact h.tableValue_eq hsS _ _ _ h2.2
  · exact hR _ (hmem C hC x hx) _ fun v hv => htb C hC x hx v hv
  · obtain ⟨s', h2, h3, h5⟩ := hin i (by omega) (by omega)
    refine (h5.and hF).mono fun d z h6 => ?_
    rw [← h3, h6.1]
    exact (h.tableValue_eq h2 _ _ _ h6.2).symm

end

/-! ### Columns, incoming and exported labels -/

/-- The stored value is the label itself: one function, the number 1, in the column of the label. -/
noncomputable def isColumn (κ : ℕ) (V : StoredValue) : Bool :=
  lazyAnd (Nat.beq V.n 1) (lazyAnd (Nat.beq (functionInteger V.x 0) 1)
    (lazyAnd (Nat.beq (columnAndPowers V.x 0) κ) (lazyAnd (Nat.blt κ (2 ^ 64))
      (lazyAnd (Nat.beq (shortField V.x 0 480) 1)
        (withBlock V.B (shortField V.x 0 448) (fun b => lazyAnd (Nat.beq b.z 1)
          (Nat.beq (b.x / 2 ^ (b.b * shortField V.x 0 464) % 2 ^ b.b) (2 ^ (b.b - 1) + 1)))
          false)))))

/-- Reading a block and then a function of it. -/
theorem withBlock_map {α β : Type} (f : DigitBlock → α) (r : α) (h : α → β) :
    ∀ (B : DigitBlocks) (i : ℕ), h (withBlock B i f r) = withBlock B i (fun b => h (f b)) (h r)
  | .z, _ => rfl
  | .c _ _, 0 => rfl
  | .c _ B, i + 1 => withBlock_map f r h B i

/-- A property of the block that is read. -/
theorem withBlock_of {α : Type} {f : DigitBlock → α} {r : α} {g : DigitBlock → Bool}
    {P : α → Prop} (H : ∀ b, g b = true → P (f b)) : ∀ (B : DigitBlocks) (i : ℕ),
      withBlock B i g false = true → P (withBlock B i f r)
  | .z, _, h => absurd (show false = true from h) (by simp)
  | .c b _, 0, h => H b h
  | .c _ B, i + 1, h => withBlock_of H B i h

/-- **A column has its stored value.** -/
theorem hasValue_of_isColumn {l : Filter ℝ} {F : ℕ → Factor} {κ : ℕ} {V : StoredValue}
    (h : isColumn κ V = true) : HasValue l F κ V := by
  unfold isColumn at h
  simp only [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  replace h1 := Nat.eq_of_beq_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  replace h5 := Nat.eq_of_beq_eq_true h5
  have h7 : V.num 0 = 1 := by
    unfold StoredValue.num
    rw [h5]
    refine withBlock_of (P := fun q => q = 1) (fun b hb => ?_) V.B (shortField V.x 0 448) h6
    rw [Bool.and_eq_true] at hb
    have h8 := Nat.eq_of_beq_eq_true hb.1
    have h9 := Nat.eq_of_beq_eq_true hb.2
    have h10 : b.dig (1 * (shortField V.x 0 464 + 0) + 0) = 1 := by
      rw [DigitBlock.dig, Nat.add_zero, Nat.add_zero, Nat.one_mul, h9]
      push_cast
      ring
    rw [DigitBlock.pol, h8, QED.Algebra.RatCert.ofDigits, Finset.sum_range_one,
      Finset.sum_range_one, h10]
    simp
  refine gen_true fun d z => ?_
  have h8 : κ / 18446744073709551616 = 0 := by omega
  have h9 : κ % 18446744073709551616 = κ := by omega
  simp [storedValueAt, StoredValue.val, h1, h2, h3, h7, denominator, h8, h9]

/-- The entry `x` stands before the list `l` if `b` is true. -/
noncomputable def consIf {α : Type} (b : Bool) (x : α) (l : List α) : List α :=
  cif b then x :: l else l

/-- `consIf` in terms of `if`. -/
theorem consIf_eq {α : Type} (b : Bool) (x : α) (l : List α) :
    consIf b x l = if b = true then x :: l else l := by
  cases b <;> rfl

/-- The stored labels with a number below `N`: packed label and stored value. -/
noncomputable def exportedPairs (N : ℕ) (S : List (List StoredLabel)) : List (ℕ × StoredValue) :=
  List.rec [] (fun r _ s => List.rec s (fun t _ u =>
    consIf (Nat.blt t.L.id N) (t.L.key, t.V) u) r) S

/-- The stored labels with a number from `N` on that are not columns. -/
noncomputable def incomingPairs (N : ℕ) (S : List (List StoredLabel)) : List (ℕ × StoredValue) :=
  List.rec [] (fun r _ s => List.rec s (fun t _ u =>
    consIf (lazyAnd (Nat.ble N t.L.id) (Bool.not (isColumn t.L.key t.V))) (t.L.key, t.V) u) r) S

/-- The numbers of the stored labels as bits, together with the bits of `n`. -/
noncomputable def storedNumbers (S : List (List StoredLabel)) : ℕ → ℕ :=
  List.rec (fun n => n) (fun r _ s => List.rec s (fun t _ u n =>
    force (Nat.lor (twoPow t.L.id) n) u) r) S

/-- An exported pair belongs to a stored label. -/
theorem exists_of_mem_exportedPairs {N : ℕ} {x : ℕ × StoredValue} :
    ∀ {S : List (List StoredLabel)}, x ∈ exportedPairs N S →
      ∃ t ∈ S.flatten, t.L.id < N ∧ x = (t.L.key, t.V)
  | [], h => absurd (show x ∈ ([] : List _) from h) (by simp)
  | r :: S, h => by
    induction r with
    | nil =>
      obtain ⟨t, h1, h2⟩ := exists_of_mem_exportedPairs (S := S) h
      exact ⟨t, by simpa using h1, h2⟩
    | cons t r ih =>
      have h1 : x ∈ consIf (Nat.blt t.L.id N) (t.L.key, t.V) (exportedPairs N (r :: S)) := h
      have h2 (h3 : x ∈ exportedPairs N (r :: S)) :
          ∃ t' ∈ (List.flatten ((t :: r) :: S)), t'.L.id < N ∧ x = (t'.L.key, t'.V) := by
        obtain ⟨t', h4, h5⟩ := ih h3
        exact ⟨t', List.mem_cons_of_mem _ h4, h5⟩
      rw [consIf_eq] at h1
      split_ifs at h1 with h3
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact ⟨t, List.mem_cons_self, by simpa using h3, rfl⟩
        · exact h2 h1
      · exact h2 h1

/-- A stored label from another sector is a column or one of the incoming pairs. -/
theorem mem_incomingPairs {N : ℕ} {t : StoredLabel} (hN : N ≤ t.L.id) :
    ∀ {S : List (List StoredLabel)}, t ∈ S.flatten →
      isColumn t.L.key t.V = true ∨ (t.L.key, t.V) ∈ incomingPairs N S
  | [], h => by simp at h
  | r :: S, h => by
    induction r with
    | nil => exact mem_incomingPairs hN (S := S) (by simpa using h)
    | cons t' r ih =>
      have h1 : incomingPairs N ((t' :: r) :: S) = consIf (lazyAnd (Nat.ble N t'.L.id)
        (Bool.not (isColumn t'.L.key t'.V))) (t'.L.key, t'.V) (incomingPairs N (r :: S)) := rfl
      rw [h1, consIf_eq, lazyAnd_eq]
      rcases List.mem_cons.1 (show t ∈ t' :: (r ++ S.flatten) from h) with rfl | h2
      · rw [Nat.ble_eq_true_of_le hN, Bool.true_and]
        cases h3 : isColumn t.L.key t.V
        exacts [.inr List.mem_cons_self, .inl rfl]
      · refine (ih h2).imp_right fun h3 => ?_
        split_ifs
        exacts [List.mem_cons_of_mem _ h3, h3]

/-- The entries of the table for the stored labels, part by part. -/
noncomputable def storedEntries (T : ℕ → Label) (S : List (List StoredLabel)) : List (List Label) :=
  List.rec [] (fun r _ s => List.rec [] (fun t _ u => T t.L.id :: u) r :: s) S

/-- The stored labels without their functions, part by part. -/
noncomputable def storedKeys (S : List (List StoredLabel)) : List (List Label) :=
  List.rec [] (fun r _ s => List.rec [] (fun t _ u => t.L :: u) r :: s) S

/-- If the two lists are the same, each stored label is the entry of the table at its number. -/
theorem storedKeys_mem {T : ℕ → Label} : ∀ {S : List (List StoredLabel)},
    storedEntries T S = storedKeys S → ∀ t ∈ S.flatten, T t.L.id = t.L
  | [], _, t, ht => by simp at ht
  | r :: S, h, t, ht => by
    obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 (show (List.rec [] (fun t _ u => T t.L.id :: u) r :
      List Label) :: storedEntries T S = List.rec [] (fun t _ u => t.L :: u) r :: storedKeys S
      from h)
    rw [List.flatten_cons, List.mem_append] at ht
    refine ht.elim (fun ht => ?_) (storedKeys_mem h2 t)
    clear h h2
    induction r with
    | nil => simp at ht
    | cons t' r ih =>
      obtain ⟨h3, h4⟩ := List.cons_eq_cons.1 h1
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [h3, ih (.inl ht) h4 ht]

/-- A bit of `storedNumbers` that is not in `n` belongs to a stored label. -/
theorem exists_of_testBit {i : ℕ} : ∀ {S : List (List StoredLabel)} {n : ℕ},
    (storedNumbers S n).testBit i = true → n.testBit i = true ∨ ∃ t ∈ S.flatten, t.L.id = i
  | [], _, h => .inl h
  | r :: S, n, h => by
    induction r generalizing n with
    | nil =>
      refine (exists_of_testBit (S := S) h).imp_right ?_
      rintro ⟨t, h1, h2⟩
      exact ⟨t, by simpa using h1, h2⟩
    | cons t r ih =>
      have h1 : (force (twoPow t.L.id ||| n) (storedNumbers (r :: S))).testBit i = true := h
      rw [force_eq] at h1
      rcases ih _ h1 with h2 | ⟨t', h4, h5⟩
      · rw [Nat.testBit_lor, Bool.or_eq_true, show twoPow t.L.id = 2 ^ t.L.id from by
          simp [twoPow], Nat.testBit_two_pow] at h2
        rcases h2 with h2 | h2
        · exact .inr ⟨t, List.mem_cons_self, by simpa using h2⟩
        · exact .inl h2
      · exact .inr ⟨t', List.mem_cons_of_mem _ h4, h5⟩

/-- The labels that connect a sector with the other sectors. `X` are the stored labels of the
sector, `Y` the labels that it needs from other sectors. -/
structure LabelTest (N M : ℕ) (Tb : ℕ → Label) (S : List (List StoredLabel))
    (X Y : List (ℕ × StoredValue)) : Prop where
  /-- The stored labels are entries of the table. -/
  table : storedEntries Tb S = storedKeys S
  /-- Every label from another sector is stored. -/
  numbers : Nat.beq (Nat.div (storedNumbers S 0) (2 ^ N) % 2 ^ (M - N)) (2 ^ (M - N) - 1) = true
  /-- The stored labels of the sector. -/
  exported : exportedPairs N S = X
  /-- The labels from other sectors that are not columns. -/
  incoming : incomingPairs N S = Y

/-- The labels that connect a sector with the other sectors, and the list `Q` with the meanings of
its relations. -/
structure LinkTest (N M : ℕ) (Tb : ℕ → Label) (R : List (List Relation))
    (Q : List (List RelationSource)) (S : List (List StoredLabel)) (X Y : List (ℕ × StoredValue)) :
    Prop extends LabelTest N M Tb S X Y where
  /-- The meanings belong to the relations, part by part. -/
  sources : R = Q.map (List.map RelationSource.r)

/-- What the results of the sectors assume: the dimension is near 4 and not 4, it is outside the
exceptional dimensions, the factors are not zero, and the relations that the sectors use are true.
-/
structure PathAssumptions (l : Filter ℝ) (F : ℕ → Factor) (t : ℕ → Template)
    (m : ℕ → MomentumChange) (q : ℕ → ZeroSector) : Prop where
  /-- The dimension is near 4. -/
  le : l ≤ 𝓝 4
  /-- The dimension is not 4. -/
  ne : ∀ᶠ d in l, d ≠ 4
  /-- The dimension is not exceptional. -/
  irr : ∀ᶠ d : ℝ in l, Irr d
  /-- The factors of the denominators are not zero. -/
  factors : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F i).pol ≠ 0
  /-- The relations, changes of the loop momenta and zero sectors are true. -/
  sources : TrueSources t m q

/-- Under these assumptions the labels of the list have their stored values. -/
def HaveValues (F : ℕ → Factor) (t : ℕ → Template) (m : ℕ → MomentumChange) (q : ℕ → ZeroSector)
    (X : List (ℕ × StoredValue)) : Prop :=
  ∀ l : Filter ℝ, PathAssumptions l F t m q → ∀ x ∈ X, HasValue l F x.1 x.2

/-- **The result of a sector**: if the labels `Y` have their stored values, then the labels `X` have
theirs. -/
def SectorResult (F : ℕ → Factor) (t : ℕ → Template) (m : ℕ → MomentumChange) (q : ℕ → ZeroSector)
    (X Y : List (ℕ × StoredValue)) : Prop :=
  ∀ l : Filter ℝ, PathAssumptions l F t m q → (∀ y ∈ Y, HasValue l F y.1 y.2) →
    ∀ x ∈ X, HasValue l F x.1 x.2

/-- **The tests of a sector give its result**, if its relations are true. -/
theorem SectorTest.result_of_relations {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ}
    {R : List (List Relation)} {Q : List (List RelationSource)} {S : List (List StoredLabel)}
    {N M : ℕ} {Tb : ℕ → Label} {B : List RelationBlock} {X Y : List (ℕ × StoredValue)}
    (h : SectorTest F t m q p G T a b R Q S) (hB : EliminationTest N M Tb R B)
    (hL : LabelTest N M Tb S X Y) (hR : ∀ l : Filter ℝ, PathAssumptions l F t m q →
      ∀ r ∈ R.flatten, RelationTrue l r) : SectorResult F t m q X Y := by
  intro l ha hY x hx
  have htab := storedKeys_mem hL.table
  rw [← hL.exported] at hx
  obtain ⟨u, hu, hN, rfl⟩ := exists_of_mem_exportedPairs hx
  refine h.hasValue ha.le ha.ne ha.factors (hR l ha) hB (fun i h1 h2 => ?_) hu (hN.trans_le hB.le)
    (htab u hu)
  have h3 : (storedNumbers S 0).testBit i = true := by
    have h5 : storedNumbers S 0 / 2 ^ N % 2 ^ (M - N) = 2 ^ (M - N) - 1 :=
      Nat.eq_of_beq_eq_true hL.numbers
    have h6 := congrArg (Nat.testBit · (i - N)) h5
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one,
      show i - N < M - N by omega, decide_true, Bool.true_and, Nat.sub_add_cancel h1] at h6
    exact h6
  obtain ⟨v, hv, rfl⟩ := (exists_of_testBit h3).resolve_left (by simp)
  refine ⟨v, hv, (htab v hv).symm, ?_⟩
  rcases mem_incomingPairs h1 hv with h6 | h6
  · exact hasValue_of_isColumn h6
  · exact hY _ (hL.incoming ▸ h6)

/-- **The three tests of a sector give its result.** -/
theorem SectorTest.result {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ}
    {R : List (List Relation)} {Q : List (List RelationSource)} {S : List (List StoredLabel)}
    {N M : ℕ} {Tb : ℕ → Label} {B : List RelationBlock} {X Y : List (ℕ × StoredValue)}
    (h : SectorTest F t m q p G T a b R Q S) (hB : EliminationTest N M Tb R B)
    (hL : LinkTest N M Tb R Q S X Y) : SectorResult F t m q X Y :=
  h.result_of_relations hB hL.toLabelTest fun l ha r hr => by
    rw [hL.sources, ← List.map_flatten] at hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    exact h.relationTrue ha.le ha.irr ha.sources u hu

/-- **From sector to sector.** The labels `Y` that a sector takes from other sectors are entries of
the lists `E` of labels that have their stored values. The pair `i` of `I` gives the list and the
place in the list. -/
theorem SectorResult.haveValues {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {X Y : List (ℕ × StoredValue)} (h : SectorResult F t m q X Y)
    (E : List (List (ℕ × StoredValue))) (I : List (ℕ × ℕ))
    (hI : Y.map some = I.map fun i => (E[i.1]?.getD [])[i.2]?)
    (hE : ∀ Z ∈ E, HaveValues F t m q Z) : HaveValues F t m q X := by
  intro l hl
  refine h l hl fun y hy => ?_
  have h1 : some y ∈ Y.map some := List.mem_map_of_mem hy
  rw [hI] at h1
  obtain ⟨i, -, h2⟩ := List.mem_map.1 h1
  rcases h3 : E[i.1]? with _ | Z
  · simp [h3] at h2
  · rw [h3, Option.getD_some] at h2
    exact hE Z (List.mem_of_getElem? h3) l hl y (List.mem_of_getElem? h2)

/-- No list of labels. -/
theorem haveValues_nil {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} : ∀ Z ∈ ([] : List (List (ℕ × StoredValue))), HaveValues F t m q Z :=
  fun _ h => absurd h List.not_mem_nil

/-- One more list of labels that have their stored values. -/
theorem haveValues_cons {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {X : List (ℕ × StoredValue)} {E : List (List (ℕ × StoredValue))}
    (h : HaveValues F t m q X) (hE : ∀ Z ∈ E, HaveValues F t m q Z) :
    ∀ Z ∈ X :: E, HaveValues F t m q Z :=
  List.forall_mem_cons.2 ⟨h, hE⟩

end QED.FourLoop.GroupV.Path

end
