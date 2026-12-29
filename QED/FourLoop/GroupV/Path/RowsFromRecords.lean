/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongProduct
public import QED.Algebra.RatCert.LongStored
public import QED.Algebra.RatCert.LongSound
public import QED.FourLoop.GroupV.Path.InsertedRows
public import QED.FourLoop.GroupV.Path.TablesFromRows

/-!
# The rows along the path as stored records

A row of the tables along the path has three forms: a combination of integrals, the same after the
elimination of the labels with many lines (`UpperTests`), and a stored value in the usual integrals
(`InsertedRows`). `RowTest` compares them, and `hasRowValue_of_tests` says that the row, times
powers `w` of factors, has its stored value. The values of the labels use one table of factors `F`,
the rows another one `F₂`. Factors of a row that are not in `F` are the powers `w` over `F₂`.

`PathTables.ofRecords` gives the tables along the path. Their entries are the entries
`LongRelation.entry` of records, as in the test of the products, divided by `w`; `RelationTest` is
this test for one long relation.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Poly ev)
open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq)

/-- A denominator is not zero where the factors are not zero. -/
private theorem denominator_ne_zero {F : ℕ → Factor} {x y : ℂ}
    (h : ∀ i < 64, ev x y (F i).pol ≠ 0) {k : ℕ} (hk : k ≠ 0) (E : ℕ) :
    denominator F x y k E ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 hk)
    (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h i (Finset.mem_range.1 hi)))

/-- `r'` is a form of the long relation `r`: the record, the common denominator, the sum, the labels
and the cofactor of the sum are the same. The constants in the cofactors may differ, they depend on
the class of a group. -/
def IsFormOf (r' r : LongRelation) : Prop :=
  r'.V = r.V ∧ r'.K = r.K ∧ r'.E = r.E ∧ r'.M = r.M ∧ r'.labs = r.labs ∧
    cofactorInteger r'.v = cofactorInteger r.v ∧ cofactorPowers r'.v = cofactorPowers r.v

/-- **The tests of a long relation** in `G` groups of lanes with the parameters `p`. The group `g`
has the class `cls g` and the form `form g` of the relation, and `compared g` says how many powers
of `d - 4` are compared in its lanes; all powers for `compared g = 0`. -/
structure RelationTest (F : ℕ → Factor) (p : ℕ → PackParams) (G : ℕ) (r : LongRelation)
    (cls : ℕ → DigitClass) (compared : ℕ → ℕ) (form : ℕ → LongRelation) : Prop where
  /-- Each function of the record belongs to one term. -/
  shape : checkLongShape r = true
  /-- The forms for the groups belong to the relation. -/
  same : ∀ g < G, IsFormOf (form g) r
  /-- In the forms for the groups each function of the record belongs to one term. -/
  shapes : ∀ g < G, checkLongShape (form g) = true
  /-- The sum in each group. -/
  groups : ∀ g < G, checkLongInGroup F (p g) (cls g) (compared g) g (form g) = true

/-! ### One row -/

/-- The polynomial `E` is the product `f` of an integer and powers of the factors in the table `F`,
tested as an equality of numbers of the parameters `P`. -/
noncomputable def checkProductForm (F : ℕ → Factor) (P : PackParams) (f : Cofactor) (E : Poly) :
    Bool :=
  lazyAnd (lazyAnd (checkCofactor F ⟨P.w, P.nz⟩ f) (lazyAnd (cofactorOrdered f)
    (Nat.blt (cofactorPowers f) (twoPow 320)))) <|
  lazyAnd (polyInBox 0 0 P.nz P.nh E) <|
  lazyAnd (force (cofactorBounds F f) fun B =>
    lazyAnd (lazyAnd (Nat.blt (Nat.mod (Nat.shiftRight B 20) (twoPow 20)) P.nz)
      (Nat.blt (Nat.shiftRight B 40) P.nh))
      (Nat.blt (Nat.mul 2 (Nat.add (twoPow (Nat.mod B (twoPow 20))) (polySize E))) (twoPow P.w)))
    (Nat.beq (polyPart P true E) (Nat.add (cofactorValue f) (polyPart P false E)))

/-- **An accepted polynomial has the value of the product.** -/
theorem pv_eq_of_checkProductForm {F : ℕ → Factor} {P : PackParams} {f : Cofactor} {E : Poly}
    (h : checkProductForm F P f E = true) (d z : ℝ) :
    pv E d z = denominator F (z : ℂ) ((d : ℂ) - 4) (cofactorInteger f) (cofactorPowers f) := by
  simp only [checkProductForm, lazyAnd_eq, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
  rw [show ∀ n, twoPow n = 2 ^ n from fun _ => rfl] at h3
  obtain ⟨q, b, dz, de, hb, hdz, hde, hB, hq, hval, hev⟩ := cofactorSound F ⟨P.w, P.nz⟩ f h1 h2 h3
  clear h3
  have h9 : cofactorBounds F f % 2 ^ 20 = b := by omega
  have h10 : (cofactorBounds F f >>> 20) % 2 ^ 20 = dz := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h11 : cofactorBounds F f >>> 40 = de := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h12 : dz < P.nz := h10 ▸ h5
  have h13 : de < P.nh := h11 ▸ h6
  have h14 : 2 * (2 ^ b + polySize E) < 2 ^ P.w := h9 ▸ h7
  have h15 : Bd (q * 1) (2 ^ b * 1) (1 + dz) (1 + de) := hq <| by
    rw [show (1 : Algebra.RowCert.Pol2) = ofDigits (fun _ _ => 1) 1 1 by simp [ofDigits]]
    exact Bd.ofDigits fun _ _ _ _ => by simp
  have h16 := polyInBox_sound h4 ((Fac.intCast (-1)).mono (q' := 1) (by simp) le_rfl le_rfl)
  have h17 := eq_zero_of_dvd (((h15.mono (B' := 2 ^ b) (by simp) (by omega) (by omega))).add h16)
    (by rwa [one_mul]) le_rfl (Dvd.intro 0 ?_)
  · have h18 : q = polOf E := by
      push_cast at h17
      linear_combination h17
    rw [← hev, h18]
    exact (ev_polOf _ _ E).symm
  · have h18 := polyPart_sub P E
    rw [h8, Nat.add_eq, Nat.cast_add, ← hval] at h18
    simp only [map_add, map_mul, map_one, map_intCast, Int.cast_id]
    rw [← h18]
    push_cast
    ring

/-- The combination `Row`, times the powers `w` of the factors in the table `F₂`, has the stored
value `V` over the table `F`. -/
def HasRowValue (l : Filter ℝ) (F F₂ : ℕ → Factor) (Row : Side) (w : ℕ) (V : StoredValue) : Prop :=
  Gen l fun d z =>
    sideVal Row d z * denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 w = storedValueAt F V d z

/-- **The tests that connect the three forms of a row**: the combination `Row`, the eliminated row
`U` with its records, and the row `W` with inserted values. The multiple of the row is the product
`f`, and this is the product in `W` times the powers `w`. -/
structure RowTest (F₂ : ℕ → Factor) (P : PackParams) (Row : Side) (U : UpperRow) (J : ℕ)
    (record : ℕ → StoredValue) (W : InsertedRow) (f : Cofactor) (w : ℕ) : Prop where
  /-- The eliminated row is the row. -/
  side : sidesAgree P Row U.side = true
  /-- The records are the same. -/
  records : W.parts.map Prod.fst = (List.range J).map record
  /-- The multiple is a product of powers of factors. -/
  factor : checkProductForm F₂ P f U.factor = true
  /-- The integer of this product. -/
  integer_eq : cofactorInteger f = W.integer
  /-- The integer is not zero. -/
  integer_ne_zero : W.integer ≠ 0
  /-- The powers of this product. -/
  powers_eq : ∀ i < 64, factorPower (cofactorPowers f) i = factorPower W.powers i + factorPower w i

/-- **A row from its three forms.** -/
theorem RowTest.hasRowValue {F F₂ : ℕ → Factor} {P : PackParams} {Row : Side} {U : UpperRow} {J : ℕ}
    {record : ℕ → StoredValue} {W : InsertedRow} {f : Cofactor} {w : ℕ}
    (h : RowTest F₂ P Row U J record W f w) {l : Filter ℝ}
    (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    (hU : Gen l fun d z => pv U.factor d z * sideVal U.side d z =
      ∑ j ∈ Finset.range J, storedValueAt F₂ (record j) d z)
    (hW : Gen l fun d z => (W.parts.map fun q => storedValueAt F₂ q.1 d z).sum =
      denominator F₂ (z : ℂ) ((d : ℂ) - 4) W.integer W.powers * storedValueAt F W.sum.V d z) :
    HasRowValue l F F₂ Row w W.sum.V := by
  refine ((hU.and hW).and hF₂).mono fun d z ⟨⟨h1, h2⟩, h3⟩ => ?_
  have h4 : (W.parts.map fun q => storedValueAt F₂ q.1 d z).sum =
      ∑ j ∈ Finset.range J, storedValueAt F₂ (record j) d z := by
    have h5 := congrArg (fun L => (L.map fun V => storedValueAt F₂ V d z).sum) h.records
    simp only [List.map_map] at h5
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    exact h5
  have h5 : denominator F₂ (z : ℂ) ((d : ℂ) - 4) (cofactorInteger f) (cofactorPowers f) =
      denominator F₂ (z : ℂ) ((d : ℂ) - 4) W.integer W.powers *
        denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 w := by
    simp only [denominator, h.integer_eq, Nat.cast_one, one_mul, mul_assoc,
      ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [← pow_add]
    exact congrArg _ (h.powers_eq i (Finset.mem_range.1 hi))
  refine mul_left_cancel₀ (denominator_ne_zero h3 h.integer_ne_zero W.powers) ?_
  rw [← h2, h4, ← h1, pv_eq_of_checkProductForm h.factor, h5, sideVal_eq_of_sidesAgree h.side]
  ring

/-- **A row from the tests of its files**: the elimination of the labels with many lines, the
relations it uses, the insertion of the values, and the connection of the three forms. The values
`Y` that are inserted are entries of the lists `E` of values that are proved in the sectors; the
pair `i` of `I` gives the list and the place in the list. The relations can use other common tables
`t'`, `m'`, `q'` than the sectors. -/
theorem hasRowValue_of_tests {F F₂ : ℕ → Factor} {t t' : ℕ → Template} {m m' : ℕ → MomentumChange}
    {q q' : ℕ → ZeroSector} {l : Filter ℝ} (hl : PathAssumptions l F t m q)
    (hl' : PathAssumptions l F t' m' q')
    (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    {label vector : ℕ → Label} {relation : ℕ → Relation} {R a b N G J : ℕ} {P : ℕ → PackParams}
    {row : ℕ → UpperRow} {part : ℕ → List (List UpperColumn)} {record : ℕ → ℕ → StoredValue}
    {low start used used' : ℕ → ℕ}
    (hU : UpperTest label vector relation R a b N P G row J part record low start used used')
    {K : ℕ} {Q : ℕ → List (List RelationSource)} {first : ℕ → ℕ} (h0 : first 0 = 0)
    (hK : first K = R) (hR : ∀ k < K, RelationsTest t' m' q' label relation (Q k) (first k)
      (first (k + 1)))
    {p : ℕ → PackParams} {G' : ℕ} {T : ℕ → ℕ} {Tb : ℕ → Label} {n : ℕ} {S : List (List StoredLabel)}
    {rows : List (List InsertedRow)} {Y : List (ℕ × StoredValue)}
    (hI : InsertionTest F F₂ p G' T Tb n S rows Y) (E : List (List (ℕ × StoredValue)))
    (I : List (ℕ × ℕ)) (hY : Y.map some = I.map fun i => (E[i.1]?.getD [])[i.2]?)
    (hE : ∀ Z ∈ E, HaveValues F t m q Z) {g : ℕ} (hg : g < G) {W : InsertedRow}
    (hW : W ∈ rows.flatten) {P' : PackParams} {Row : Side} {f : Cofactor} {w : ℕ}
    (h : RowTest F₂ P' Row (row g) J (fun j => record j g) W f w) :
    HasRowValue l F F₂ Row w W.sum.V := by
  have h1 : ∀ k ≤ K, ∀ r < first k, Gen l fun d z => (((relation r).rel id).map fun u =>
      QED.FourLoop.GroupV.Path.pv u.2 d z * prob.packVal 14 d z (label u.1).key).sum = 0 := by
    intro k
    induction k with
    | zero => intro _ r hr; omega
    | succ k ih =>
      intro hk r hr
      rcases lt_or_ge r (first k) with h2 | h2
      exacts [ih (Nat.le_of_succ_le hk) r h2, (hR k hk).relation_true hl' h2 hr]
  refine h.hasRowValue hF₂ (hU.mul_sideVal_eq (hK ▸ h1 K le_rfl) hg F₂) (hI.row_eq hl.factors ?_ hW)
  exact SectorResult.haveValues (fun _ _ h => h) E I hY hE l hl

/-! ### The tables along the path -/

/-- **The tables along the path from the stored values of the rows.** The columns are the integrals
with the packed labels `κ`; the entries of the row `i` are the coefficients of its value `value i`,
divided by the powers `w i`. -/
noncomputable def PathTables.ofRowValues {l : Filter ℝ} {n N : ℕ} {hn : n ≤ N} {Row : Fin N → Side}
    {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]} {F F₂ : ℕ → Factor}
    {w : ℕ → ℕ} {value : ℕ → StoredValue} {κ : Fin N → ℕ} {V : Fin N → Fin N → ℝ → ℝ → ℂ}
    {p : Fin N → ℤ[X]}
    (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    (hB : ∀ i < N + n, HasRowValue l F F₂ (functionOrSlope hn Row i) (w i) (value i))
    (hκ : Function.Injective κ)
    (h : ∀ i < N + n, ∀ a < (value i).n, ∃ j, κ j = columnAndPowers (value i).x a % 2 ^ 64)
    (hP : HasProducts l hn Row den e m (fun i j d z =>
      (value i).coefficient F (κ j) (z : ℂ) ((d : ℂ) - 4) /
        denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i)) V p) : PathTables l hn Row den e m :=
  .ofRows (u := fun j d z => prob.packVal 14 d z (κ j)) (fun i hi =>
    ((hB i hi).and hF₂).mono fun d z ⟨h1, h2⟩ => by
      rw [eq_div_of_mul_eq (denominator_ne_zero h2 one_ne_zero (w i)) h1,
        storedValueAt, StoredValue.val_eq_sum_coefficient hκ (h i hi), Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => (div_mul_eq_mul_div _ _ _).symm) hP

/-- **The tables along the path from records.** The row `i` is the value of the record of the long
relation `r i`, whose labels are the usual integrals `L j`, divided by the powers `w i`. The entries
of the tables are the entries of these records, divided by the same powers. -/
noncomputable def PathTables.ofRecords {l : Filter ℝ} {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side}
    {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]} {F₂ : ℕ → Factor}
    {r : ℕ → LongRelation} {w : ℕ → ℕ} {L : Fin N → Label} {V : Fin N → Fin N → ℝ → ℝ → ℂ}
    {p : Fin N → ℤ[X]}
    (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    (hr : ∀ i < N + n, checkLongShape (r i) = true)
    (hL : Function.Injective fun j => (L j).key)
    (h : ∀ i < N + n, ∀ u ∈ (r i).list, ∃ j, L j = u.2.2)
    (hB : ∀ i < N + n, Gen l fun d z => sideVal (functionOrSlope hn F i) d z *
      denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i) = storedValueAt F₂ (r i).V d z)
    (hP : HasProducts l hn F den e m (fun i j d z =>
      (r i).entry F₂ (z : ℂ) ((d : ℂ) - 4) (L j).key /
        denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i)) V p) :
    PathTables l hn F den e m :=
  .ofRows (u := fun j d z => prob.packVal 14 d z (L j).key) (fun i hi =>
    ((hB i hi).and hF₂).mono fun d z ⟨h1, h2⟩ => by
      rw [eq_div_of_mul_eq (denominator_ne_zero h2 one_ne_zero (w i)) h1, storedValueAt,
        LongRelation.record_eq_sum (hr i hi) _ _ hL (h i hi), Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => (div_mul_eq_mul_div _ _ _).symm) hP

end QED.FourLoop.GroupV.Path

end
