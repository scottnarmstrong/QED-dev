/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.JoinedLists
public import QED.FourLoop.GroupV.Relations.NextFiles

/-!
# Joining lists, 5248 bits

The theorems of `JoinedColumns.lean` and `JoinedLists.lean` for the 24-order certificates. The
numeric check and the ranges are the same. Each file and each table has a common denominator of its
own; they are in two lists next to the lists of the files and of the tables.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset

namespace QED.FourLoop.GroupV.Relations.Next

/-- Join closing rows using breaks in each file and the consecutive offsets in each table. -/
theorem joined_columns {nF nJ : ℕ} {F : Fin nF → File} {J : Fin nJ → File} {p : Fin nF → ℕ}
    {q : Fin nJ → ℕ} (hp : ∀ i, (p i : ℤ) ≠ 0) (hq : ∀ x, (q x : ℤ) ≠ 0)
    (ja : Fin nF → ℕ → ℕ) (h0 : 0 < nJ)
    (hm : ∀ i, ∀ x < nJ, ja i x ≤ ja i (x + 1)) (hb : ∀ i, ja i nJ ≤ NC)
    (_ht : ∀ x : Fin nJ, ∑ i, (ja i (x + 1) - ja i x) ≤ NC)
    (hF : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → ja i 0 ≤ c)
    (hV : ∀ i, ∀ c < NC, ja i nJ ≤ c → ∀ L ∈ (F i).labs c, zeroLab (unp (F i).fam L) = true)
    (hJ : ∀ x, Next.File.Good (J x))
    (hJ2 : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls)
    (hS : ∀ (i : Fin nF) (x : Fin nJ), ja i x < ja i (x + 1) →
      SameR (p i) (q x) (F i) (J x) (ja i x) (∑ j with j < i, (ja j (x + 1) - ja j x))
        0 (ja i (x + 1) - ja i x)) :
    ∃ φ : Fin nF → ℕ → Fin nJ × ℕ,
      Joined F J (fun i => p i) (fun x => q x) φ (fun i => ja i nJ)
        (columnRest fun x => ∑ i, (ja i (x + 1) - ja i x)) := by
  classical
  let len (x : Fin nJ) (i : Fin nF) := ja i (x + 1) - ja i x
  let off (x : Fin nJ) := columnPrefix (len x)
  have step (x : Fin nJ) (i : Fin nF) : off x (i + 1) = off x i + len x i :=
    prefix_succ (len x) i
  have end_off (x : Fin nJ) : off x nF = ∑ i, len x i := prefix_end (len x)
  have mono_off (x : Fin nJ) : Monotone (off x) := prefix_mono (len x)
  let source (i : Fin nF) (c : ℕ) (x : Fin nJ) := ja i x ≤ c ∧ c < ja i (x + 1)
  have cover (i : Fin nF) (c : ℕ) (hc : c < NC) (hs : c < ja i nJ) (hne : (F i).labs c ≠ []) :
      ∃ x, source i c x :=
    interval_cover (hF i c hc hne) hs
  let place (i : Fin nF) (c : ℕ) (x : Fin nJ) : Fin nJ × ℕ :=
    (x, off x i + (c - ja i x))
  let φ (i : Fin nF) (c : ℕ) : Fin nJ × ℕ :=
    if h : ∃ x, source i c x then place i c (Classical.choose h) else (⟨0, h0⟩, 0)
  have at_source {i c x} (hs : source i c x) : φ i c = place i c x := by
    have hex : ∃ x, source i c x := ⟨x, hs⟩
    have he : Classical.choose hex = x :=
      interval_unique (hm i) (Classical.choose_spec hex) hs
    change (if h : ∃ x, source i c x then place i c (Classical.choose h) else _) = _
    rw [dite_eq_left hex, he]
  have at_place {i c x} (hs : source i c x) :
      off x i ≤ (place i c x).2 ∧ (place i c x).2 < off x (i + 1) := by
    rcases hs with ⟨ha, hc⟩
    rw [step]
    change off x i ≤ off x i + (c - ja i x) ∧
      off x i + (c - ja i x) < off x i + (ja i (x + 1) - ja i x)
    omega
  refine ⟨φ, hp, hq, hJ, hJ2, ?_, ?_, ?_, ?_, hV⟩
  · intro i c hc hstop hne
    obtain ⟨x, hs⟩ := cover i c hc hstop hne
    rw [at_source hs]
    rcases hs with ⟨ha, hc'⟩
    have hd : ja i x + (c - ja i x) = c := by omega
    have h := ((hS i x (ha.trans_lt hc')).same (c - ja i x) (Nat.zero_le _) (by omega)).1
    rw [hd] at h
    exact h
  · intro i c hc j d hd hstop hstop' hne hne' he
    obtain ⟨x, hx⟩ := cover i c hc hstop hne
    obtain ⟨y, hy⟩ := cover j d hd hstop' hne'
    rw [at_source hx, at_source hy] at he
    have hxy : x = y := congrArg Prod.fst he
    subst y
    have hy' := at_place hy
    rw [← he] at hy'
    have hij := interval_unique (fun k _ => mono_off x (Nat.le_succ k)) (at_place hx) hy'
    subst j
    have hd' : off x i + (c - ja i x) = off x i + (d - ja i x) := congrArg Prod.snd he
    exact ⟨rfl, by have := hx.1; have := hy.1; omega⟩
  · intro x d hd
    change (x, d) ∈ columnRest (fun y => ∑ i, len y i) ↔ _
    simp only [columnRest, mem_filter, mem_product, mem_univ, mem_range, true_and, hd]
    rw [← end_off]
    constructor
    · intro hRest i c hc hstop hne he
      obtain ⟨y, hy⟩ := cover i c hc hstop hne
      rw [at_source hy] at he
      have hxy : y = x := congrArg Prod.fst he
      subst y
      have hlt := (at_place hy).2
      rw [he] at hlt
      exact (not_lt_of_ge hRest) (hlt.trans_le (mono_off x i.isLt))
    · intro hRest
      by_contra hn
      have hzero : off x 0 ≤ d := by rw [show off x 0 = 0 from prefix_zero _]; omega
      obtain ⟨i, hi, hj⟩ := interval_cover hzero (Nat.lt_of_not_ge hn)
      rw [step] at hj
      let k := d - off x i
      have hk : k < ja i (x + 1) - ja i x := by
        change d < off x i + (ja i (x + 1) - ja i x) at hj
        dsimp [k]
        omega
      have hpos : ja i x < ja i (x + 1) := by omega
      have hs : source i (ja i x + k) x := ⟨by omega, by omega⟩
      have hlast : ja i (x + 1) ≤ ja i nJ :=
        bound_mono (hm i) (by omega : (x : ℕ) + 1 ≤ nJ) le_rfl
      apply hRest i (ja i x + k) (hs.2.trans_le (hlast.trans (hb i))) (hs.2.trans_le hlast)
        ((hS i x hpos).same k (Nat.zero_le _) hk).2
      rw [at_source hs]
      change (x, off x i + (ja i x + k - ja i x)) = (x, d)
      congr 1
      dsimp [k]
      omega
  · intro y hy
    exact mem_range.mp (mem_product.mp (mem_filter.mp hy).1).2

/-- Range proofs for one file with the denominator `p` in table order, omitting pairs with equal
breaks; the tables have the denominators of the second list. If one of the lists is too short, this
says nothing about the tables that are left over; `joinListsOk` and `denominatorsOk` exclude that
case. -/
def JoinPairProofs (p : ℕ) (f : File) : List JoinTable → List ℕ → List ℕ → List ℕ → Prop
  | t :: ts, q :: qs, a :: b :: bs, c :: cs =>
    if Nat.beq a b then JoinPairProofs p f ts qs (b :: bs) cs
    else SameR p q f t.data.file a c 0 (b - a) ∧ JoinPairProofs p f ts qs (b :: bs) cs
  | _, _, _, _ => True

/-- The range proof for a file and a table with unequal breaks. -/
private theorem pair_at {p : ℕ} {f : File} {tables : List JoinTable} {qs : List ℕ} {a : ℕ}
    {row curr : List ℕ} (hq : qs.length = tables.length) (hr : row.length = tables.length)
    (hc : curr.length = tables.length) (h : JoinPairProofs p f tables qs (a :: row) curr)
    (x : Fin tables.length) (hlt : (a :: row).getD x 0 < (a :: row).getD (x + 1) 0) :
    SameR p (qs.getD x 0) f (tables.get x).data.file ((a :: row).getD x 0) (curr.getD x 0)
      0 ((a :: row).getD (x + 1) 0 - (a :: row).getD x 0) := by
  induction tables generalizing a row curr qs with
  | nil => exact x.elim0
  | cons t tables ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases row with
      | nil => simp at hr
      | cons b row =>
        cases curr with
        | nil => simp at hc
        | cons c curr =>
          simp only [JoinPairProofs] at h
          refine Fin.cases ?_ (fun j => ?_) x hlt
          · intro hlt
            change a < b at hlt
            rw [ite_eq_right (fun he => (Nat.ne_of_lt hlt) (Nat.eq_of_beq_eq_true he))] at h
            exact h.1
          · intro hlt
            have hh : JoinPairProofs p f tables qs (b :: row) curr := by
              split at h
              · exact h
              · exact h.2
            exact ih (Nat.succ.inj hq) (Nat.succ.inj hr) (Nat.succ.inj hc) hh j hlt

/-- For each file, its `FileEnds` proof and the range proofs for that file; the files have the
denominators `ps`, the tables the denominators `qs`. For lists of different lengths this says
nothing about the files that are left over; `joinListsOk` excludes that case for the breaks, and
`denominatorsOk` for the denominators. -/
def JoinFileProofs (tables : List JoinTable) (qs : List ℕ) :
    List JoinFile → List ℕ → List (List ℕ) → List (List ℕ) → List ℕ → Prop
  | f :: fs, p :: ps, row :: rows, next :: more, curr =>
    (FileEnds f.file f.fam f.tree f.kinds (row.getD 0 0) (row.getD tables.length 0) ∧
      JoinPairProofs p f.file tables qs row curr) ∧ JoinFileProofs tables qs fs ps rows more next
  | _, _, _, _, _ => True

/-- Is there one denominator for each item, and is none of them zero? -/
def denominatorsOk {A : Type} (l : List A) (ps : List ℕ) : Bool :=
  Nat.beq ps.length l.length && ps.all fun p => Nat.ble 1 p

private theorem length_of_denominatorsOk {A : Type} {l : List A} {ps : List ℕ}
    (h : denominatorsOk l ps = true) : ps.length = l.length :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).1

private theorem getD_ne_of_denominatorsOk {A : Type} {l : List A} {ps : List ℕ}
    (h : denominatorsOk l ps = true) (i : Fin l.length) : ((ps.getD i 0 : ℕ) : ℤ) ≠ 0 := by
  have hi : (i : ℕ) < ps.length := i.isLt.trans_eq (length_of_denominatorsOk h).symm
  rw [List.getD_eq_getElem _ _ hi]
  exact Int.natCast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true
    (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ (List.getElem_mem hi))))


/-- For each table, its `Ends` proof and the assertion that it has only closing rows. -/
def JoinTableProofs : List JoinTable → Prop
  | [] => True
  | t :: ts =>
    (Ends t.data.file t.data.fam t.data.tree t.data.kinds t.first t.stop ∧
      (∀ c < NC, ∀ y, t.data.file.info c = some y → ∃ Ls, y = .close Ls)) ∧
        JoinTableProofs ts

/-- Retrieve the two named proofs for a table by its index. -/
theorem JoinTableProofs.get {tables : List JoinTable} (h : JoinTableProofs tables)
    (x : Fin tables.length) :
    let t := tables.get x
    Ends t.data.file t.data.fam t.data.tree t.data.kinds t.first t.stop ∧
      (∀ c < NC, ∀ y, t.data.file.info c = some y → ∃ Ls, y = .close Ls) := by
  induction tables with
  | nil => exact x.elim0
  | cons t ts ih =>
    change _ ∧ JoinTableProofs ts at h
    exact Fin.cases h.1 (fun i => ih h.2 i) x

/-- The conditions that certify a list of files against a list of tables: every file is good, the
breakpoints and offsets are consistent, and the rows agree on each range. -/
private structure CheckedRows (files : List JoinFile) (ps : List ℕ) (tables : List JoinTable)
    (qs : List ℕ) (breaks : List (List ℕ)) (curr totals : List ℕ) : Prop where
  good : ∀ i : Fin files.length, Next.File.Good (files.get i).file
  first : ∀ (i : Fin files.length) (c : ℕ), c < NC → (files.get i).file.labs c ≠ [] →
    breakAt breaks i 0 ≤ c
  vanish : ∀ (i : Fin files.length) (c : ℕ), c < NC → breakAt breaks i tables.length ≤ c →
    ∀ L ∈ (files.get i).file.labs c, zeroLab (unp (files.get i).file.fam L) = true
  last : ∀ i : Fin files.length, breakAt breaks i tables.length ≤ NC
  mono : ∀ (i : Fin files.length) (x : ℕ), x < tables.length →
    breakAt breaks i x ≤ breakAt breaks i (x + 1)
  same : ∀ (i : Fin files.length) (x : Fin tables.length),
    breakAt breaks i x < breakAt breaks i (x + 1) →
    SameR (ps.getD i 0) (qs.getD x 0) (files.get i).file (tables.get x).data.file
      (breakAt breaks i x)
      (curr.getD x 0 + ∑ j with j < i, (breakAt breaks j (x + 1) - breakAt breaks j x))
      0 (breakAt breaks i (x + 1) - breakAt breaks i x)
  total : ∀ x : Fin tables.length, totals.getD x 0 =
    curr.getD x 0 + ∑ i : Fin files.length, (breakAt breaks i (x + 1) - breakAt breaks i x)
  bound : ∀ x : Fin tables.length, totals.getD x 0 ≤ NC

private theorem rows_sound {files : List JoinFile} {ps : List ℕ} {tables : List JoinTable}
    {qs : List ℕ} {breaks after : List (List ℕ)} {curr totals : List ℕ}
    (hq : qs.length = tables.length) (hl : ps.length = files.length)
    (hc : curr.length = tables.length) (h : joinRowsOk files.length breaks after curr totals = true)
    (hp : JoinFileProofs tables qs files ps breaks after curr) :
    CheckedRows files ps tables qs breaks curr totals := by
  induction files generalizing ps breaks after curr with
  | nil =>
    cases breaks <;> cases after <;> try (exact (Bool.false_ne_true h).elim)
    change joinTotalsOk curr totals = true at h
    have htot (x : Fin tables.length) := totals_sound h x (by rw [hc]; exact x.isLt)
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_, fun x => (htot x).2⟩
    intro x
    change totals.getD x 0 = curr.getD x 0 + ∑ i : Fin 0, _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
    exact (htot x).1
  | cons f files ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      cases breaks with
      | nil => simp [joinRowsOk] at h
      | cons breaks rows =>
        cases breaks with
        | nil => simp [joinRowsOk] at h
        | cons a row =>
          cases after with
          | nil => simp [joinRowsOk] at h
          | cons next more =>
            simp only [List.length_cons, joinRowsOk_step, Bool.and_eq_true] at h
            obtain ⟨hrow, hnext, hb, hs⟩ := row_sound h.1
            have hf := hp.1.1
            have step (x : ℕ) (hx : x < tables.length) := hs x (by rw [hc]; exact hx)
            have tail := ih (Nat.succ.inj hl) (hnext.trans hc) h.2 hp.2
            refine ⟨fun i => Fin.cases hf.good tail.good i,
              fun i => Fin.cases hf.first tail.first i,
              fun i => Fin.cases hf.vanish tail.vanish i,
              fun i => Fin.cases (hc ▸ hb) tail.last i,
              fun i => Fin.cases (fun x hx => (step x hx).1) tail.mono i, ?_, ?_,
              tail.bound⟩
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · intro x hlt
                have hp' := pair_at hq (hrow.trans hc) hc hp.1.2 x hlt
                let w (i : Fin (files.length + 1)) :=
                  breakAt ((a :: row) :: rows) i (x + 1) - breakAt ((a :: row) :: rows) i x
                change SameR p (qs.getD x 0) f.file (tables.get x).data.file
                  ((a :: row).getD x 0)
                  (curr.getD x 0 + ∑ i with i < (0 : Fin (files.length + 1)), w i) 0 (w 0)
                simp only [Fin.not_lt_zero, filter_false, sum_empty, Nat.add_zero]
                exact hp'
              · intro x hlt
                let w (i : Fin (files.length + 1)) :=
                  breakAt ((a :: row) :: rows) i (x + 1) - breakAt ((a :: row) :: rows) i x
                change SameR (ps.getD j 0) (qs.getD x 0) (files.get j).file
                  (tables.get x).data.file (breakAt rows j x)
                  (curr.getD x 0 + ∑ i with i < j.succ, w i) 0 (w j.succ)
                rw [sum_before_succ, ← Nat.add_assoc]
                exact (step x x.isLt).2 ▸ tail.same j x hlt
            · intro x
              let w (i : Fin (files.length + 1)) :=
                breakAt ((a :: row) :: rows) i (x + 1) - breakAt ((a :: row) :: rows) i x
              change totals.getD x 0 = curr.getD x 0 + ∑ i, w i
              rw [Fin.sum_univ_succ, ← Nat.add_assoc]
              exact (step x x.isLt).2 ▸ tail.total x

/-- Join lists of certificate files with one numeric check and the named file proofs.

`ps` are the denominators of the files, `qs` those of the tables. `breaks` has one row per file,
with one more entry than there are tables. `after` has one
row per file and gives the column offsets after that file. The initial offsets are zero.
`totals` gives the remaining-chunk lower bounds as literals.
-/
theorem joined_lists (files : List JoinFile) (ps : List ℕ) (tables : List JoinTable)
    (qs : List ℕ) (breaks after : List (List ℕ)) (totals : List ℕ)
    (h : (joinListsOk files tables breaks after totals && denominatorsOk files ps &&
      denominatorsOk tables qs) = true)
    (hF : JoinFileProofs tables qs files ps breaks after (List.replicate tables.length 0))
    (hJ : JoinTableProofs tables) :
    (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
      Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file)
        (fun i => (ps.getD i 0 : ℕ)) (fun x => (qs.getD x 0 : ℕ)) φ
        (fun i => breakAt breaks i tables.length)
        (columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
      ∀ i : Fin files.length, Next.File.Good (files.get i).file := by
  simp only [joinListsOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h, hps⟩, hqs⟩ := h
  have checked := rows_sound (length_of_denominatorsOk hqs) (length_of_denominatorsOk hps)
    List.length_replicate h.2 hF
  have hz (x : ℕ) : (List.replicate tables.length 0).getD x 0 = 0 := by
    simp [List.getD]
  have ht (x : Fin tables.length) :
      totals.getD x 0 =
        ∑ i : Fin files.length, (breakAt breaks i (x + 1) - breakAt breaks i x) := by
    rw [checked.total x, hz, Nat.zero_add]
  refine ⟨?_, checked.good⟩
  have he := joined_columns (F := fun i => (files.get i).file)
    (J := fun x => (tables.get x).data.file) (getD_ne_of_denominatorsOk hps)
    (getD_ne_of_denominatorsOk hqs) (fun i => breakAt breaks i)
    h.1 checked.mono checked.last (fun x => ht x ▸ checked.bound x)
    checked.first checked.vanish (fun x => (hJ.get x).1.good) (fun x => (hJ.get x).2) ?_
  · have ht' : (fun x : Fin tables.length => totals.getD x 0) =
        (fun x : Fin tables.length =>
          ∑ i : Fin files.length, (breakAt breaks i (x + 1) - breakAt breaks i x)) :=
      funext ht
    rw [ht']
    exact he
  · intro i x hlt
    have hs := checked.same i x hlt
    rw [hz, Nat.zero_add] at hs
    exact hs

/-- Within the chunk index range, a table has no closing labels at or beyond its upper endpoint. -/
theorem Ends.labs_eq_nil_of_ge {F : File} {fam : List ℕ} {T : Tr} {K : KT} {a b c : ℕ}
    (h : Ends F fam T K a b) (hc : c < NC) (hb : b ≤ c) : F.labs c = [] := by
  by_contra hn
  exact (not_lt_of_ge hb) (h.range c hc hn).2

/-- A sum of remaining chunks can stop at the smaller of the table endpoint and `NC`. -/
theorem sum_columnRest_clipped {n : ℕ} {A : Type*} [AddCommMonoid A] {J : Fin n → File}
    {fam : Fin n → List ℕ} {T : Fin n → Tr} {K : Fin n → KT} {a b tot : Fin n → ℕ}
    (h : ∀ x, Ends (J x) (fam x) (T x) (K x) (a x) (b x))
    (g : Fin n × ℕ → A) (hg : ∀ x c, (J x).labs c = [] → g (x, c) = 0) :
    ∑ y ∈ columnRest tot, g y = ∑ x, ∑ c ∈ Ico (tot x) (min (b x) NC), g (x, c) := by
  let clipped := (univ ×ˢ range NC).filter
    (fun y : Fin n × ℕ => tot y.1 ≤ y.2 ∧ y.2 < b y.1)
  have hsub : clipped ⊆ columnRest tot := by
    intro y hy
    obtain ⟨hm, ht, _⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hm, ht⟩
  have hsum : ∑ y ∈ clipped, g y = ∑ y ∈ columnRest tot, g y := by
    refine sum_subset hsub fun ⟨x, c⟩ hy hn => ?_
    obtain ⟨hm, ht⟩ := mem_filter.mp hy
    have hge : b x ≤ c := Nat.le_of_not_gt fun hlt => hn (mem_filter.mpr ⟨hm, ht, hlt⟩)
    exact hg x c ((h x).labs_eq_nil_of_ge (mem_range.mp (mem_product.mp hm).2) hge)
  rw [← hsum]
  dsimp only [clipped]
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  congr 1
  ext c
  simp only [mem_filter, mem_range, mem_Ico, Nat.lt_min]
  exact ⟨fun ⟨hn, ht, hb⟩ => ⟨ht, hb, hn⟩, fun ⟨ht, hb, hn⟩ => ⟨hn, ht, hb⟩⟩

/-- A sum of remaining chunks can stop at the upper endpoint of each table when it is in range. -/
theorem sum_columnRest {n : ℕ} {A : Type*} [AddCommMonoid A] {J : Fin n → File}
    {fam : Fin n → List ℕ} {T : Fin n → Tr} {K : Fin n → KT} {a b tot : Fin n → ℕ}
    (h : ∀ x, Ends (J x) (fam x) (T x) (K x) (a x) (b x)) (hb : ∀ x, b x ≤ NC)
    (g : Fin n × ℕ → A) (hg : ∀ x c, (J x).labs c = [] → g (x, c) = 0) :
    ∑ y ∈ columnRest tot, g y = ∑ x, ∑ c ∈ Ico (tot x) (b x), g (x, c) := by
  have hmin (x : Fin n) : min (b x) NC = b x := min_eq_left (hb x)
  simpa only [hmin] using sum_columnRest_clipped (tot := tot) h g hg

end QED.FourLoop.GroupV.Relations.Next
