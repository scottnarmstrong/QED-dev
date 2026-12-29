/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.JoinedColumns

/-!
# Joining lists

A single numeric check certifies a list of breakpoints and a list of cumulative column offsets.
The corresponding file, table, and range proofs are supplied as nested conjunctions.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset

namespace QED.FourLoop.GroupV.Relations

/-- The arguments of an `Ends` proof apart from the two endpoints. -/
structure JoinFile where
  file : File
  fam : List ℕ
  tree : Tr
  kinds : KT

/-- A table and the endpoints used in its `Ends` proof. -/
structure JoinTable where
  data : JoinFile
  first : ℕ
  stop : ℕ

/-- Compare adjacent breaks and check the update of each column offset. -/
def joinRowOk (a : ℕ) (row curr next : List ℕ) : Bool :=
  List.rec
    (fun a curr next => match curr, next with
      | [], [] => Nat.ble a 8192
      | _, _ => false)
    (fun b _ rest a curr next =>
      List.casesOn curr false fun c cs =>
        List.casesOn next false fun d ds =>
          Bool.rec false (Bool.rec false (rest b cs ds) (Nat.beq (Nat.add c (Nat.sub b a)) d))
            (Nat.ble a b))
    row a curr next

/-- Match the computed column totals to the supplied literals and check the chunk bound. -/
def joinTotalsOk (curr totals : List ℕ) : Bool :=
  List.rec
    (fun totals => match totals with | [] => true | _ :: _ => false)
    (fun c _ rest totals => match totals with
      | t :: ts => Nat.beq c t && Nat.ble t 8192 && rest ts
      | [] => false)
    curr totals

/-- Check that there is one row per file and thread the column offsets through the rows. -/
def joinRowsOk (n : ℕ) (breaks after : List (List ℕ)) (curr totals : List ℕ) : Bool :=
  Nat.rec
    (fun breaks after curr totals => match breaks, after with
      | [], [] => joinTotalsOk curr totals
      | _, _ => false)
    (fun _ rest breaks after curr totals => match breaks, after with
      | (a :: row) :: rows, next :: more => joinRowOk a row curr next && rest rows more next totals
      | _, _ => false)
    n breaks after curr totals

/-- The check of one row, one break at a time. -/
theorem joinRowOk_step (a b c d : ℕ) (row curr next : List ℕ) :
    joinRowOk a (b :: row) (c :: curr) (d :: next) =
      (Nat.ble a b && (Nat.beq (Nat.add c (b - a)) d && joinRowOk b row curr next)) := by
  change
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec false (joinRowOk b row curr next) (Nat.beq (Nat.add c (b - a)) d))
      (Nat.ble a b) = _
  cases Nat.ble a b <;> cases Nat.beq (Nat.add c (b - a)) d <;> rfl

/-- The check of the totals, one table at a time. -/
theorem joinTotalsOk_step (c t : ℕ) (curr totals : List ℕ) :
    joinTotalsOk (c :: curr) (t :: totals) =
      (Nat.beq c t && Nat.ble t 8192 && joinTotalsOk curr totals) := rfl

/-- The check of all rows, one file at a time. -/
theorem joinRowsOk_step (n a : ℕ) (row : List ℕ) (breaks : List (List ℕ))
    (next : List ℕ) (after : List (List ℕ)) (curr totals : List ℕ) :
    joinRowsOk (n + 1) ((a :: row) :: breaks) (next :: after) curr totals =
      (joinRowOk a row curr next && joinRowsOk n breaks after next totals) := rfl

/-- Check the dimensions, breaks, cumulative offsets after each file, and column totals. -/
def joinListsOk (files : List JoinFile) (tables : List JoinTable) (breaks after : List (List ℕ))
    (totals : List ℕ) : Bool :=
  Nat.ble 1 tables.length &&
    joinRowsOk files.length breaks after (List.replicate tables.length 0) totals

/-- Range proofs for one file in table order, omitting pairs with equal breaks. -/
def JoinPairProofs (f : File) : List JoinTable → List ℕ → List ℕ → Prop
  | t :: ts, a :: b :: bs, c :: cs =>
    if Nat.beq a b then JoinPairProofs f ts (b :: bs) cs
    else SameR f t.data.file a c 0 (b - a) ∧ JoinPairProofs f ts (b :: bs) cs
  | _, _, _ => True

/-- For each file, its `Ends` proof and the range proofs for that file. -/
def JoinFileProofs (tables : List JoinTable) :
    List JoinFile → List (List ℕ) → List (List ℕ) → List ℕ → Prop
  | f :: fs, row :: rows, next :: more, curr =>
    (Ends f.file f.fam f.tree f.kinds (row.getD 0 0) (row.getD tables.length 0) ∧
      JoinPairProofs f.file tables row curr) ∧ JoinFileProofs tables fs rows more next
  | _, _, _, _ => True

/-- For each table, its `Ends` proof and the assertion that it has only closing rows. -/
def JoinTableProofs : List JoinTable → Prop
  | [] => True
  | t :: ts =>
    (Ends t.data.file t.data.fam t.data.tree t.data.kinds t.first t.stop ∧
      (∀ c < NC, ∀ y, t.data.file.info c = some y → ∃ Ls, y = .close Ls)) ∧
        JoinTableProofs ts

/-- Read the break for a file and column, using a default outside the checked dimensions. -/
def breakAt (breaks : List (List ℕ)) (i x : ℕ) : ℕ :=
  (breaks.getD i []).getD x 0

/-- The number of records of a table as a literal. -/
theorem nc_eq : NC = 8192 := by
  unfold NC
  rfl

/-- What the check of one row says about its breaks and about the offsets after it. -/
theorem row_sound {a : ℕ} {row curr next : List ℕ}
    (h : joinRowOk a row curr next = true) :
    row.length = curr.length ∧ next.length = curr.length ∧
    (a :: row).getD curr.length 0 ≤ NC ∧
    ∀ x < curr.length, (a :: row).getD x 0 ≤ (a :: row).getD (x + 1) 0 ∧
      next.getD x 0 = curr.getD x 0 + ((a :: row).getD (x + 1) 0 - (a :: row).getD x 0) := by
  induction row generalizing a curr next with
  | nil =>
    cases curr <;> cases next <;> simp_all [joinRowOk, nc_eq, Nat.ble_eq]
  | cons b row ih =>
    cases curr with
    | nil => cases next <;> simp [joinRowOk] at h
    | cons c curr =>
      cases next with
      | nil => simp [joinRowOk] at h
      | cons d next =>
        simp only [joinRowOk_step, Bool.and_eq_true, Nat.ble_eq] at h
        obtain ⟨hr, hn, hb, hs⟩ := ih h.2.2
        refine ⟨congrArg Nat.succ hr, congrArg Nat.succ hn, hb, ?_⟩
        intro x hx
        cases x with
        | zero => exact ⟨h.1, (Nat.eq_of_beq_eq_true h.2.1).symm⟩
        | succ x => exact hs x (Nat.lt_of_succ_lt_succ hx)

/-- What the check of the totals says. -/
theorem totals_sound {curr totals : List ℕ} (h : joinTotalsOk curr totals = true) :
    ∀ x < curr.length, totals.getD x 0 = curr.getD x 0 ∧ totals.getD x 0 ≤ NC := by
  induction curr generalizing totals with
  | nil => simp
  | cons c cs ih =>
    cases totals with
    | nil => simp [joinTotalsOk] at h
    | cons t ts =>
      simp only [joinTotalsOk_step, Bool.and_eq_true, Nat.ble_eq] at h
      intro x hx
      cases x with
      | zero => exact ⟨(Nat.eq_of_beq_eq_true h.1.1).symm, nc_eq ▸ h.1.2⟩
      | succ x => exact ih h.2 x (Nat.lt_of_succ_lt_succ hx)

/-- The range proof for a file and a table with unequal breaks. -/
theorem pair_at {f : File} {tables : List JoinTable} {a : ℕ} {row curr : List ℕ}
    (hr : row.length = tables.length) (hc : curr.length = tables.length)
    (h : JoinPairProofs f tables (a :: row) curr) (x : Fin tables.length)
    (hlt : (a :: row).getD x 0 < (a :: row).getD (x + 1) 0) :
    SameR f (tables.get x).data.file ((a :: row).getD x 0) (curr.getD x 0)
      0 ((a :: row).getD (x + 1) 0 - (a :: row).getD x 0) := by
  induction tables generalizing a row curr with
  | nil => exact x.elim0
  | cons t tables ih =>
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
          have hh : JoinPairProofs f tables (b :: row) curr := by
            split at h
            · exact h
            · exact h.2
          exact ih (Nat.succ.inj hr) (Nat.succ.inj hc) hh j hlt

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

/-- A sum over the indices below a successor, first term apart. -/
theorem sum_before_succ {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin n) :
    (∑ j with j < i.succ, w j) = w 0 + ∑ j with j < i, w j.succ := by
  have h : (0 : Fin (n + 1)) < i.succ := Nat.zero_lt_succ _
  simp only [sum_filter, Fin.sum_univ_succ, ite_eq_left h, Fin.succ_lt_succ_iff]

/-- The conditions that certify a list of files against a list of tables: every file is good, the
breakpoints and offsets are consistent, and the rows agree on each range. -/
private structure CheckedRows (files : List JoinFile) (tables : List JoinTable)
    (breaks : List (List ℕ)) (curr totals : List ℕ) : Prop where
  good : ∀ i : Fin files.length, (files.get i).file.Good
  range : ∀ (i : Fin files.length) (c : ℕ), c < NC → (files.get i).file.labs c ≠ [] →
    breakAt breaks i 0 ≤ c ∧ c < breakAt breaks i tables.length
  last : ∀ i : Fin files.length, breakAt breaks i tables.length ≤ NC
  mono : ∀ (i : Fin files.length) (x : ℕ), x < tables.length →
    breakAt breaks i x ≤ breakAt breaks i (x + 1)
  same : ∀ (i : Fin files.length) (x : Fin tables.length),
    breakAt breaks i x < breakAt breaks i (x + 1) →
    SameR (files.get i).file (tables.get x).data.file (breakAt breaks i x)
      (curr.getD x 0 + ∑ j with j < i, (breakAt breaks j (x + 1) - breakAt breaks j x))
      0 (breakAt breaks i (x + 1) - breakAt breaks i x)
  total : ∀ x : Fin tables.length, totals.getD x 0 =
    curr.getD x 0 + ∑ i : Fin files.length, (breakAt breaks i (x + 1) - breakAt breaks i x)
  bound : ∀ x : Fin tables.length, totals.getD x 0 ≤ NC

private theorem rows_sound {files : List JoinFile} {tables : List JoinTable}
    {breaks after : List (List ℕ)} {curr totals : List ℕ}
    (hc : curr.length = tables.length) (h : joinRowsOk files.length breaks after curr totals = true)
    (hp : JoinFileProofs tables files breaks after curr) :
    CheckedRows files tables breaks curr totals := by
  induction files generalizing breaks after curr with
  | nil =>
    cases breaks <;> cases after <;> try (exact (Bool.false_ne_true h).elim)
    change joinTotalsOk curr totals = true at h
    have htot (x : Fin tables.length) := totals_sound h x (by rw [hc]; exact x.isLt)
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_, fun x => (htot x).2⟩
    intro x
    change totals.getD x 0 = curr.getD x 0 + ∑ i : Fin 0, _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
    exact (htot x).1
  | cons f files ih =>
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
          have tail := ih (hnext.trans hc) h.2 hp.2
          refine ⟨fun i => Fin.cases hf.good tail.good i,
            fun i => Fin.cases hf.range tail.range i,
            fun i => Fin.cases (hc ▸ hb) tail.last i,
            fun i => Fin.cases (fun x hx => (step x hx).1) tail.mono i, ?_, ?_,
            tail.bound⟩
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · intro x hlt
              have hp' := pair_at (hrow.trans hc) hc hp.1.2 x hlt
              let w (i : Fin (files.length + 1)) :=
                breakAt ((a :: row) :: rows) i (x + 1) - breakAt ((a :: row) :: rows) i x
              change SameR f.file (tables.get x).data.file ((a :: row).getD x 0)
                (curr.getD x 0 + ∑ i with i < (0 : Fin (files.length + 1)), w i) 0 (w 0)
              simp only [Fin.not_lt_zero, filter_false, sum_empty, Nat.add_zero]
              exact hp'
            · intro x hlt
              let w (i : Fin (files.length + 1)) :=
                breakAt ((a :: row) :: rows) i (x + 1) - breakAt ((a :: row) :: rows) i x
              change SameR (files.get j).file (tables.get x).data.file (breakAt rows j x)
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

`breaks` has one row per file, with one more entry than there are tables. `after` has one
row per file and gives the column offsets after that file. The initial offsets are zero.
`totals` gives the remaining-chunk lower bounds as literals.
-/
theorem joined_lists (files : List JoinFile) (tables : List JoinTable)
    (breaks after : List (List ℕ)) (totals : List ℕ)
    (h : joinListsOk files tables breaks after totals = true)
    (hF : JoinFileProofs tables files breaks after (List.replicate tables.length 0))
    (hJ : JoinTableProofs tables) :
    (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
      Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file) φ
        (columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
      ∀ i : Fin files.length, (files.get i).file.Good := by
  simp only [joinListsOk, Bool.and_eq_true, Nat.ble_eq] at h
  have checked := rows_sound List.length_replicate h.2 hF
  have hz (x : ℕ) : (List.replicate tables.length 0).getD x 0 = 0 := by
    simp [List.getD]
  have ht (x : Fin tables.length) :
      totals.getD x 0 =
        ∑ i : Fin files.length, (breakAt breaks i (x + 1) - breakAt breaks i x) := by
    rw [checked.total x, hz, Nat.zero_add]
  refine ⟨?_, checked.good⟩
  have he := joined_columns (F := fun i => (files.get i).file)
    (J := fun x => (tables.get x).data.file) (fun i => breakAt breaks i)
    h.1 checked.mono checked.last (fun x => ht x ▸ checked.bound x)
    checked.range (fun x => (hJ.get x).1.good) (fun x => (hJ.get x).2) ?_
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

end QED.FourLoop.GroupV.Relations
