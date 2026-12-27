/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Label
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact certificates: the columns are the transposed relations

The columns of a certificate list pairs (row, label) with an affine coefficient. The checks give
three facts. Every listed pair is a term of its row, with the right coefficient (`linkCol`). All
listed pairs are different, since the labels of the columns are different and the row numbers in a
column decrease. The number of listed pairs is the number of terms which do not vanish (`kept`). So
the listed pairs are exactly these terms, and the sum over the columns is the sum over the rows
(`QED.Algebra.CompactCert.transpose`).
-/

@[expose] public section

namespace QED.Algebra.CompactCert

/-! ### Trees and lists -/

/-- The entries of a tree. -/
def Tree.toList : Tree → List ℕ
  | .leaf w => [w]
  | .node _ a b => a.toList ++ b.toList

theorem Tree.all_node (p : ℕ → Bool) (m : ℕ) (a b : Tree) :
    (Tree.node m a b).all p = (a.all p && b.all p) := rfl

theorem Tree.all_iff (p : ℕ → Bool) : ∀ t : Tree, t.all p = true ↔ ∀ w ∈ t.toList, p w = true
  | .leaf w => by simp [Tree.toList, Tree.all]
  | .node m a b => by
    rw [Tree.all_node, Bool.and_eq_true, a.all_iff p, b.all_iff p, Tree.toList]
    simp only [List.mem_append]
    exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w),
      fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩⟩

theorem Tree.sum_eq (f : ℕ → ℕ) : ∀ t : Tree, t.sum f = (t.toList.map f).sum
  | .leaf w => by simp [Tree.toList, Tree.sum]
  | .node m a b => by
    have : (Tree.node m a b).sum f = a.sum f + b.sum f := rfl
    rw [this, a.sum_eq f, b.sum_eq f, Tree.toList, List.map_append, List.sum_append]

theorem Tree.size_eq (t : Tree) : (t.sum fun _ => 1) = t.toList.length := by
  rw [Tree.sum_eq]; simp

/-- The look-up in a well formed tree. -/
theorem Tree.map_get (f : ℕ → ℕ) : ∀ t : Tree, t.wf = true →
    (List.range t.toList.length).map (t.get f) = t.toList.map f
  | .leaf w, _ => rfl
  | .node m a b, h => by
    have h' : (Nat.beq m (a.sum fun _ => 1) && (a.wf && b.wf)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Tree.size_eq] at h'
    obtain ⟨hm, ha, hb⟩ := h'
    rw [Tree.toList, List.length_append, List.range_add, List.map_append, List.map_append,
      ← a.map_get f ha, ← b.map_get f hb, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_)
      (List.map_congr_left fun i _ => ?_)
    · rw [Tree.get_node, ite_eq_left (by have := List.mem_range.1 hi; omega)]
    · simp only [Function.comp_apply]
      rw [Tree.get_node, ite_eq_right (by omega), hm, Nat.add_sub_cancel_left]

theorem Tree.get_map {α : Type} (f : ℕ → α) : ∀ (t : Tree) (i : ℕ),
    t.get f i = f (t.get (fun w => w) i)
  | .leaf w, i => rfl
  | .node m a b, i => by
    rw [Tree.get_node, Tree.get_node]
    split_ifs
    · exact a.get_map f i
    · exact b.get_map f _

/-! ### Different labels -/

theorem mergeC_cons (x y : ℕ) (r : List ℕ → List ℕ) (xs ys : List ℕ) :
    mergeC x r xs (y :: ys) = if Nat.blt x y = true then x :: r (y :: ys)
      else y :: mergeC x r xs ys :=
  rec_eq (Nat.blt x y) (x :: r (y :: ys)) (y :: mergeC x r xs ys)

theorem mergeC_perm (x : ℕ) (r : List ℕ → List ℕ) (xs : List ℕ)
    (hr : ∀ l, (r l).Perm (xs ++ l)) : ∀ l, (mergeC x r xs l).Perm (x :: xs ++ l)
  | [] => by
    have : mergeC x r xs [] = x :: xs := rfl
    rw [this, List.append_nil]
  | y :: ys => by
    rw [mergeC_cons]
    split_ifs
    · exact (hr _).cons x
    · exact ((mergeC_perm x r xs hr ys).cons y).trans List.perm_middle.symm

theorem merge_perm : ∀ l m, (merge l m).Perm (l ++ m)
  | [], m => List.Perm.refl m
  | x :: xs, m => mergeC_perm x (merge xs) xs (merge_perm xs) m

theorem labels_perm : ∀ t : Tree, (labels t).Perm (t.toList.map cLab)
  | .leaf w => by
    have : labels (.leaf w) = force (cLab w) fun l => [l] := rfl
    rw [this, force_eq]; exact List.Perm.refl _
  | .node m a b => by
    have : labels (.node m a b) = merge (labels a) (labels b) := rfl
    rw [this, Tree.toList, List.map_append]
    exact (merge_perm _ _).trans ((labels_perm a).append (labels_perm b))

theorem sortedL_sound : ∀ (l : List ℕ) (b : ℕ), sortedL l b = true →
    (∀ x ∈ l, b < x) ∧ l.Nodup
  | [], _, _ => by simp
  | x :: l, b, h => by
    have h' : (bif Nat.blt b x then sortedL l x else false) = true := h
    rw [Bool.cond_eq_ite] at h'
    split_ifs at h' with h1
    obtain ⟨h2, h3⟩ := sortedL_sound l x h'
    have hb : b < x := by simpa using h1
    exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hb) fun hy => hb.trans (h2 y hy),
      List.nodup_cons.2 ⟨fun hx => absurd (h2 x hx) (lt_irrefl x), h3⟩⟩

/-! ### Terms -/

theorem findT_cons (N : ℕ) (t : Term) (ts : List Term) (d : ℕ) :
    findT N (t :: ts) d = if Nat.beq (t.delta N) d = true then some t else findT N ts d :=
  rec_eq (Nat.beq (t.delta N) d) (some t) (findT N ts d)

theorem findT_some {N d : ℕ} {t : Term} : ∀ {ts : List Term}, findT N ts d = some t →
    t ∈ ts ∧ t.delta N = d
  | [], h => by simp [findT] at h
  | s :: ts, h => by
    rw [findT_cons] at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      exact ⟨List.mem_cons_self, Nat.eq_of_beq_eq_true h1⟩
    · exact ⟨List.mem_cons_of_mem _ (findT_some h).1, (findT_some h).2⟩

theorem findT_none {N d : ℕ} : ∀ {ts : List Term}, findT N ts d = none →
    ∀ t ∈ ts, t.delta N ≠ d
  | [], _, t, ht => by simp at ht
  | s :: ts, h, t, ht => by
    rw [findT_cons] at h
    split_ifs at h with h1
    rcases List.mem_cons.1 ht with rfl | ht
    · intro e; exact h1 (by simpa using e)
    · exact findT_none h t ht

theorem termsOk_sound {m N : ℕ} : ∀ {ts : List Term}, termsOk m N ts = true →
    (∀ t ∈ ts, t.ok m N = true) ∧ ∀ t ∈ ts, findT N ts (t.delta N) = some t
  | [], _ => by simp
  | s :: ts, h => by
    have h' : (s.ok m N && ((Option.rec true (fun _ => false) (findT N ts (s.delta N)) : Bool) &&
      termsOk m N ts)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨h4, h5⟩ := termsOk_sound h3
    have hn : findT N ts (s.delta N) = none := by
      cases e : findT N ts (s.delta N) with
      | none => rfl
      | some t => rw [e] at h2; exact absurd h2 (by simp)
    refine ⟨fun t ht => (List.mem_cons.1 ht).elim (fun e => e ▸ h1) (h4 t), fun t ht => ?_⟩
    rw [findT_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [ite_eq_left (by simp)]
    · rw [ite_eq_right, h5 t ht]
      intro e
      exact findT_none hn t ht (Nat.eq_of_beq_eq_true e).symm

theorem natBeq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_iff])

theorem sel_eq (o : ℕ) : ∀ ts : List Term, sel ts o = ts.filter fun t => Nat.beq t.op o
  | [] => rfl
  | t :: ts => by
    have : sel (t :: ts) o = if Nat.beq t.op o = true then t :: sel ts o else sel ts o :=
      rec_eq (Nat.beq t.op o) (t :: sel ts o) (sel ts o)
    rw [this, sel_eq o ts, List.filter_cons]

theorem mem_sel {ts : List Term} {o : ℕ} {t : Term} : t ∈ sel ts o ↔ t ∈ ts ∧ t.op = o := by
  rw [sel_eq, List.mem_filter, Nat.beq_eq]

theorem kept_eq (N : ℕ) (ts : List Term) (zs : List ℕ) (k : ℕ) :
    kept N ts zs k = ((sel ts (opOf N k)).filter (keeps N zs k)).length := by
  have h : kept N ts zs k = List.rec 0 (fun t _ ih => cif keeps N zs k t then Nat.succ ih else ih)
      (force (k >>> (4 * N)) (sel ts)) := rfl
  rw [h, force_eq, Nat.shiftRight_eq_div_pow, pow_mul]
  change (List.rec 0 (fun t _ ih => cif keeps N zs k t then Nat.succ ih else ih)
    (sel ts (opOf N k)) : ℕ) = _
  induction sel ts (opOf N k) with
  | nil => rfl
  | cons t l ih =>
    change (cif keeps N zs k t then Nat.succ (List.rec 0 (fun t _ ih =>
      cif keeps N zs k t then Nat.succ ih else ih) l) else (List.rec 0 (fun t _ ih =>
      cif keeps N zs k t then Nat.succ ih else ih) l) : ℕ) = _
    rw [rec_eq, ih, List.filter_cons]
    split_ifs <;> rfl

theorem keeps_eq (N : ℕ) (zs : List ℕ) (k : ℕ) (t : Term) : keeps N zs k t =
    (!isZero N zs (labOf N k t) && !Nat.beq (t.codeAt N k) zeroCode) := by
  have : keeps N zs k t = (cif isZero N zs (labOf N k t) then false else
    cif Nat.beq (t.codeAt N k) zeroCode then false else true : Bool) := rfl
  rw [this]
  cases isZero N zs (labOf N k t) <;> cases Nat.beq (t.codeAt N k) zeroCode <;> rfl

/-! ### The entries of a column -/

theorem linkEnts_sound {N : ℕ} {ts : List Term} {keys cs : ℕ → ℕ} {l : ℕ} :
    ∀ (n b e : ℕ), linkEnts N ts keys cs l n b e = true →
      (∀ u ∈ ents n e, u.2 < b ∧ ∃ t, findT N ts (keys u.2 + lim N - l) = some t ∧
        t.codeAt N (keys u.2) = cs u.1) ∧ ((ents n e).map Prod.snd).Nodup
  | 0, _, _, _ => by simp [ents]
  | n + 1, b, e, h => by
    have h' : force (eId e) (fun i => (cif Nat.blt i b then
      cif (force (keys i + lim N - l) fun d =>
        Option.rec (motive := fun _ => Bool) false
          (fun t => Nat.beq (t.codeAt N (keys i)) (force (eCode e) cs)) (findT N ts d))
      then linkEnts N ts keys cs l n i (eNext e) else false else false : Bool)) = true := h
    rw [force_eq, rec_eq, rec_eq, force_eq, force_eq] at h'
    split_ifs at h' with h1 h2
    obtain ⟨h3, h4⟩ := linkEnts_sound n _ _ h'
    have h1 : eId e < b := by simpa using h1
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨h1, ?_⟩
        cases ht : findT N ts (keys (eId e) + lim N - l) with
        | none => rw [ht] at h2; exact absurd h2 (by simp)
        | some t => rw [ht] at h2; exact ⟨t, rfl, Nat.eq_of_beq_eq_true h2⟩
      · exact ⟨(h3 u hu).1.trans h1, (h3 u hu).2⟩
    · rw [ents, List.map_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, h4⟩
      obtain ⟨u, hu, e1⟩ := List.mem_map.1 hx
      exact absurd (h3 u hu).1 (by rw [e1]; exact lt_irrefl _)

theorem linkCol_sound {N : ℕ} {ts : List Term} {zs : List ℕ} {keys cs : ℕ → ℕ} {R a : ℕ}
    (h : linkCol N ts zs keys cs R a = true) :
    cLab a < lim N ∧ isZero N zs (cLab a) = false ∧
      linkEnts N ts keys cs (cLab a) (cLen a) R (cEnt a) = true := by
  have h' : force (cLab a) (fun l => (cif Nat.blt l (lim N) then cif isZero N zs l then false else
    linkEnts N ts keys cs l (cLen a) R (cEnt a) else false : Bool)) = true := h
  rw [force_eq, rec_eq, rec_eq] at h'
  split_ifs at h' with h1 h2
  exact ⟨by simpa using h1, by simpa using h2, h'⟩

theorem codeOk_ne {a : ℕ} (h : codeOk a = true) : a ≠ zeroCode := by
  have h' : (_ && (_ && !Nat.beq a zeroCode)) = true := h
  have h2 := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h').2).2
  intro e
  rw [e] at h2
  simp at h2

/-! ### Exchange of the sums -/

theorem sum_flatMap {α β M : Type*} [AddCommMonoid M] (g : β → M) (f : α → List β) :
    ∀ L : List α, ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum
  | [] => by simp
  | a :: L => by simp [List.flatMap_cons, sum_flatMap g f L]

section Transpose

variable {K : Type*} [CommRing K]

/-- The combination of integrals `Σ_t c_t(n) I(n + s_t)`, over the terms of the relation `o` at the
index vector `n`. The relation holds if this vanishes. -/
def rowSum {N : ℕ} (ts : List Term) (o : ℕ) (I : (Fin N → ℤ) → K) (x y z : K) (n : Fin N → ℤ) : K :=
  ((ts.filter fun t => t.op = o).map fun t => t.coeff x y z n * I (n + vec N t.sh)).sum

/-- The pairs (row, label) which are listed in the columns. -/
def listed (cols : List ℕ) : List (ℕ × ℕ) :=
  cols.flatMap fun a => (cEnts a).map fun u => (u.2, cLab a)

/-- The pairs (row, label) of the terms which do not vanish. -/
noncomputable def wanted (N : ℕ) (ts : List Term) (zs : List ℕ) (keys : ℕ → ℕ) (R : ℕ) :
    List (ℕ × ℕ) :=
  (List.range R).flatMap fun i => ((sel ts (opOf N (keys i))).filter (keeps N zs (keys i))).map
    fun t => (i, labOf N (keys i) t)

/-- The checks which link the columns to the relations. -/
structure Linked (m N : ℕ) (ts : List Term) (zs : List ℕ) (keys cs : ℕ → ℕ) (R : ℕ)
    (cols : List ℕ) : Prop where
  /-- The bound for the shifts. -/
  hm : m ≤ 6
  /-- The templates. -/
  terms : termsOk m N ts = true
  /-- The index vectors of the rows. -/
  inner : ∀ i, CompactCert.inner m N (keys i) = true
  /-- The affine forms. -/
  codes : ∀ a, codeOk (cs a) = true
  /-- The entries of the columns. -/
  link : ∀ a ∈ cols, linkCol N ts zs keys cs R a = true
  /-- The labels of the columns differ. -/
  nodup : (cols.map cLab).Nodup
  /-- The number of entries. -/
  count : (cols.map cLen).sum = ((List.range R).map fun i => kept N ts zs (keys i)).sum

variable {m N : ℕ} {ts : List Term} {zs : List ℕ} {keys cs : ℕ → ℕ} {R : ℕ} {cols : List ℕ}

theorem Linked.entry (h : Linked m N ts zs keys cs R cols) {a : ℕ} (ha : a ∈ cols) {u : ℕ × ℕ}
    (hu : u ∈ cEnts a) : u.2 < R ∧ ∃ t, findT N ts (keys u.2 + lim N - cLab a) = some t ∧
      t.codeAt N (keys u.2) = cs u.1 ∧ t ∈ sel ts (opOf N (keys u.2)) ∧
      keeps N zs (keys u.2) t = true ∧ labOf N (keys u.2) t = cLab a := by
  obtain ⟨h1, h2, h3⟩ := linkCol_sound (h.link a ha)
  obtain ⟨h4, t, h5, h6⟩ := (linkEnts_sound _ _ _ h3).1 u hu
  obtain ⟨h7, h8⟩ := findT_some h5
  obtain ⟨h9, h10⟩ := label_unique h.hm (h.inner u.2)
    (Term.ok_iff ((termsOk_sound h.terms).1 t h7)).1 h1 h8
  refine ⟨h4, t, h5, h6, mem_sel.2 ⟨h7, h9⟩, ?_, h10⟩
  rw [keeps_eq, h10, h2, h6]
  rw [natBeq_eq, decide_eq_false (codeOk_ne (h.codes u.1))]; rfl

theorem Linked.nodup_listed (h : Linked m N ts zs keys cs R cols) : (listed cols).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a ha => ?_, ?_⟩
  · have h1 := (linkEnts_sound _ _ _ (linkCol_sound (h.link a ha)).2.2).2
    refine List.Nodup.of_map Prod.fst ?_
    rw [List.map_map]
    exact h1
  · have h1 : cols.Pairwise fun a b => cLab a ≠ cLab b := List.pairwise_map.1 h.nodup
    refine h1.imp fun {a b} hab => ?_
    intro p hp hq
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨w, -, e⟩ := List.mem_map.1 hq
    exact hab (congrArg Prod.snd e).symm

/-- The columns list exactly the terms which do not vanish. -/
theorem Linked.perm (h : Linked m N ts zs keys cs R cols) :
    (listed cols).Perm (wanted N ts zs keys R) := by
  refine (List.subperm_of_subset h.nodup_listed fun p hp => ?_).perm_of_length_le ?_
  · obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, t, -, -, h2, h3, h4⟩ := h.entry ha hu
    exact List.mem_flatMap.2 ⟨u.2, List.mem_range.2 h1,
      List.mem_map.2 ⟨t, List.mem_filter.2 ⟨h2, h3⟩, by rw [h4]⟩⟩
  · rw [wanted, listed, List.length_flatMap, List.length_flatMap]
    simp only [List.length_map, cEnts, length_ents]
    rw [h.count]
    simp only [kept_eq]
    exact le_rfl

/-- **The sum over the columns is the sum over the rows.** The matrix is not trusted: the checks
`Linked` say that it is the matrix of the relations. -/
theorem Linked.transpose (h : Linked m N ts zs keys cs R cols) (I : (Fin N → ℤ) → K) (x y z : K)
    (hz : ∀ i < R, ∀ t ∈ ts, t.op = opOf N (keys i) → ZeroAt zs (idx N (keys i) + vec N t.sh) →
      I (idx N (keys i) + vec N t.sh) = 0) (v : ℕ → K) :
    (cols.map fun a => ((cEnts a).map fun u => aff (cs u.1) x y z * v u.2).sum *
        I (idx N (cLab a))).sum =
      ((List.range R).map fun i =>
        v i * rowSum ts (opOf N (keys i)) I x y z (idx N (keys i))).sum := by
  obtain ⟨hok, hfind⟩ := termsOk_sound h.terms
  -- the weight of a pair, as a function of the pair
  set g : ℕ × ℕ → K := fun p => match findT N ts (keys p.1 + lim N - p.2) with
    | none => 0
    | some t => v p.1 * (aff (t.codeAt N (keys p.1)) x y z * I (idx N p.2)) with hg
  have h1 : (cols.map fun a => ((cEnts a).map fun u => aff (cs u.1) x y z * v u.2).sum *
      I (idx N (cLab a))).sum = ((listed cols).map g).sum := by
    rw [listed, sum_flatMap]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    obtain ⟨-, t, h2, h3, -⟩ := h.entry ha hu
    simp only [Function.comp_apply, hg, h2, h3]
    ring
  rw [h1, (h.perm.map g).sum_eq, wanted, sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  have e : (ts.filter fun t => t.op = opOf N (keys i)) = sel ts (opOf N (keys i)) := by
    rw [sel_eq]
    exact List.filter_congr fun t _ => (natBeq_eq _ _).symm
  rw [rowSum, e, List.map_map, ← List.sum_map_mul_left]
  have hterm : ∀ t ∈ sel ts (opOf N (keys i)),
      g (i, labOf N (keys i) t) = v i * (t.coeff x y z (idx N (keys i)) *
        I (idx N (keys i) + vec N t.sh)) ∧
      (keeps N zs (keys i) t = false → v i * (t.coeff x y z (idx N (keys i)) *
        I (idx N (keys i) + vec N t.sh)) = 0) := by
    intro t ht
    obtain ⟨ht, ho⟩ := mem_sel.1 ht
    obtain ⟨h2, h3, h4, h5⟩ := label_eq h.hm (h.inner i) (Term.ok_iff (hok t ht)).1 ho
    refine ⟨?_, fun hk => ?_⟩
    · simp only [hg, h3, hfind t ht]
      rw [aff_codeAt (hok t ht), h5]
    · rw [keeps_eq, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at hk
      rcases hk with hk | hk
      · have := isZero_sound h4 hk
        rw [h5] at this
        rw [hz i hi t ht ho this]; ring
      · rw [← aff_codeAt (hok t ht), Nat.eq_of_beq_eq_true hk, aff_zeroCode]; ring
  revert hterm
  induction sel ts (opOf N (keys i)) with
  | nil => intro _; rfl
  | cons t l ih =>
    intro hterm
    have ih := ih fun s hs => hterm s (List.mem_cons_of_mem _ hs)
    obtain ⟨h2, h3⟩ := hterm t List.mem_cons_self
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    split_ifs with hk
    · rw [List.map_cons, List.sum_cons]
      exact congrArg (· + _) h2
    · rw [h3 (by simpa using hk), zero_add]

end Transpose

end QED.Algebra.CompactCert
