/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.OpenLine.OpenDistinct
public import QED.FourLoop.OpenLine.OpenSequence

/-!
# The codes of the catalogue in natural numbers

An entry of the catalogue is a graph with counterterms. Its reading is the position of the external
vertex and, for each vertex, its order and its partner. `readings K N` lists the readings of all
entries with natural numbers only, so that the kernel evaluates it fast; `map_reading_entries` says
that this is the list of the readings of `entries K N`.
-/

@[expose] public section

namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink ChainProof.SetEEnum

section Matchings
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The partner of an element in a list of pairs; an element of no pair is its own partner. -/
def partner : List (α × α) → α → α
  | [], x => x
  | p :: m, x => if x = p.1 then p.2 else if x = p.2 then p.1 else partner m x

private theorem partner_mem {n : ℕ} {l : List α} {m : List (α × α)} (hm : m ∈ matchings n l) {x : α}
    (hx : x ∈ l) : partner m x ∈ l := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => cases hx
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => cases hx
    | cons a l =>
      rw [matchings] at hm
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
      rw [partner]
      split_ifs with h1 h2
      · exact List.mem_cons_of_mem _ hy
      · exact List.mem_cons_self
      · have hxl : x ∈ l.erase y :=
          (List.mem_erase_of_ne h2).mpr ((List.mem_cons.mp hx).resolve_left h1)
        exact List.mem_cons_of_mem _ (List.mem_of_mem_erase (ih hm' hxl))

/-- The product of the transpositions of a matching sends each element to its partner. -/
theorem swapsPerm_eq_partner {n : ℕ} {l : List α} (hl : l.Nodup) {m : List (α × α)}
    (hm : m ∈ matchings n l) {x : α} (hx : x ∈ l) : swapsPerm m x = partner m x := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => cases hx
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => cases hx
    | cons a l =>
      rw [matchings] at hm
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      change (Equiv.swap a y * swapsPerm m') x = _
      rw [Equiv.Perm.mul_apply, partner]
      split_ifs with h1 h2
      · subst h1
        rw [fixes hm' fun h => ha (List.mem_of_mem_erase h), Equiv.swap_apply_left]
      · subst h2
        rw [fixes hm' fun h => ((List.Nodup.mem_erase_iff hl).mp h).1 rfl, Equiv.swap_apply_right]
      · have hxl : x ∈ l.erase y :=
          (List.mem_erase_of_ne h2).mpr ((List.mem_cons.mp hx).resolve_left h1)
        have hp := partner_mem hm' hxl
        rw [ih (hl.erase y) hm' hxl]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ List.mem_of_mem_erase hp))
          fun h => ((List.Nodup.mem_erase_iff hl).mp hp).1 h

/-- Taking the partner is an involution without fixed points. -/
theorem partner_partner {n : ℕ} {l : List α} (hl : l.Nodup) {m : List (α × α)}
    (hm : m ∈ matchings n l) {x : α} (hx : x ∈ l) :
    partner m (partner m x) = x ∧ partner m x ≠ x := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => cases hx
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => cases hx
    | cons a l =>
      rw [matchings] at hm
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      have hya : y ≠ a := fun h => ha (h ▸ hy)
      by_cases h1 : x = a
      · subst h1
        simp [partner, hya]
      by_cases h2 : x = y
      · subst h2
        simp [partner, hya, hya.symm]
      have hxl : x ∈ l.erase y :=
        (List.mem_erase_of_ne h2).mpr ((List.mem_cons.mp hx).resolve_left h1)
      have hp := partner_mem hm' hxl
      have h3 : partner m' x ≠ a := fun h => ha (h ▸ List.mem_of_mem_erase hp)
      have h4 : partner m' x ≠ y := fun h => ((List.Nodup.mem_erase_iff hl).mp hp).1 h
      simpa [partner, h1, h2, h3, h4] using ih (hl.erase y) hm' hxl

private theorem partner_map {f : α → β} (hf : Function.Injective f) (m : List (α × α)) (x : α) :
    partner (m.map (Prod.map f f)) (f x) = f (partner m x) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [List.map_cons, partner, Prod.map_fst, Prod.map_snd, hf.eq_iff, ih]
    split_ifs <;> rfl

private theorem matchings_map {f : α → β} (hf : Function.Injective f) (n : ℕ) (l : List α) :
    matchings n (l.map f) = (matchings n l).map (List.map (Prod.map f f)) := by
  induction n generalizing l with
  | zero => cases l <;> simp [matchings]
  | succ n ih =>
    cases l with
    | nil => simp [matchings]
    | cons a l =>
      simp only [List.map_cons, matchings, List.flatMap_map, List.map_flatMap]
      congr 1
      funext y
      rw [← List.map_erase hf, ih, List.map_map, List.map_map]
      rfl

end Matchings

variable {N K : ℕ}

/-- The number of a photon field: zero for the external one, `t + 1` for the one of vertex `t`. -/
def fieldNumber {κ : Fin N → Wick.VertexKind} : Fin 1 ⊕ Wick.PhotonSlot κ → ℕ :=
  Sum.elim (fun _ => 0) fun s => s.1.val + 1

private theorem slots_kind (d : ℕ) : (kind d).photonSlots = d % 2 := by
  unfold kind
  split_ifs with h1 h2 <;> simp [Wick.VertexKind.photonSlots] <;> omega

private theorem fieldNumber_injective (w : Fin N → ℕ) :
    Function.Injective (fieldNumber (κ := kinds w)) := by
  rintro (i | ⟨t, j⟩) (i' | ⟨t', j'⟩) h
  · rw [Subsingleton.elim i i']
  · simp [fieldNumber] at h
  · simp [fieldNumber] at h
  · have ht : t = t' := Fin.ext (by simpa [fieldNumber] using h)
    subst ht
    have hs : (kinds w t).photonSlots ≤ 1 := by
      change (kind (w t)).photonSlots ≤ 1
      rw [slots_kind]; omega
    have := j.isLt
    have := j'.isLt
    rw [show j = j' from Fin.ext (by omega)]

/-- The numbers of the photon fields of a list of costs, counted from `k + 1`. -/
def fieldsFrom : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, d :: w => if d % 2 = 1 then (k + 1) :: fieldsFrom (k + 1) w else fieldsFrom (k + 1) w

/-- The compositions of `K` into `N` positive parts, as lists. -/
def costLists : ℕ → ℕ → List (List ℕ)
  | 0, K => if K = 0 then [[]] else []
  | N + 1, K => (List.range K).flatMap fun n => (costLists N (K - (n + 1))).map (List.cons (n + 1))

private theorem costLists_eq (N K : ℕ) : costLists N K = (codes N K).map List.ofFn := by
  induction N generalizing K with
  | zero => by_cases h : K = 0 <;> simp [costLists, codes, h]
  | succ N ih =>
    simp only [costLists, codes, List.map_flatMap, ih, List.map_map]
    congr 1
    funext n
    refine List.map_congr_left fun w _ => ?_
    simp [List.ofFn_succ]

private theorem fieldsFrom_eq (k : ℕ) {N : ℕ} (w : Fin N → ℕ) :
    fieldsFrom k (List.ofFn w) = (List.finRange N).flatMap fun t =>
      (List.finRange (kind (w t)).photonSlots).map fun _ => k + t.val + 1 := by
  induction N generalizing k with
  | zero => simp [fieldsFrom]
  | succ N ih =>
    rw [List.ofFn_succ, fieldsFrom, ih, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have hs := slots_kind (w 0)
    have ht : (fun t : Fin N => (List.finRange (kind (w t.succ)).photonSlots).map
          fun _ => k + 1 + t.val + 1) =
        fun t => (List.finRange (kind (w t.succ)).photonSlots).map
          fun _ => k + t.succ.val + 1 := by
      funext t
      rw [Fin.val_succ, show k + 1 + t.val + 1 = k + (t.val + 1) + 1 by omega]
    rw [ht]
    split_ifs with h
    · rw [h] at hs
      rw [show (List.finRange (kind (w 0)).photonSlots).map (fun _ => k + (0 : Fin (N+1)).val + 1) =
        [k + 1] by rw [List.map_const', List.length_finRange, hs]; rfl]
      rfl
    · rw [show (kind (w 0)).photonSlots = 0 by omega]
      rfl

private theorem fields_eq (w : Fin N → ℕ) :
    0 :: fieldsFrom 0 (List.ofFn w) = (slotList (kinds w)).map fieldNumber := by
  rw [slotList, List.map_cons, List.map_flatMap, fieldsFrom_eq]
  refine congrArg (0 :: ·) (List.flatMap_congr fun t _ => ?_)
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  change 0 + t.val + 1 = t.val + 1
  rw [Nat.zero_add]

/-- The number of the partner of the external photon field and, for each vertex, its cost and the
number of the partner of its photon field; zero if the partner is external or there is no field. -/
def reading (R : RepC N) : ℕ × List (ℕ × ℕ) :=
  (fieldNumber (R.rep.1.2 (.inl 0)), (List.finRange N).map fun i =>
    (cost R.grad i, if h : 0 < (R.kinds i).photonSlots then
      fieldNumber (R.rep.1.2 (.inr ⟨i, ⟨0, h⟩⟩)) else 0))

/-- The partner in a list of pairs of natural numbers, by the equality test of the kernel. -/
def mate : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: m, x => bif Nat.beq x p.1 then p.2 else bif Nat.beq x p.2 then p.1 else mate m x

private theorem mate_eq (m : List (ℕ × ℕ)) (x : ℕ) : mate m x = partner m x := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rw [mate, partner, ih]
    by_cases h1 : x = p.1
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1]; rfl
    rw [ite_eq_right h1, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h1), Bool.cond_false]
    by_cases h2 : x = p.2
    · rw [ite_eq_left h2, Nat.beq_eq.mpr h2]; rfl
    rw [ite_eq_right h2, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h2), Bool.cond_false]

/-- The pairs of a field and its partner, field by field. -/
def pairing (l : List ℕ) (m : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun s => (s, mate m s)

/-- The cuts of the line crossed by the pairs, as the digits of a binary number: the pair of the
fields `a` and `b` crosses the cuts between them. -/
def crossed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: m => Nat.lor (Nat.xor (2 ^ p.1 - 1) (2 ^ p.2 - 1)) (crossed m)

private theorem testBit_crossed (m : List (ℕ × ℕ)) (t : ℕ) :
    (crossed m).testBit t = true ↔ ∃ p ∈ m, (p.1 ≤ t ∧ t < p.2) ∨ (p.2 ≤ t ∧ t < p.1) := by
  induction m with
  | nil => simp [crossed]
  | cons p m ih =>
    change (((2 ^ p.1 - 1) ^^^ (2 ^ p.2 - 1)) ||| crossed m).testBit t = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, Bool.or_eq_true, ih, List.exists_mem_cons_iff]
    refine or_congr ?_ Iff.rfl
    by_cases h1 : t < p.1 <;> by_cases h2 : t < p.2 <;> simp [h1, h2] <;> omega

/-- Every pair of a matching consists of two elements which are partners of each other. -/
theorem partner_of_mem {α : Type*} [DecidableEq α] {n : ℕ} {l : List α} (hl : l.Nodup)
    {m : List (α × α)} (hm : m ∈ matchings n l) {p : α × α} (hp : p ∈ m) :
    p.1 ∈ l ∧ p.2 ∈ l ∧ partner m p.1 = p.2 ∧ partner m p.2 = p.1 := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => simp only [matchings, List.mem_singleton] at hm; subst hm; cases hp
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => simp only [matchings, List.mem_singleton] at hm; subst hm; cases hp
    | cons a l =>
      rw [matchings] at hm
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      have hya : y ≠ a := fun h => ha (h ▸ hy)
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [partner, hya, hy]
      · obtain ⟨h1, h2, h3, h4⟩ := ih (hl.erase y) hm' hp
        have ne (x : α) (hx : x ∈ l.erase y) : x ≠ a ∧ x ≠ y :=
          ⟨fun h => ha (h ▸ List.mem_of_mem_erase hx),
            fun h => ((List.Nodup.mem_erase_iff hl).mp hx).1 h⟩
        refine ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase h1),
          List.mem_cons_of_mem _ (List.mem_of_mem_erase h2), ?_, ?_⟩
        · rw [partner, ite_eq_right (ne _ h1).1, ite_eq_right (ne _ h1).2, h3]
        · rw [partner, ite_eq_right (ne _ h2).1, ite_eq_right (ne _ h2).2, h4]

/-- The first element occurs in no other pair. -/
theorem partner_of_mem_tail {α : Type*} [DecidableEq α] {n : ℕ} {a : α} {l : List α}
    (hl : (a :: l).Nodup) {q : α × α} {m : List (α × α)} (hm : q :: m ∈ matchings n (a :: l))
    {p : α × α} (hp : p ∈ m) : p.1 ≠ a ∧ p.2 ≠ a := by
  cases n with
  | zero => simp [matchings] at hm
  | succ n =>
    rw [matchings] at hm
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
    obtain ⟨m', hm', he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨h1, h2, -, -⟩ := partner_of_mem (hl.erase y) hm' hp
    exact ⟨fun h => ha (h ▸ List.mem_of_mem_erase h1),
      fun h => ha (h ▸ List.mem_of_mem_erase h2)⟩

/-- Every element of the list belongs to a pair of the matching. -/
theorem exists_pair {α : Type*} [DecidableEq α] {n : ℕ} {l : List α} {m : List (α × α)}
    (hm : m ∈ matchings n l) {x : α} (hx : x ∈ l) : ∃ p ∈ m, x = p.1 ∨ x = p.2 := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => cases hx
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => cases hx
    | cons a l =>
      rw [matchings] at hm
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
      by_cases h1 : x = a
      · exact ⟨_, List.mem_cons_self, .inl h1⟩
      by_cases h2 : x = y
      · exact ⟨_, List.mem_cons_self, .inr h2⟩
      obtain ⟨p, hp, h⟩ :=
        ih hm' ((List.mem_erase_of_ne h2).mpr ((List.mem_cons.mp hx).resolve_left h1))
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- The costs, each with the partner found in a list which follows the odd costs. -/
def attach : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _ => []
  | d :: w, [] => (d, 0) :: attach w []
  | d :: w, q :: p => if d % 2 = 0 then (d, 0) :: attach w (q :: p) else (d, q.2) :: attach w p

/-- The readings of all standard entries, computed with natural numbers only. -/
def readings (K N : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  (costLists N K).flatMap fun w =>
    let l := fieldsFrom 0 w
    ((matchings (l.length + 1) (0 :: l)).filterMap fun m =>
      bif Nat.beq (crossed m.tail) (2 ^ N - 2) then some (mate m 0, attach w (pairing l m))
      else none)

/-- A selection followed by a map, read off from a list of preimages. -/
theorem map_filter_filterMap {α β γ : Type*} (l : List α) (f : α → Option β) (p : β → Bool)
    (F : β → γ) (g : α → Option γ)
    (h : ∀ a ∈ l, ∃ b, f a = some b ∧ g a = if p b then some (F b) else none) :
    ((l.filterMap f).filter p).map F = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, hb, hg⟩ := h a List.mem_cons_self
    have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [List.filterMap_cons_some hb, List.filter_cons]
    cases hp : p b with
    | true => rw [List.filterMap_cons_some (by rw [hg, hp]; rfl)]; simp [ih]
    | false => rw [List.filterMap_cons_none (by rw [hg, hp]; rfl)]; simpa using ih

private theorem attach_even {d : ℕ} (h : d % 2 = 0) (w : List ℕ) (p : List (ℕ × ℕ)) :
    attach (d :: w) p = (d, 0) :: attach w p := by
  cases p with
  | nil => rfl
  | cons q p => rw [attach, ite_eq_left h]

private theorem attach_odd {d : ℕ} (h : d % 2 = 1) (w : List ℕ) (q : ℕ × ℕ) (p : List (ℕ × ℕ)) :
    attach (d :: w) (q :: p) = (d, q.2) :: attach w p := by
  rw [attach, ite_eq_right (by omega)]

private theorem attach_eq (k : ℕ) {N : ℕ} (w : Fin N → ℕ) (f : ℕ → ℕ) :
    attach (List.ofFn w) ((fieldsFrom k (List.ofFn w)).map fun s => (s, f s)) =
      (List.finRange N).map fun i => (w i, if w i % 2 = 1 then f (k + i.val + 1) else 0) := by
  induction N generalizing k with
  | zero => simp [attach]
  | succ N ih =>
    have hr : ((List.finRange N).map fun i : Fin N =>
        (w i.succ, if w i.succ % 2 = 1 then f (k + 1 + i.val + 1) else 0)) =
        (List.finRange N).map ((fun i => (w i, if w i % 2 = 1 then f (k + i.val + 1) else 0)) ∘
          Fin.succ) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Fin.val_succ]
      rw [show k + 1 + i.val + 1 = k + (i.val + 1) + 1 by omega]
    rw [List.ofFn_succ, fieldsFrom, List.finRange_succ, List.map_cons, List.map_map, ← hr]
    rcases Nat.mod_two_eq_zero_or_one (w 0) with h | h
    · rw [ite_eq_right (by omega), attach_even h, ih, ite_eq_right (by omega)]
    · rw [ite_eq_left h, List.map_cons, attach_odd h, ih, ite_eq_left h]
      simp

private theorem mem_fields (w : Fin N → ℕ) (s : ℕ) : s ∈ fieldsFrom 0 (List.ofFn w) ↔
    ∃ x : Wick.PhotonSlot (kinds w), x.1.val + 1 = s := by
  rw [fieldsFrom_eq]
  constructor
  · intro h
    obtain ⟨t, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨t, j⟩, by simp⟩
  · rintro ⟨⟨t, j⟩, rfl⟩
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr
      ⟨j, List.mem_finRange j, by simp⟩⟩

/-- The binary number shows whether every cut of the line is crossed. -/
theorem crossed_iff (w : Fin N → ℕ) (C : Contraction 1 1 (kinds w)) {n : ℕ} {m : List (ℕ × ℕ)}
    (hm : m ∈ matchings n (0 :: fieldsFrom 0 (List.ofFn w)))
    (hf : ∀ x, partner m (fieldNumber x) = fieldNumber (C.1.2 x)) :
    crossed m.tail = 2 ^ N - 2 ↔ SeCovered C := by
  have hl := mem_fields w
  have hnd : (0 :: fieldsFrom 0 (List.ofFn w)).Nodup := by
    rw [fields_eq]
    exact (slotList_nodup (kinds w)).map (fieldNumber_injective w)
  obtain ⟨q, m', rfl⟩ : ∃ q m', m = (0, q) :: m' := by
    cases n with
    | zero => simp [matchings] at hm
    | succ n =>
      rw [matchings] at hm
      obtain ⟨y, _, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m', _, rfl⟩ := List.mem_map.mp h
      exact ⟨y, m', rfl⟩
  have hq := partner_of_mem hnd hm List.mem_cons_self
  have hinner (p) (hp : p ∈ m') : ∃ x y : Wick.PhotonSlot (kinds w),
      p = (x.1.val + 1, y.1.val + 1) ∧ C.1.2 (.inr x) = .inr y ∧ C.1.2 (.inr y) = .inr x := by
    obtain ⟨h1, h2, h3, h4⟩ := partner_of_mem hnd hm (List.mem_cons_of_mem _ hp)
    have hdis := partner_of_mem_tail hnd hm hp
    obtain ⟨x, hx⟩ := (hl _).mp ((List.mem_cons.mp h1).resolve_left hdis.1)
    obtain ⟨y, hy⟩ := (hl _).mp ((List.mem_cons.mp h2).resolve_left hdis.2)
    refine ⟨x, y, Prod.ext hx.symm hy.symm, fieldNumber_injective w ?_,
      fieldNumber_injective w ?_⟩
    · rw [← hf (.inr x)]
      exact (congrArg _ hx).trans (h3.trans hy.symm)
    · rw [← hf (.inr y)]
      exact (congrArg _ hy).trans (h4.trans hx.symm)
  have key (x : Wick.PhotonSlot (kinds w)) (t : Fin N) :
      (Sum.elim (fun _ => false) (fun s' => decide (t < s'.1)) (C.1.2 (.inr x)) = true) ↔
        ∃ y : Wick.PhotonSlot (kinds w), C.1.2 (.inr x) = .inr y ∧ t < y.1 := by
    rcases C.1.2 (.inr x) with i | y <;> simp
  have hbit (t : ℕ) : (2 ^ N - 2).testBit t = decide (1 ≤ t ∧ t < N) := by
    have h : 2 ^ N - 2 = (2 ^ N - 1) ^^^ (2 ^ (min N 1) - 1) := by
      cases N with
      | zero => rfl
      | succ N =>
        rw [show min (N + 1) 1 = 1 by omega, show 2 ^ (N + 1) - 1 = 2 * (2 ^ N - 1) + 1 by
          have := Nat.two_pow_pos N; rw [pow_succ]; omega]
        rw [show (2 * (2 ^ N - 1) + 1) ^^^ (2 ^ 1 - 1) = 2 * (2 ^ N - 1) by

          generalize 2 ^ N - 1 = k
          apply Nat.eq_of_testBit_eq
          intro i
          cases i
          · simp
          · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
            simp]
        rw [pow_succ]; omega
    rw [h, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < N <;> by_cases h2 : t < min N 1 <;> simp [h1, h2] <;> omega
  change crossed m' = _ ↔ _
  constructor
  · intro h t ht
    have hb := hbit (t.val + 1)
    rw [← h, decide_eq_true (by omega)] at hb
    obtain ⟨p, hp, hpt⟩ := (testBit_crossed m' _).mp hb
    obtain ⟨x, y, rfl, hxy, hyx⟩ := hinner p hp
    rcases hpt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, Fin.le_def.mpr (by simpa using h1), (key x t).mpr ⟨y, hxy, by
        rw [Fin.lt_def]; dsimp only at h2; omega⟩⟩
    · exact ⟨y, Fin.le_def.mpr (by simpa using h1), (key y t).mpr ⟨x, hyx, by
        rw [Fin.lt_def]; dsimp only at h2; omega⟩⟩
  · intro h
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [hbit, Bool.eq_iff_iff, testBit_crossed, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, hpt⟩
      obtain ⟨x, y, rfl, -, -⟩ := hinner p hp
      have := x.1.isLt
      have := y.1.isLt
      dsimp only at hpt
      omega
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, hc⟩ := h ⟨t - 1, by omega⟩ (by dsimp only; omega)
      obtain ⟨y, hxy, hy⟩ := (key x _).mp hc
      rw [Fin.le_def] at hx
      rw [Fin.lt_def] at hy
      dsimp only at hx hy
      obtain ⟨p, hp, hxp⟩ := exists_pair hm (List.mem_cons_of_mem 0 ((hl _).mpr ⟨x, rfl⟩))
      have hpx := hf (.inr x)
      rw [hxy] at hpx
      change partner _ (x.1.val + 1) = y.1.val + 1 at hpx
      obtain ⟨-, -, h3, h4⟩ := partner_of_mem hnd hm hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hxp with hxp | hxp
        · dsimp only at hxp; omega
        · rw [hxp, h4] at hpx
          dsimp only at hpx; omega
      · refine ⟨p, hp, ?_⟩
        rcases hxp with hxp | hxp
        · rw [hxp, h3] at hpx
          left; omega
        · rw [hxp, h4] at hpx
          right; omega

/-- Reading the entries of the catalogue is a computation with natural numbers. -/
theorem map_reading_entries (K N : ℕ) : (entries K N).map reading = readings K N := by
  rw [entries, readings, costLists_eq, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun w hw => ?_
  have hw := (mem_codes w).mp hw
  have hinj := fieldNumber_injective w
  have hnd := slotList_nodup (kinds w)
  rw [List.map_map, standard, stdContractions]
  change _ = (matchings (0 :: fieldsFrom 0 (List.ofFn w)).length
    (0 :: fieldsFrom 0 (List.ofFn w))).filterMap _
  rw [fields_eq, List.length_map, matchings_map hinj, List.filterMap_map]
  refine map_filter_filterMap _ _ _ _ _ fun m hm => ?_
  have hs (x) : swapsPerm m x = partner m x := swapsPerm_eq_partner hnd hm (mem_slotList x)
  have hc : ∀ x, swapsPerm m (swapsPerm m x) = x ∧ swapsPerm m x ≠ x := fun x => by
    rw [hs, hs]
    exact partner_partner hnd hm (mem_slotList x)
  refine ⟨⟨(stdSigma (kinds w) N false, swapsPerm m), hc⟩, dite_eq_left hc, ?_⟩
  have hf (x) : partner (m.map (Prod.map fieldNumber fieldNumber)) (fieldNumber x) =
      fieldNumber (swapsPerm m x) := by rw [hs, partner_map hinj]
  have h0 := hf (.inl 0)
  have hm' : m.map (Prod.map fieldNumber fieldNumber) ∈
      matchings (slotList (kinds w)).length (0 :: fieldsFrom 0 (List.ofFn w)) := by
    rw [fields_eq, matchings_map hinj]
    exact List.mem_map_of_mem hm
  have hb := crossed_iff w ⟨(stdSigma (kinds w) N false, swapsPerm m), hc⟩ hm' hf
  simp only [Function.comp_apply, pairing, mate_eq, Bool.cond_eq_ite, Nat.beq_eq]
  refine if_congr (hb.trans decide_eq_true_iff.symm) (congrArg some (Prod.ext h0 ?_)) rfl
  refine (attach_eq 0 w _).trans (List.map_congr_left fun i _ => ?_)
  have hk : (kinds w i).photonSlots = w i % 2 := slots_kind (w i)
  change (w i, _) = (cost (grad w) i, _)
  rw [cost_grad hw.1]
  refine Prod.ext rfl ?_
  change (if w i % 2 = 1 then _ else 0) = if h : 0 < (kinds w i).photonSlots then _ else 0
  by_cases h : w i % 2 = 1
  · rw [ite_eq_left h, dite_eq_left (show 0 < (kinds w i).photonSlots by omega), Nat.zero_add]
    exact hf (.inr ⟨i, ⟨0, by omega⟩⟩)
  · rw [ite_eq_right h, dite_eq_right (show ¬ 0 < (kinds w i).photonSlots by omega)]

end QED.OpenCatalogue
