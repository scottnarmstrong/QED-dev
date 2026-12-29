/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.SeriesLaws

/-!
# The vertex as a sum over words

`sum_bareVertex_eq_restSum`: the sum of the vertex words with their mass insertions, times the
powers of the mass shifts, is a sum over words of points (`restSum` from the beginning).

A word of points is read as a word of photons, the place of the external vertex and the numbers of
unit points behind the other points (`exists_insertUnits`, `decode_insertUnits`). For the magnetic
moment the transfer point is one more point; its place gives the sign `transferSign`.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The word without the points `x`. -/
private def erasePoint (x : Point 4) (v : PhotonWord) : PhotonWord := v.filter (· != x)

/-- The photon of a photon point. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- The photons of a word in their order; all other points are left out. -/
private def photonWord (v : PhotonWord) : List Photon := v.filterMap photonName

/-- The number of the unit points before the external vertex. -/
private def leftUnits (v : PhotonWord) : ℕ := (beforeVertex v).count .unit

/-- The number of the unit points behind the external vertex. -/
private def rightUnits (v : PhotonWord) : ℕ := v.count .unit - leftUnits v

/-- No unit point stands behind the last point of the word. -/
private def lastZero {n : ℕ} (a : Fin n → Fin 5) : Prop :=
  ∀ i, i.val + 1 = n → a i = 0

/-- A word with its units begins with its first point and the units behind this point. -/
private theorem insertUnits_cons (x : Option Photon) (xs : List (Option Photon))
    (a : Fin (xs.length + 1) → Fin 5) :
    insertUnits (x :: xs) a =
      Point.ofMark x :: (List.replicate (a 0).val .unit ++ insertUnits xs (Fin.tail a)) := by
  simp [insertUnits, List.ofFn_succ, Fin.tail]

/-- The first point of a word with its units is the first point of the word. -/
private theorem insertUnits_head (xs : List (Option Photon)) (a : Fin xs.length → Fin 5) :
    (insertUnits xs a).head? = xs.head?.map Point.ofMark := by
  cases xs with
  | nil => simp [insertUnits]
  | cons x xs => simp [insertUnits_cons]

/-- Without its unit points the word with its units is the word. -/
private theorem withoutUnit_insertUnits (xs : List (Option Photon)) (a : Fin xs.length → Fin 5) :
    erasePoint .unit (insertUnits xs a) = xs.map Point.ofMark := by
  induction xs with
  | nil => simp [insertUnits, erasePoint]
  | cons x xs ih =>
    rw [insertUnits_cons]
    have h := ih (Fin.tail a)
    unfold erasePoint at h ⊢
    cases x <;> simp [Point.ofMark, h]

/-- If a word does not begin with a unit point, the units in front of it can be split off in one way
only. -/
private theorem unitRun_split (n : ℕ) (v : PhotonWord) (h : v.head? ≠ some .unit) :
    ((List.replicate n (Point.unit : Point 4) ++ v).takeWhile (· == .unit) =
      List.replicate n .unit) ∧
    ((List.replicate n (Point.unit : Point 4) ++ v).dropWhile (· == .unit) = v) := by
  have hd := List.dropWhile_beq_eq_self_of_head?_ne h
  have ht : v.takeWhile (· == .unit) = [] := by
    have he := List.takeWhile_append_dropWhile (p := (· == (Point.unit : Point 4))) (l := v)
    rw [hd] at he
    have hl := congrArg List.length he
    simpa using hl
  have hr : ∀ x ∈ List.replicate n (Point.unit : Point 4), x == Point.unit := by
    intro x hx
    simp [List.eq_of_mem_replicate hx]
  simp [List.takeWhile_append_of_pos hr, List.dropWhile_append_of_pos hr, ht, hd]

/-- The numbers of the units are determined by the word with its units. -/
private theorem insertUnits_injective (xs : List (Option Photon)) :
    Function.Injective (insertUnits xs) := by
  induction xs with
  | nil =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | cons x xs ih =>
    intro a b h
    simp only [insertUnits_cons, List.cons.injEq, true_and] at h
    have hhead (f : Fin xs.length → Fin 5) : (insertUnits xs f).head? ≠ some .unit := by
      rw [insertUnits_head]
      cases xs with
      | nil => simp
      | cons y ys => cases y <;> simp [Point.ofMark]
    obtain ⟨ha, ha'⟩ := unitRun_split (a 0).val (insertUnits xs (Fin.tail a)) (hhead _)
    obtain ⟨hb, hb'⟩ := unitRun_split (b 0).val (insertUnits xs (Fin.tail b)) (hhead _)
    have h0 : a 0 = b 0 := by
      apply Fin.ext
      have he := congrArg (fun v : PhotonWord => (v.takeWhile (· == .unit)).length) h
      change ((List.replicate (a 0).val (Point.unit : Point 4) ++
        insertUnits xs (Fin.tail a)).takeWhile (· == .unit)).length =
          ((List.replicate (b 0).val (Point.unit : Point 4) ++
            insertUnits xs (Fin.tail b)).takeWhile (· == .unit)).length at he
      rw [ha, hb, List.length_replicate, List.length_replicate] at he
      exact he
    have ht : Fin.tail a = Fin.tail b := ih (ha'.symm.trans (congrArg
      (fun v : PhotonWord => v.dropWhile (· == .unit)) h |>.trans hb'))
    funext i
    refine Fin.cases h0 (fun j => congrFun ht j) i

/-- A word that does not begin with a unit point, with at most four unit points, is the word without
them with inserted units. -/
private theorem exists_insertUnits (xs : List (Option Photon)) (v : PhotonWord)
    (hv : erasePoint .unit v = xs.map Point.ofMark) (hhead : v.head? ≠ some .unit)
    (hu : v.count .unit ≤ 4) : ∃ a, insertUnits xs a = v := by
  induction xs generalizing v with
  | nil =>
    have he : v = [] := by
      cases v with
      | nil => rfl
      | cons x v =>
        have hx : x ≠ .unit := by simpa using hhead
        simp [erasePoint, hx] at hv
    subst v
    exact ⟨fun i => Fin.elim0 i, by simp [insertUnits]⟩
  | cons x xs ih =>
    cases v with
    | nil => simp [erasePoint] at hv
    | cons y v =>
      have hy : y ≠ .unit := by simpa using hhead
      have hcore : y = Point.ofMark x ∧ erasePoint .unit v = xs.map Point.ofMark := by
        simpa [erasePoint, hy] using hv
      let run := v.takeWhile (· == (Point.unit : Point 4))
      let tail := v.dropWhile (· == (Point.unit : Point 4))
      have hv' : run ++ tail = v := List.takeWhile_append_dropWhile
      have hr : run = List.replicate run.length (Point.unit : Point 4) := by
        apply List.eq_replicate_of_mem
        intro z hz
        exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_takeWhile (l := v)) z hz)
      have ht : erasePoint .unit tail = xs.map Point.ofMark := by
        have h := hcore.2
        rw [← hv', hr] at h
        simpa [erasePoint] using h
      have hh : tail.head? ≠ some .unit := by
        intro h
        have he := List.head?_dropWhile_not (· == (Point.unit : Point 4)) v
        dsimp [tail] at h
        simp [h] at he
      have hc : run.length + tail.count .unit ≤ 4 := by
        have h : v.count .unit ≤ 4 := (List.count_le_count_cons (b := y)).trans hu
        rw [← hv', List.count_append, hr, List.count_replicate_self] at h
        exact h
      obtain ⟨a, ha⟩ := ih tail ht hh (by omega)
      let n : Fin 5 := ⟨run.length, by omega⟩
      refine ⟨Fin.cons n a, ?_⟩
      rw [insertUnits_cons, Fin.cons_zero, Fin.tail_cons, ha, ← hcore.1]
      apply congrArg (List.cons y)
      change List.replicate run.length .unit ++ tail = v
      exact (congrArg (· ++ tail) hr.symm).trans hv'

/-- A word with its units ends with the last point of the word exactly if no unit stands behind it.
-/
private theorem insertUnits_last (xs : List (Option Photon)) (a : Fin xs.length → Fin 5) :
    (insertUnits xs a).getLast? =
      if lastZero a then xs.getLast?.map Point.ofMark else some .unit := by
  induction xs with
  | nil => simp [insertUnits, lastZero]
  | cons x xs ih =>
    rw [insertUnits_cons]
    cases xs with
    | nil =>
      have hz : lastZero a ↔ a 0 = 0 := by
        simp [lastZero, Fin.forall_fin_succ]
      rw [if_congr hz rfl rfl]
      by_cases h0 : a 0 = 0
      · simp [h0, insertUnits]
      · have hn : (a 0).val ≠ 0 := fun h => h0 (Fin.ext h)
        simp [h0, hn, insertUnits, List.getLast?_cons, List.getLast?_replicate]
    | cons y ys =>
      have hz : lastZero a ↔ lastZero (Fin.tail a) := by
        change (∀ i : Fin ((ys.length + 1) + 1), i.val + 1 = _ → a i = 0) ↔ _
        rw [Fin.forall_fin_succ]
        simp [lastZero, Fin.tail]
      have hn : insertUnits (y :: ys) (Fin.tail a) ≠ [] := by simp [insertUnits_cons]
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ hn, ih, hz]
      rfl

/-- The part before the external vertex ends at the first external vertex. -/
private theorem beforeVertex_append_external (l r : PhotonWord) (h : Point.external ∉ l) :
    beforeVertex (l ++ .external :: r) = l := by
  unfold beforeVertex
  have hl : ∀ x ∈ l, decide (x ≠ (Point.external : Point 4)) = true := by
    intro x hx
    apply decide_eq_true
    rintro rfl
    exact h hx
  rw [List.takeWhile_append_of_pos hl]
  simp

/-- The points `x` can be left out before or after the part before the external vertex is taken. -/
private theorem beforeVertex_erasePoint {x : Point 4} (v : PhotonWord) (hx : x ≠ .external) :
    beforeVertex (erasePoint x v) = erasePoint x (beforeVertex v) := by
  unfold beforeVertex erasePoint
  rw [List.takeWhile_filter]
  have h : (fun y : Point 4 => !(y != x) || decide (y ≠ .external)) =
      fun y => decide (y ≠ .external) := by
    funext y
    by_cases hy : y = .external
    · subst y
      simp [Ne.symm hx]
    · simp [hy]
  rw [h]

/-- The number of the other points stays the same. -/
private theorem count_erasePoint {x y : Point 4} (v : PhotonWord) (h : y ≠ x) :
    (erasePoint x v).count y = v.count y := by
  exact List.count_filter (by simpa using h)

/-- The photons of two words one after the other. -/
@[simp]
private theorem photonWord_append (v w : PhotonWord) :
    photonWord (v ++ w) = photonWord v ++ photonWord w := List.filterMap_append

/-- If `x` is not a photon point, the photons stay the same. -/
private theorem photonWord_erasePoint {x : Point 4} (v : PhotonWord) (hx : photonName x = none) :
    photonWord (erasePoint x v) = photonWord v := by
  unfold photonWord erasePoint
  rw [List.filterMap_filter]
  congr 1
  funext y
  by_cases h : y = x <;> simp [h, hx]

/-- A photon occurs in the list of the photons as often as in the word. -/
private theorem count_photonWord (v : PhotonWord) (i : Photon) :
    (photonWord v).count i = v.count (.photon i) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x <;> simp [photonWord, photonName, List.filterMap_cons, List.count_cons, show
      (v.filterMap photonName).count i = v.count (.photon i) from ih, beq_iff_eq]

/-- The units before and behind the external vertex are all units. -/
private theorem left_add_right (v : PhotonWord) : leftUnits v + rightUnits v = v.count .unit := by
  have h : leftUnits v ≤ v.count .unit :=
    (List.takeWhile_prefix (l := v) (fun x => x ≠ (Point.external : Point 4))).count_le Point.unit
  unfold rightUnits
  omega

/-- The number of the units is the sum of the numbers that were inserted. -/
private theorem insertUnits_unitMasses (xs : List (Option Photon)) (a : Fin xs.length → Fin 5) :
    (insertUnits xs a).count .unit = ∑ i, (a i).val := by
  induction xs with
  | nil => simp [insertUnits]
  | cons x xs ih =>
    change (insertUnits (x :: xs) a).count .unit = ∑ i : Fin (xs.length + 1), (a i).val
    rw [insertUnits_cons, Fin.sum_univ_succ]
    cases x <;> simp [Point.ofMark, List.count_append, ih, Fin.tail]

/-- The units before the external vertex are those behind the points to the left of it. -/
private theorem insertUnits_leftUnits (l r : List Photon)
    (a : Fin ((l.map some ++ [none]) ++ r.map some).length → Fin 5) :
    leftUnits (insertUnits ((l.map some ++ [none]) ++ r.map some) a) =
      ∑ i, if i.val < l.length then (a i).val else 0 := by
  induction l with
  | nil =>
    change leftUnits (insertUnits (none :: r.map some) a) = _
    rw [insertUnits_cons]
    rw [Point.ofMark]
    unfold leftUnits
    rw [show beforeVertex (.external :: _) = [] from beforeVertex_append_external [] _ (by simp)]
    simp
  | cons x l ih =>
    let xs : List (Option Photon) := (l.map some ++ [none]) ++ r.map some
    change Fin (xs.length + 1) → Fin 5 at a
    change leftUnits (insertUnits (some x :: xs) a) =
      ∑ i : Fin (xs.length + 1), if i.val < l.length + 1 then (a i).val else 0
    have hrun : ∀ y ∈ List.replicate (a 0).val (Point.unit : Point 4),
        decide (y ≠ Point.external) = true := by
      intro y hy
      simp [List.eq_of_mem_replicate hy]
    have hb : beforeVertex (.photon x ::
        (List.replicate (a 0).val .unit ++ insertUnits xs (Fin.tail a))) =
        .photon x :: (List.replicate (a 0).val .unit ++ beforeVertex
            (insertUnits xs (Fin.tail a))) := by
      unfold beforeVertex
      rw [List.takeWhile_cons_of_pos (p := fun y : Point 4 => y ≠ .external) (by simp),
        List.takeWhile_append_of_pos hrun]
    rw [insertUnits_cons, Fin.sum_univ_succ]
    unfold leftUnits
    rw [Point.ofMark, hb]
    have ht : (beforeVertex (insertUnits xs (Fin.tail a))).count .unit =
      ∑ i : Fin xs.length, if i.val < l.length then ((Fin.tail a) i).val else 0 :=
        ih (Fin.tail a)
    simp [List.count_append, ht, Fin.tail]

/-- The numbers `a` belong to the orders `j`, `k` of the mass exactly if `j` units stand before the
external vertex and `k` behind it, and none at the end. -/
private theorem indices_iff_counts (w : List Photon) {p j k : ℕ} (hp : p ≤ w.length)
    (a : Fin (markedWord w (some p)).length → Fin 5) :
    a ∈ Reference.massOrders (markedWord w (some p)) p j k ↔
      lastZero a ∧ leftUnits (insertUnits (markedWord w (some p)) a) = j ∧
        rightUnits (insertUnits (markedWord w (some p)) a) = k := by
  have hleft : leftUnits (insertUnits (markedWord w (some p)) a) =
      ∑ i, if i.val < p then (a i).val else 0 := by
    have h : leftUnits (insertUnits (markedWord w (some p)) a) =
        ∑ i : Fin (markedWord w (some p)).length, if i.val <
            (w.take p).length then (a i).val else 0 :=
      insertUnits_leftUnits (w.take p) (w.drop p) a
    rw [h]
    exact Finset.sum_congr rfl (fun i _ => by rw [List.length_take_of_le hp])
  have hsum : (∑ i, if i.val < p then (a i).val else 0) +
      (∑ i, if p ≤ i.val then (a i).val else 0) = ∑ i, (a i).val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < p
    · simp [h, Nat.not_le_of_lt h]
    · simp [h, Nat.le_of_not_gt h]
  have hright : rightUnits (insertUnits (markedWord w (some p)) a) =
      ∑ i, if p ≤ i.val then (a i).val else 0 := by
    have ht := left_add_right (insertUnits (markedWord w (some p)) a)
    rw [hleft, insertUnits_unitMasses, ← hsum] at ht
    omega
  simp [Reference.massOrders, lastZero, hleft, hright]

/-- A cut between two points is a split into two words that are not empty. -/
private theorem cuts_iff_splits {A : Type*} (P : List A → Prop) (v : List A) :
    (∀ n, 0 < n → n < v.length → P (v.take n)) ↔
      ∀ l r : List A, v = l ++ r → l ≠ [] → r ≠ [] → P l := by
  constructor
  · rintro h l r rfl hl hr
    have hl' := List.length_pos_iff.mpr hl
    have hr' := List.length_pos_iff.mpr hr
    have he : (l ++ r).take l.length = l := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    rw [← he]
    exact h l.length hl' (by simp; omega)
  · intro h n hn hn'
    refine h (v.take n) (v.drop n) (List.take_append_drop n v).symm ?_ ?_
    · apply List.length_pos_iff.mp
      rwa [List.length_take_of_le hn'.le]
    · apply List.length_pos_iff.mp
      rw [List.length_drop]
      omega

/-- The first and the last point of the word are photon points. -/
private def photonEnds (v : PhotonWord) : Prop :=
  ∃ i j : Photon, v.head? = some (.photon i) ∧ v.getLast? = some (.photon j)

/-- At every cut between two points one of the photons is open. -/
private def openCuts (U : Finset Photon) (v : PhotonWord) : Prop :=
  ∀ n, 0 < n → n < v.length → ∃ i ∈ U, (v.take n).count (.photon i) = 1

/-- If every photon occurs twice and at every cut a photon is open, the first and the last point are
photon points. -/
private theorem photonEnds_of_openCuts {U : Finset Photon} {v : PhotonWord} (hU : U.Nonempty)
    (hc : ∀ i ∈ U, v.count (.photon i) = 2) (ho : openCuts U v) : photonEnds v := by
  obtain ⟨i, hi⟩ := hU
  have hlen : 2 ≤ v.length := hc i hi ▸ List.count_le_length
  have hv : v ≠ [] := by rintro rfl; simp at hlen
  have hstart : ∃ i : Photon, v.head? = some (.photon i) := by
    obtain ⟨j, _, hj⟩ := ho 1 (by omega) (by omega)
    have hm := List.count_pos_iff.mp (show 0 < (v.take 1).count (.photon j) by omega)
    cases v with
    | nil => simp at hm
    | cons x xs =>
      have he : Point.photon j = x := by simpa using hm
      exact ⟨j, by simp [he]⟩
  obtain ⟨j, hj, hj'⟩ := ho (v.length - 1) (by omega) (by omega)
  have he : (v.take (v.length - 1)).count (.photon j) +
      [v.getLast hv].count (.photon j) = 2 := by
    rw [← List.count_append, List.take_append_getLast]
    exact hc j hj
  have hm := List.count_pos_iff.mp (show 0 < [v.getLast hv].count (.photon j) by omega)
  have hlast : v.getLast hv = Point.photon j := (List.mem_singleton.mp hm).symm
  obtain ⟨k, hk⟩ := hstart
  exact ⟨k, j, hk, by rw [List.getLast?_eq_some_getLast hv, hlast]⟩

/-- A word with a photon point has photons. -/
private theorem photonWord_ne_nil {v : PhotonWord} {i : Photon} (hi : Point.photon i ∈ v) :
    photonWord v ≠ [] :=
  List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨.photon i, hi, rfl⟩)

/-- If the ends are photon points, a photon is open at every cut of the word exactly if this holds
for the list of its photons. -/
private theorem openCuts_iff_photonWord {U : Finset Photon} {v : PhotonWord} (he : photonEnds v) :
    openCuts U v ↔
      ∀ n, 0 < n → n < (photonWord v).length → ∃ i ∈ U, ((photonWord v).take n).count i = 1 := by
  unfold openCuts
  rw [cuts_iff_splits (fun a : PhotonWord => ∃ i ∈ U, a.count (.photon i) = 1) v,
    cuts_iff_splits (fun a : List Photon => ∃ i ∈ U, a.count i = 1) (photonWord v)]
  constructor
  · intro h l r hlr hl hr
    obtain ⟨a, b, hab, ha, hb⟩ := List.filterMap_eq_append_iff.mp hlr
    obtain ⟨i, hi, hci⟩ := h a b hab (by rintro rfl; exact hl ha.symm)
      (by rintro rfl; exact hr hb.symm)
    exact ⟨i, hi, (congrArg (List.count i) ha).symm.trans ((count_photonWord a i).trans hci)⟩
  · intro h l r hlr hl hr
    obtain ⟨i, j, hi, hj⟩ := he
    rw [hlr, List.head?_append_of_ne_nil _ hl] at hi
    rw [hlr, List.getLast?_append_of_ne_nil _ hr] at hj
    have hl' := photonWord_ne_nil (List.mem_of_head? hi)
    have hr' := photonWord_ne_nil (List.mem_of_getLast? hj)
    obtain ⟨k, hk, hck⟩ := h _ _ (by rw [hlr, photonWord_append]) hl' hr'
    exact ⟨k, hk, (count_photonWord l k).symm.trans hck⟩

/-- The number of the photon points before the external vertex. -/
private def externalPosition (v : PhotonWord) : ℕ := (photonWord (beforeVertex v)).length

/-- The photon points before the external vertex are the first ones of the list of the photons. -/
private theorem sidesAt_external (v : PhotonWord) (i : Photon) :
    sidesAt (photonWord v) (externalPosition v) i =
      if (beforeVertex v).count (.photon i) = 0 then Side.after
      else if (beforeVertex v).count (.photon i) = 1 then Side.crossing else Side.before := by
  have h := (List.takeWhile_prefix (l := v) (fun x => x ≠
      (Point.external : Point 4))).filterMap photonName
  have htake : photonWord (beforeVertex v) = (photonWord v).take (externalPosition v) :=
    List.prefix_iff_eq_take.mp h
  unfold sidesAt
  rw [← htake, count_photonWord]
  cases (beforeVertex v).count (.photon i) with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- A word in which each photon of `U` occurs twice has exactly the photons `U`. -/
private theorem word_counts {U : Finset Photon} {w : List Photon} :
    (∀ i, w.count i = if i ∈ U then 2 else 0) ↔
      w.toFinset = U ∧ ∀ i ∈ U, w.count i = 2 := by
  constructor
  · intro h
    refine ⟨Finset.ext fun i => ?_, fun i hi => by simpa [hi] using h i⟩
    rw [List.mem_toFinset, ← List.count_pos_iff, h]
    by_cases hi : i ∈ U <;> simp [hi]
  · rintro ⟨hs, hc⟩ i
    by_cases hi : i ∈ U
    · simp [hi, hc i hi]
    · have hn : i ∉ w := by rwa [← List.mem_toFinset, hs]
      simp [hi, List.count_eq_zero_of_not_mem hn]

/-- **The words from the beginning**: the photons are an irreducible word, and the external vertex
stands inside and gives the photons their sides. -/
private theorem isRestWord_iff (c : Sides) (κ : Bool) (U : Finset Photon) (v : PhotonWord) :
    IsRestWord c .after true ∅ true κ U v ↔
      IsIrreducibleWord U (photonWord v) ∧ photonEnds v ∧ v.count .external = 1 ∧
        v.count .transfer = (if κ then 1 else 0) ∧
        ∀ i ∈ U, c i = sidesAt (photonWord v) (externalPosition v) i := by
  constructor
  · rintro ⟨_, hU, hc, hp, hk, hcuts, hcolor, _⟩
    have hcounts : ∀ i, (photonWord v).count i = if i ∈ U then 2 else 0 := by
      intro i
      simpa [count_photonWord] using hc i
    have ho : openCuts U v := by
      intro n hn hnv
      simpa [openAfter, Finset.Nonempty] using hcuts n hnv (fun _ => hn)
    have he := photonEnds_of_openCuts (hU rfl) (fun i hi => by simpa [hi] using hc i) ho
    obtain ⟨hs, hcounts'⟩ := word_counts.mp hcounts
    refine ⟨⟨hU rfl, hs, hcounts', (openCuts_iff_photonWord he).mp ho⟩,
      he, hp, hk, fun i hi => ?_⟩
    simpa [sidesAt_external] using hcolor i hi
  · rintro ⟨hw, he, hp, hk, hcolor⟩
    have hcounts := word_counts.mpr ⟨hw.2.1, hw.2.2.1⟩
    have ho := (openCuts_iff_photonWord he).mpr hw.2.2.2
    refine ⟨by simp, fun _ => hw.1, fun i => ?_, hp, hk, ?_, ?_, by simp⟩
    · simpa [count_photonWord] using hcounts i
    · intro n hn hn'
      simpa [openAfter, Finset.Nonempty] using ho n (hn' rfl) hn
    · intro i hi
      simpa [sidesAt_external] using hcolor i hi

/-- An irreducible word has two points for each photon. -/
private theorem irreducible_length {U : Finset Photon} {w : List Photon}
    (h : IsIrreducibleWord U w) :
    w.length = 2 * U.card := by
  have hc := word_counts.mpr ⟨h.2.1, h.2.2.1⟩
  have hp : w.Perm (U.toList ++ U.toList) := by
    apply List.perm_iff_count.mpr
    intro i
    by_cases hi : i ∈ U
    · have hu := List.count_eq_one_of_mem U.nodup_toList (Finset.mem_toList.mpr hi)
      simp [hc i, hi, List.count_append, hu]
    · have hu : i ∉ U.toList := by simpa using hi
      simp [hc i, hi, List.count_append, List.count_eq_zero_of_not_mem hu]
  simpa [two_mul] using hp.length_eq

/-- The other points of a word are unit points, external vertices and transfer points. -/
private theorem length_photonWord (v : PhotonWord) :
    v.length = (photonWord v).length + v.count .unit + v.count .external + v.count .transfer := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    unfold photonWord at ih
    cases x <;> simp [photonWord, photonName, List.filterMap_cons] <;> omega

/-- A set of photons has at most four elements. -/
private theorem card_le_four (U : Finset Photon) : U.card ≤ 4 := by
  simpa using Finset.card_le_univ U

/-- With at most four units a word from the beginning has at most 14 points. -/
private theorem isRestWord_length {c : Sides} {κ : Bool} {U : Finset Photon} {v : PhotonWord}
    (hv : IsRestWord c .after true ∅ true κ U v) (hu : v.count .unit ≤ 4) : v.length ≤ 14 := by
  obtain ⟨hw, _, hp, hk, _⟩ := (isRestWord_iff c κ U v).mp hv
  have h := length_photonWord v
  rw [irreducible_length hw, hp, hk] at h
  have hc := card_le_four U
  cases κ <;> simp at h <;> omega

/-- A point that occurs once splits the word. -/
private theorem split_single {v : PhotonWord} {x : Point 4} (h : v.count x = 1) :
    ∃ l r : PhotonWord, v = l ++ x :: r ∧ x ∉ l ∧ x ∉ r := by
  have hm := List.count_pos_iff.mp (show 0 < v.count x by omega)
  obtain ⟨l, r, rfl, hl⟩ := List.eq_append_cons_of_mem hm
  refine ⟨l, r, rfl, hl, List.count_eq_zero.mp ?_⟩
  simp [List.count_append, List.count_eq_zero_of_not_mem hl] at h
  omega

/-- If the ends are photon points, a photon point stands on both sides of any other point. -/
private theorem split_photonEnds {l r : PhotonWord} {x : Point 4} (hx : photonName x = none)
    (h : photonEnds (l ++ x :: r)) :
    ∃ i j : Photon, l.head? = some (.photon i) ∧ r.getLast? = some (.photon j) := by
  obtain ⟨i, j, hi, hj⟩ := h
  have hl : l ≠ [] := by
    rintro rfl
    have he : x = .photon i := by simpa using hi
    simp [he, photonName] at hx
  have hr : r ≠ [] := by
    rintro rfl
    have he : x = .photon j := by simpa using hj
    simp [he, photonName] at hx
  rw [List.head?_append_of_ne_nil _ hl] at hi
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_cons_of_ne_nil hr] at hj
  exact ⟨i, j, hi, hj⟩

/-- The word of the photons with the external vertex in one place. -/
private theorem map_point_markedWord (w : List Photon) (p : ℕ) :
    (markedWord w (some p)).map Point.ofMark =
      (w.take p).map Point.photon ++ .external :: (w.drop p).map Point.photon := by
  simp [markedWord, List.map_map, Function.comp_def, Point.ofMark, List.append_assoc,
      -List.map_take, -List.map_drop]

/-- The photons of the word of the photon points of a list are the list. -/
@[simp]
private theorem photonWord_map_photon (w : List Photon) : photonWord (w.map Point.photon) = w := by
  simp [photonWord, photonName, List.filterMap_map, Function.comp_def]

/-- Photon points are not external vertices. -/
@[simp]
private theorem external_not_mem_map_photon (w : List Photon) :
    Point.external ∉ w.map Point.photon := by
  simp [List.mem_map]

/-- The word with its units determines the list of the photons and the place of the external vertex.
-/
private theorem read_insertUnits_markedWord (w : List Photon) {p : ℕ} (hp : p ≤ w.length)
    (a : Fin (markedWord w (some p)).length → Fin 5) :
    let v := insertUnits (markedWord w (some p)) a
    photonWord v = w ∧ externalPosition v = p ∧ v.count .external = 1 ∧ v.count .transfer = 0 := by
  let v := insertUnits (markedWord w (some p)) a
  have he : erasePoint .unit v =
      (w.take p).map Point.photon ++ .external :: (w.drop p).map Point.photon :=
    (withoutUnit_insertUnits _ a).trans (map_point_markedWord w p)
  have hbefore : beforeVertex (erasePoint .unit v) = (w.take p).map Point.photon := by
    rw [he]
    exact beforeVertex_append_external _ _ (external_not_mem_map_photon _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← photonWord_erasePoint v (x := .unit) rfl, he, photonWord_append]
    change photonWord ((w.take p).map Point.photon) ++ photonWord ((w.drop p).map Point.photon) = w
    simp only [photonWord_map_photon, List.take_append_drop]
  · unfold externalPosition
    rw [← photonWord_erasePoint (beforeVertex v) (x := .unit) rfl,
      ← beforeVertex_erasePoint v (by simp : Point.unit ≠ Point.external), hbefore,
      photonWord_map_photon, List.length_take_of_le hp]
  · rw [← count_erasePoint v (by simp : Point.external ≠ Point.unit), he]
    simp [List.count_append, List.count_eq_zero_of_not_mem (external_not_mem_map_photon _),
      -List.map_take, -List.map_drop]
  · rw [← count_erasePoint v (by simp : Point.transfer ≠ Point.unit), he]
    have hn (w : List Photon) : (w.map (Point.photon : Photon → Point 4)).count .transfer = 0 := by
      apply List.count_eq_zero_of_not_mem
      simp [List.mem_map]
    simp [List.count_append, hn, -List.map_take, -List.map_drop]

/-- If the external vertex stands inside, the first and the last point of the word with its units
are photon points. -/
private theorem insertUnits_markedWord_ends (w : List Photon) {p : ℕ} (hp : IsPosition w (some p))
    (a : Fin (markedWord w (some p)).length → Fin 5) (ha : lastZero a) :
    photonEnds (insertUnits (markedWord w (some p)) a) := by
  have hl : (w.take p).map (Point.photon : Photon → Point 4) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_map, List.length_take_of_le hp.2.le]
    exact hp.1
  have hr : (w.drop p).map (Point.photon : Photon → Point 4) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_map, List.length_drop]
    have := hp.2
    omega
  have hh : ∃ i : Photon, ((w.take p).map (Point.photon : Photon → Point 4)).head? =
      some (.photon i) := by
    have h : w.take p ≠ [] := by simpa using hl
    exact ⟨_, by rw [List.head?_map, List.head?_eq_some_head h]; rfl⟩
  have ht : ∃ j : Photon, ((w.drop p).map (Point.photon : Photon → Point 4)).getLast? =
      some (.photon j) := by
    have h : w.drop p ≠ [] := by simpa using hr
    exact ⟨_, by rw [List.getLast?_map, List.getLast?_eq_some_getLast h]; rfl⟩
  obtain ⟨i, hi⟩ := hh
  obtain ⟨j, hj⟩ := ht
  refine ⟨i, j, ?_, ?_⟩
  · rw [insertUnits_head, ← List.head?_map, map_point_markedWord, List.head?_append_of_ne_nil _ hl,
        hi]
  · rw [insertUnits_last, ite_eq_left ha, ← List.getLast?_map, map_point_markedWord,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hr, hj]

/-- A word with its units, without a unit at its end, is a word from the beginning. -/
private theorem isRestWord_insertUnits {c : Sides} {U : Finset Photon} {w : List Photon} {p : ℕ}
    (hw : IsIrreducibleWord U w) (hp : IsPosition w (some p)) (hc : ∀ i ∈ U, c i = sidesAt w p i)
    (a : Fin (markedWord w (some p)).length → Fin 5) (ha : lastZero a) :
    IsRestWord c .after true ∅ true false U (insertUnits (markedWord w (some p)) a) := by
  obtain ⟨hr, hpos, hexternal, htransfer⟩ := read_insertUnits_markedWord w hp.2.le a
  apply (isRestWord_iff _ _ _ _).mpr
  refine ⟨hr.symm ▸ hw, insertUnits_markedWord_ends _ hp a ha, hexternal, htransfer, ?_⟩
  simpa only [hr, hpos] using hc

/-- A word that has only photon and unit points is, without its units, the word of its photons. -/
private theorem erasePoint_unit_map {v : PhotonWord} (hp : Point.external ∉ v)
    (hk : Point.transfer ∉ v) :
    erasePoint .unit v = (photonWord v).map Point.photon := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    have ht := ih (fun h => hp (List.mem_cons_of_mem _ h)) (fun h => hk (List.mem_cons_of_mem _ h))
    cases x with
    | photon i => simp [erasePoint, photonWord, photonName] at ht ⊢; exact ht
    | unit => simpa [erasePoint, photonWord, photonName, List.filterMap_cons] using ht
    | external => exact (hp (by simp)).elim
    | transfer => exact (hk (by simp)).elim

/-- **Every word from the beginning without transfer point** is an irreducible word of photons with
the external vertex in one place and with inserted units. -/
private theorem decode_insertUnits (v : PhotonWord) (he : photonEnds v) (hp : v.count .external = 1)
    (hk : v.count .transfer = 0) (hu : v.count .unit ≤ 4) :
    let w := photonWord v
    let p := externalPosition v
    IsPosition w (some p) ∧ ∃ a : Fin (markedWord w (some p)).length → Fin 5,
      lastZero a ∧ insertUnits (markedWord w (some p)) a = v := by
  obtain ⟨l, r, rfl, hl, hr⟩ := split_single hp
  obtain ⟨i, j, hi, hj⟩ := split_photonEnds rfl he
  have hnk := List.count_eq_zero.mp hk
  have hkl : Point.transfer ∉ l := fun h => hnk (List.mem_append_left _ h)
  have hkr : Point.transfer ∉ r := fun h => hnk (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  let v : PhotonWord := l ++ .external :: r
  have hw : photonWord v = photonWord l ++ photonWord r := by
    rw [photonWord_append]
    rfl
  have hpos : externalPosition v = (photonWord l).length := by
    unfold externalPosition v
    rw [beforeVertex_append_external _ _ hl]
  have hln := List.length_pos_iff.mpr (photonWord_ne_nil (List.mem_of_head? hi))
  have hrn := List.length_pos_iff.mpr (photonWord_ne_nil (List.mem_of_getLast? hj))
  refine ⟨?_, ?_⟩
  · change 0 < externalPosition v ∧ externalPosition v < (photonWord v).length
    rw [hw, hpos, List.length_append]
    omega
  · have hcore : erasePoint .unit v =
        (markedWord (photonWord v) (some (externalPosition v))).map Point.ofMark := by
      rw [map_point_markedWord, hw, hpos, List.take_append_of_le_length le_rfl, List.take_length,
          List.drop_left]
      change (l ++ .external :: r).filter (· != .unit) = _
      rw [List.filter_append, List.filter_cons_of_pos (p := fun x : Point 4 => x != .unit)
          (by simp)]
      change erasePoint .unit l ++ .external :: erasePoint .unit r = _
      rw [erasePoint_unit_map hl hkl, erasePoint_unit_map hr hkr]
    have hvh : v.head? ≠ some .unit := by
      have hn : l ≠ [] := List.ne_nil_of_mem (List.mem_of_head? hi)
      dsimp only [v]
      rw [List.head?_append_of_ne_nil _ hn, hi]
      simp
    obtain ⟨a, ha⟩ := exists_insertUnits _ v hcore hvh hu
    refine ⟨a, ?_, ha⟩
    obtain ⟨_, k, _, hvk⟩ := he
    by_contra h
    have hl' := insertUnits_last _ a
    rw [ite_eq_right h, ha, hvk] at hl'
    cases hl'

/-- A point inserted at a place splits the word there. -/
private theorem insertIdx_split {A : Type*} (v : List A) (x : A) {n : ℕ}
    (hn : n ≤ v.length) : v.insertIdx n x = v.take n ++ x :: v.drop n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => simp at hn
    | cons y ys =>
      have h : n ≤ ys.length := by simpa using hn
      simpa using congrArg (List.cons y) (ih ys h)

/-- Without the only point `x` the two parts stand together. -/
private theorem erasePoint_split {x : Point 4} (l r : PhotonWord) (hl : x ∉ l) (hr : x ∉ r) :
    erasePoint x (l ++ x :: r) = l ++ r := by
  have h (v : PhotonWord) (hv : x ∉ v) : erasePoint x v = v := by
    apply List.filter_eq_self.mpr
    intro y hy
    have hn : y ≠ x := by rintro rfl; exact hv hy
    simpa using hn
  unfold erasePoint
  rw [List.filter_append, List.filter_cons_of_neg (p := (· != x)) (by simp)]
  exact congrArg₂ List.append (h l hl) (h r hr)

/-- A transfer point inside a word changes only the condition for the transfer point. -/
private theorem isRestWord_transfer_split (c : Sides) (U : Finset Photon) {l r : PhotonWord}
    (hl : l ≠ []) (hr : r ≠ []) (hkl : Point.transfer ∉ l) (hkr : Point.transfer ∉ r) :
    IsRestWord c .after true ∅ true true U (l ++ .transfer :: r) ↔
        IsRestWord c .after true ∅ true false U (l ++ r) := by
  have he := erasePoint_split l r hkl hkr
  have hw : photonWord (l ++ .transfer :: r) = photonWord (l ++ r) := by
    rw [← he, photonWord_erasePoint _ rfl]
  have hpos : externalPosition (l ++ .transfer :: r) = externalPosition (l ++ r) := by
    unfold externalPosition
    rw [← he, beforeVertex_erasePoint _ (by simp : Point.transfer ≠ Point.external),
        photonWord_erasePoint _ rfl]
  have hp : (l ++ .transfer :: r).count .external = (l ++ r).count .external := by
    rw [← he, count_erasePoint _ (by simp : Point.external ≠ Point.transfer)]
  have hk : (l ++ .transfer :: r).count .transfer = 1 := by
    simp [List.count_append, List.count_eq_zero_of_not_mem hkl, List.count_eq_zero_of_not_mem hkr]
  have hk' : (l ++ r).count .transfer = 0 := List.count_eq_zero_of_not_mem (by simp [hkl, hkr])
  have hends : photonEnds (l ++ .transfer :: r) ↔ photonEnds (l ++ r) := by
    simp only [photonEnds, List.head?_append_of_ne_nil _ hl,
      List.getLast?_append_of_ne_nil _ hr,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hr]
  simp only [isRestWord_iff, hends, hw, hpos, hp, hk, hk', ite_true, Bool.false_eq_true,
    ite_false, true_and]

/-- The transfer point stands before the external vertex exactly if no external vertex stands before
the transfer point. -/
private theorem transfer_mem_beforeVertex_split {l r : PhotonWord} (hl : Point.transfer ∉ l) :
    Point.transfer ∈ beforeVertex (l ++ .transfer :: r) ↔ Point.external ∉ l := by
  induction l with
  | nil => simp [beforeVertex]
  | cons x l ih =>
    have hxl : Point.transfer ≠ x := fun he => hl (he.symm ▸ List.mem_cons_self)
    have hh := ih (fun h => hl (List.mem_cons_of_mem _ h))
    by_cases hx : x = .external
    · subst x
      simp [beforeVertex]
    · change Point.transfer ∈ (x :: (l ++ .transfer :: r)).takeWhile (fun y => y ≠ Point.external) ↔
          _
      rw [List.takeWhile_cons_of_pos (p := fun y : Point 4 => y ≠ .external) (decide_eq_true hx),
        List.mem_cons, or_iff_right hxl]
      simpa only [beforeVertex, List.mem_cons, Ne.symm hx, false_or] using hh

/-- The factor of the transfer point in line `e`: `-1/2` before the external vertex, `1/2` behind
it. -/
private def signInLine (v : PhotonWord) (e : ℕ) : ℂ :=
  if Point.external ∈ v.take (e + 1) then 1 / 2 else -1 / 2

/-- The word with the transfer point in line `e`: the word without this point, its place, the
condition for the word, and the factor. -/
private theorem transfer_geometry (c : Sides) (U : Finset Photon) {v : PhotonWord} {e : ℕ}
    (he : e < lineCount v) (hv : Point.transfer ∉ v) :
    let z := v.insertIdx (e + 1) .transfer
    erasePoint .transfer z = v ∧ z.idxOf .transfer = e + 1 ∧
      (IsRestWord c .after true ∅ true true U z ↔ IsRestWord c .after true ∅ true false U v) ∧
      transferSign true z = signInLine v e := by
  let l := v.take (e + 1)
  let r := v.drop (e + 1)
  have hn : e + 1 < v.length := by unfold lineCount at he; omega
  have hlr : l ++ r = v := List.take_append_drop _ _
  have hlen : l.length = e + 1 := List.length_take_of_le hn.le
  have hl : l ≠ [] := List.length_pos_iff.mp (by omega)
  have hr : r ≠ [] := List.length_pos_iff.mp (by dsimp [r]; rw [List.length_drop]; omega)
  have hkl : Point.transfer ∉ l := fun h => hv (List.mem_of_mem_take h)
  have hkr : Point.transfer ∉ r := fun h => hv (List.mem_of_mem_drop h)
  rw [insertIdx_split v .transfer hn.le]
  refine ⟨(erasePoint_split l r hkl hkr).trans hlr, ?_, ?_, ?_⟩
  · rw [List.idxOf_append_of_notMem hkl, List.idxOf_cons_self, hlen, Nat.add_zero]
  · exact (isRestWord_transfer_split c U hl hr hkl hkr).trans (hlr ▸ Iff.rfl)
  · change transferSign true (l ++ .transfer :: r) =
      if Point.external ∈ l then 1 / 2 else -1 / 2
    unfold transferSign
    rw [ite_eq_left (List.mem_append_cons_self (xs := l) (ys := r))]
    simp only [true_and, transfer_mem_beforeVertex_split (r := r) hkl]
    by_cases h : Point.external ∈ l <;> simp [h]

/-- The transfer point does not change the numbers of the units on the two sides. -/
private theorem unitMasses_erase_transfer (m : Side → Series) (v : PhotonWord) :
    unitMasses m .after true (erasePoint .transfer v) = unitMasses m .after true v := by
  unfold unitMasses
  rw [beforeVertex_erasePoint _ (by simp : Point.transfer ≠ Point.external),
    count_erasePoint _ (by simp : Point.unit ≠ Point.transfer),
    count_erasePoint _ (by simp : Point.unit ≠ Point.transfer)]

/-- The words of `B` that are words from the beginning with the external vertex and the photons `U`;
`κ` tells if they have the transfer point. -/
private def readings (B : Finset PhotonWord) (c : Sides) (U : Finset Photon) (κ : Bool) :
    Finset PhotonWord :=
  B.filter (IsRestWord c .after true ∅ true κ U)

/-- Those words that have not more units than `Q` has photons. -/
private def supportedReadings (B : Finset PhotonWord) (c : Sides) (U : Finset Photon) (κ : Bool)
    (Q : Finset Photon) : Finset PhotonWord :=
  (readings B c U κ).filter fun v => v.count .unit ≤ Q.card

/-- If `B` contains all words with at most 14 points, these are all words from the beginning that
have not more units than `Q` has photons. -/
private theorem mem_supportedReadings {B : Finset PhotonWord} {c : Sides} {U Q : Finset Photon}
    {κ : Bool} {v : PhotonWord} (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) :
    v ∈ supportedReadings B c U κ Q ↔ IsRestWord c .after true ∅ true κ U v ∧
        v.count .unit ≤ Q.card := by
  simp only [supportedReadings, readings, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hv⟩, hq⟩
    exact ⟨hv, hq⟩
  · rintro ⟨hv, hq⟩
    exact ⟨⟨hB v (isRestWord_length hv (hq.trans (card_le_four Q))), hv⟩, hq⟩

/-- The irreducible words with the photons `U`, as lists. -/
private def wordLists (U : Finset Photon) :
    Finset (List Photon) := (irreducibleWords U).image List.ofFn

/-- The members of this set. -/
private theorem mem_wordLists {U : Finset Photon} {w : List Photon} :
    w ∈ wordLists U ↔ IsIrreducibleWord U w := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hf).2
  · intro h
    let f (i : Fin (2 * U.card)) := w.get (Fin.cast (irreducible_length h).symm i)
    have hf : List.ofFn f = w :=
      (List.ofFn_congr (irreducible_length h) w.get).symm.trans (List.ofFn_get w)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hf⟩
    exact hf.symm ▸ h

/-- The irreducible words with a place inside for the external vertex that gives the photons their
sides. -/
private def markedWords (c : Sides) (U : Finset Photon) : Finset (List Photon × ℕ) :=
  (wordLists U ×ˢ Finset.Ico 1 (2 * U.card)).filter fun z => ∀ i ∈ U, c i = sidesAt z.1 z.2 i

/-- The members of this set. -/
private theorem mem_markedWords {c : Sides} {U : Finset Photon} {w : List Photon} {p : ℕ} :
    (w, p) ∈ markedWords c U ↔
      IsIrreducibleWord U w ∧ IsPosition w (some p) ∧ ∀ i ∈ U, c i = sidesAt w p i := by
  simp only [markedWords, Finset.mem_filter, Finset.mem_product, mem_wordLists, Finset.mem_Ico,
      IsPosition]
  constructor
  · rintro ⟨⟨hw, hp, hp'⟩, hc⟩
    exact ⟨hw, ⟨hp, (irreducible_length hw).symm ▸ hp'⟩, hc⟩
  · rintro ⟨hw, ⟨hp, hp'⟩, hc⟩
    exact ⟨⟨hw, hp, irreducible_length hw ▸ hp'⟩, hc⟩

/-- Numbers of units behind the points of a word with the external vertex. -/
private abbrev UnitNumbers (z : List Photon × ℕ) := Fin (markedWord z.1 (some z.2)).length → Fin 5

/-- The word with these units. -/
private def insertNumbers (z : Sigma UnitNumbers) : PhotonWord :=
  insertUnits (markedWord z.1.1 (some z.1.2)) z.2

/-- The sum of `F` over the words with `j` units before the external vertex and `k` behind it. -/
private def vertexSum (c : Sides) (U : Finset Photon) (j k : ℕ) (F : PhotonWord → ℂ) : ℂ :=
  ∑ z ∈ markedWords c U, ∑ a ∈ Reference.massOrders (markedWord z.1 (some z.2)) z.2 j k,
    F (insertUnits (markedWord z.1 (some z.2)) a)

/-- The sum over the numbers of the units is a sum over the words of points with `j` and `k` units.
-/
private theorem sum_unitNumbers_eq {B : Finset PhotonWord}
    (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) (c : Sides) (U Q : Finset Photon) (j k : ℕ)
    (hcount : j + k ≤ Q.card) (F : PhotonWord → ℂ) :
    vertexSum c U j k F =
      ∑ v ∈ (supportedReadings B c U false Q).filter
        (fun v => (leftUnits v, rightUnits v) = (j, k)), F v := by
  unfold vertexSum
  rw [Finset.sum_sigma' (σ := UnitNumbers)]
  refine Finset.sum_nbij insertNumbers ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨w, p⟩, a⟩ hz
    obtain ⟨hm, hi⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw, hp, hc⟩ := mem_markedWords.mp hm
    obtain ⟨ha, hl, hr⟩ := (indices_iff_counts w hp.2.le a).mp hi
    refine Finset.mem_filter.mpr ⟨(mem_supportedReadings hB).mpr
        ⟨isRestWord_insertUnits hw hp hc a ha, ?_⟩,
        Prod.ext hl hr⟩
    simpa only [insertNumbers, ← left_add_right (insertUnits (markedWord w (some p)) a), hl,
        hr] using hcount
  · rintro ⟨⟨w, p⟩, a⟩ hz ⟨⟨w', p'⟩, a'⟩ hz' he
    have hp := (mem_markedWords.mp (Finset.mem_sigma.mp hz).1).2.1
    have hp' := (mem_markedWords.mp (Finset.mem_sigma.mp hz').1).2.1
    obtain ⟨hw, hpos, _⟩ := read_insertUnits_markedWord w hp.2.le a
    obtain ⟨hw', hpos', _⟩ := read_insertUnits_markedWord w' hp'.2.le a'
    have hew : w = w' := hw.symm.trans ((congrArg photonWord he).trans hw')
    have hep : p = p' := hpos.symm.trans ((congrArg externalPosition he).trans hpos')
    subst w'
    subst p'
    have hea : a = a' := insertUnits_injective _ he
    subst a'
    rfl
  · intro v hv
    obtain ⟨hsv, hcounts⟩ := Finset.mem_filter.mp hv
    obtain ⟨ht, hq⟩ := (mem_supportedReadings hB).mp hsv
    obtain ⟨hw, he, hp, hk, hc⟩ := (isRestWord_iff c false U v).mp ht
    obtain ⟨hpos, a, ha, hs⟩ := decode_insertUnits v he hp hk (hq.trans (card_le_four Q))
    refine ⟨⟨(photonWord v, externalPosition v), a⟩, Finset.mem_sigma.mpr ⟨
      mem_markedWords.mpr ⟨hw, hpos, hc⟩, ?_⟩, hs⟩
    apply (indices_iff_counts _ hpos.2.le _).mpr
    rw [hs]
    exact ⟨ha, Prod.ext_iff.mp hcounts⟩

/-- The sum of the vertex words is this sum over words of points. -/
private theorem bareVertex_eq_vertexSum (D : BlockNumbers) (S : Finset Photon) (V : SlowValues)
    (mag : Bool) (d : ℝ) (t : Times) (c : Sides) (U : Finset Photon) (j k : ℕ) :
    bareVertex (reducedValues D S V) mag d t c j k U =
        vertexSum c U j k (reducedVertexWord D S V mag) := by
  unfold vertexSum markedWords
  rw [Finset.sum_filter, Finset.sum_product]
  unfold bareVertex wordLists
  rw [Finset.sum_image]
  · rfl
  · intro _ _ _ _ h
    exact List.ofFn_injective h

/-- The coefficient of `m₁ ^ j * m₂ ^ k` for the photons `Q`. -/
private def massWeight (m : Side → Series) (Q : Finset Photon) (j k : ℕ) : ℂ :=
  Series.mul (Series.pow (m .before) j) (Series.pow (m .after) k) Q

/-- The power `n` of a series without constant term has no term with fewer than `n` photons. -/
private theorem pow_eq_zero_of_card_lt {a : Series} (ha : a ∅ = 0)
    (n : ℕ) (Q : Finset Photon) (hq : Q.card < n) : Series.pow a n Q = 0 := by
  induction n generalizing Q with
  | zero => omega
  | succ n ih =>
    rw [Series.pow, Series.mul]
    apply Finset.sum_eq_zero
    intro A hA
    by_cases h : A = ∅
    · simp [h, ha]
    · have hp : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      have hsub := Finset.mem_powerset.mp hA
      have hc := Finset.card_le_card hsub
      have hd := Finset.card_sdiff_of_subset hsub
      rw [ih (Q \ A) (by omega), mul_zero]

/-- The product of two powers has no term with fewer photons than the sum of the exponents. -/
private theorem massWeight_zero (m : Side → Series) (hm : ∀ a, m a ∅ = 0) {Q : Finset Photon}
    {j k : ℕ} (hq : Q.card < j + k) : massWeight m Q j k = 0 := by
  unfold massWeight Series.mul
  apply Finset.sum_eq_zero
  intro A hA
  by_cases hj : A.card < j
  · rw [pow_eq_zero_of_card_lt (hm .before) j A hj, zero_mul]
  · have hsub := Finset.mem_powerset.mp hA
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_sdiff_of_subset hsub
    rw [pow_eq_zero_of_card_lt (hm .after) k (Q \ A) (by omega), mul_zero]

/-- The mass shifts of the units of a word depend only on the numbers of the units on the two sides.
-/
private theorem unitMasses_eq_weight (m : Side → Series) (Q : Finset Photon) (v : PhotonWord) :
    unitMasses m .after true v Q = massWeight m Q (leftUnits v) (rightUnits v) := rfl

/-- Words with more units than photons in `Q` do not contribute. -/
private theorem sum_supported {B : Finset PhotonWord} (m : Side → Series) (hm : ∀ a, m a ∅ = 0)
    (c : Sides) (U Q : Finset Photon) (κ : Bool) (F : PhotonWord → ℂ) :
    (∑ v ∈ supportedReadings B c U κ Q, F v * unitMasses m .after true v Q) =
      ∑ v ∈ readings B c U κ, F v * unitMasses m .after true v Q := by
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun v hv hn => ?_)
  have h : Q.card < v.count .unit := Nat.lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hv, h⟩))
  have hm0 : massWeight m Q (leftUnits v) (rightUnits v) = 0 :=
    massWeight_zero m hm (by rwa [left_add_right])
  rw [unitMasses_eq_weight, hm0, mul_zero]

/-- The sum over the orders of the mass gives each word the mass shifts of its units. -/
private theorem sum_vertex_unitMasses {B : Finset PhotonWord}
    (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) (m : Side → Series) (hm : ∀ a, m a ∅ = 0)
    (c : Sides) (U Q : Finset Photon) (F : PhotonWord → ℂ) :
    (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      vertexSum c U j k F * massWeight m Q j k) =
      ∑ v ∈ supportedReadings B c U false Q, F v * unitMasses m .after true v Q := by
  have hf (v : PhotonWord) (hv : v ∈ supportedReadings B c U false Q) :
      (leftUnits v, rightUnits v) ∈ Finset.range 5 ×ˢ Finset.range 5 := by
    have ht := ((mem_supportedReadings hB).mp hv).2.trans (card_le_four Q)
    have hc := left_add_right v
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun v => F v * unitMasses m .after true v Q),
      Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : j + k ≤ Q.card
  · rw [sum_unitNumbers_eq hB c U Q j k h F, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hl, hr⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hv).2
    change leftUnits v = j at hl
    change rightUnits v = k at hr
    rw [unitMasses_eq_weight, hl, hr]
  · rw [massWeight_zero m hm (Nat.lt_of_not_ge h), mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨hmv, hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨hl, hr⟩ := Prod.ext_iff.mp hp
    change leftUnits v = j at hl
    change rightUnits v = k at hr
    have hq := ((mem_supportedReadings hB).mp hmv).2
    have ht := left_add_right v
    omega

/-- Without the transfer point the factor `transferSign` is `1`. -/
private theorem sum_without_transfer {B : Finset PhotonWord}
    (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) (m : Side → Series) (hm : ∀ a, m a ∅ = 0)
    (c : Sides) (U Q : Finset Photon) (F : PhotonWord → ℂ) :
    (∑ v ∈ supportedReadings B c U false Q, F v * unitMasses m .after true v Q) =
      ∑ v ∈ readings B c U false, transferSign true v * F v * unitMasses m .after true v Q := by
  rw [← sum_supported (B := B) m hm c U Q false (fun v => transferSign true v * F v)]
  apply Finset.sum_congr rfl
  intro v hv
  have ht := ((mem_supportedReadings hB).mp hv).1
  have hk : v.count .transfer = 0 := ((isRestWord_iff c false U v).mp ht).2.2.2.1
  simp [transferSign, List.count_eq_zero.mp hk]

/-- The sum over the words and the places of the transfer point is a sum over the words with the
transfer point. -/
private theorem sum_transfer {B : Finset PhotonWord} (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B)
    (m : Side → Series) (c : Sides) (U Q : Finset Photon) (F : PhotonWord → ℂ) :
    (∑ v ∈ supportedReadings B c U false Q, (∑ e ∈ Finset.range (lineCount v),
        signInLine v e * F (v.insertIdx (e + 1) .transfer)) * unitMasses m .after true v Q) =
      ∑ v ∈ supportedReadings B c U true Q, transferSign true v * F v *
          unitMasses m .after true v Q := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma' (σ := fun _ : PhotonWord => ℕ)]
  let ins (z : Σ _ : PhotonWord, ℕ) : PhotonWord := z.1.insertIdx (z.2 + 1) .transfer
  have hk (v : PhotonWord) (hv : v ∈ supportedReadings B c U false Q) : Point.transfer ∉ v :=
    List.count_eq_zero.mp ((isRestWord_iff c false U v).mp
        ((mem_supportedReadings hB).mp hv).1).2.2.2.1
  refine Finset.sum_nbij ins ?_ ?_ ?_ ?_
  · rintro ⟨v, e⟩ hz
    obtain ⟨hv, he⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hd, _, htl, _⟩ := transfer_geometry c U (Finset.mem_range.mp he) (hk v hv)
    obtain ⟨ht, hq⟩ := (mem_supportedReadings hB).mp hv
    refine (mem_supportedReadings hB).mpr ⟨htl.mpr ht, ?_⟩
    simpa only [ins, count_erasePoint _ (by simp : Point.unit ≠ Point.transfer)] using
      (congrArg (List.count Point.unit) hd).trans_le hq
  · rintro ⟨v, e⟩ hz ⟨w, f⟩ hz' h
    obtain ⟨hv, he⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw, hf⟩ := Finset.mem_sigma.mp hz'
    obtain ⟨hv', hi, _⟩ := transfer_geometry c U (Finset.mem_range.mp he) (hk v hv)
    obtain ⟨hw', hj, _⟩ := transfer_geometry c U (Finset.mem_range.mp hf) (hk w hw)
    have hwv : v = w := hv'.symm.trans ((congrArg (erasePoint .transfer) h).trans hw')
    have hef : e + 1 = f + 1 := hi.symm.trans
        ((congrArg (fun v : PhotonWord => v.idxOf .transfer) h).trans hj)
    have hef' : e = f := Nat.add_right_cancel hef
    subst w
    subst f
    rfl
  · intro z hz
    obtain ⟨ht, hq⟩ := (mem_supportedReadings hB).mp hz
    obtain ⟨_, hends, _, htransfer, _⟩ := (isRestWord_iff c true U z).mp ht
    obtain ⟨l, r, rfl, hl, hr⟩ := split_single htransfer
    obtain ⟨i, j, hi, hj⟩ := split_photonEnds rfl hends
    have hll := List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_of_head? hi))
    have hrr := List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_of_getLast? hj))
    let v := l ++ r
    let e := l.length - 1
    have hlen : e + 1 = l.length := by dsimp [e]; omega
    have he : e < lineCount v := by simp only [lineCount, v, List.length_append]; omega
    have hins : ins ⟨v, e⟩ = l ++ .transfer :: r := by
      change (l ++ r).insertIdx (e + 1) .transfer = _
      rw [hlen, insertIdx_split _ _ (by simp), List.take_append_of_le_length le_rfl,
        List.take_length, List.drop_left]
    have ht' := (isRestWord_transfer_split c U (List.length_pos_iff.mp hll)
        (List.length_pos_iff.mp hrr) hl hr).mp ht
    have hq' : v.count .unit ≤ Q.card := by
      change (l ++ r).count .unit ≤ Q.card
      rw [← erasePoint_split l r hl hr, count_erasePoint _ (by simp : Point.unit ≠ Point.transfer)]
      exact hq
    exact ⟨⟨v, e⟩, Finset.mem_sigma.mpr ⟨(mem_supportedReadings hB).mpr ⟨ht', hq'⟩,
        Finset.mem_range.mpr he⟩, hins⟩
  · rintro ⟨v, e⟩ hz
    obtain ⟨hv, he⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hd, _, _, hs⟩ := transfer_geometry c U (Finset.mem_range.mp he) (hk v hv)
    change signInLine v e * F (ins ⟨v, e⟩) * unitMasses m .after true v Q =
      transferSign true (ins ⟨v, e⟩) * F (ins ⟨v, e⟩) * unitMasses m .after true (ins ⟨v, e⟩) Q
    rw [show transferSign true (ins ⟨v, e⟩) = signInLine v e from hs,
      ← unitMasses_erase_transfer m (ins ⟨v, e⟩),
      show erasePoint .transfer (ins ⟨v, e⟩) = v from hd]

/-- The values of the vertex words are sums over the words from the beginning, for the charge and
for the magnetic moment. -/
private theorem sum_reducedVertexWord {B : Finset PhotonWord}
    (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) (D : BlockNumbers) (S : Finset Photon)
    (V : SlowValues) (mag : Bool) (m : Side → Series) (hm : ∀ a, m a ∅ = 0) (c : Sides)
    (U Q : Finset Photon) :
    (∑ v ∈ supportedReadings B c U false Q, reducedVertexWord D S V mag v *
      unitMasses m .after true v Q) =
      if mag then
        (∑ v ∈ readings B c U false, transferSign true v *
          contractBlocks D S V.rest (blocksFrom S [] [] v) *
          unitMasses m .after true v Q) +
        (∑ v ∈ readings B c U true, transferSign true v *
          contractBlocks D S V.transfer (blocksFrom S [] [] v) *
          unitMasses m .after true v Q)
      else
        ∑ v ∈ readings B c U false, transferSign true v *
            contractBlocks D S V.charge (blocksFrom S [] [] v) *
          unitMasses m .after true v Q := by
  cases mag with
  | false =>
    exact sum_without_transfer hB m hm c U Q
        (fun v => contractBlocks D S V.charge (blocksFrom S [] [] v))
  | true =>
    let rest (v : PhotonWord) := contractBlocks D S V.rest (blocksFrom S [] [] v)
    let transferValue (v : PhotonWord) := contractBlocks D S V.transfer (blocksFrom S [] [] v)
    change (∑ v ∈ supportedReadings B c U false Q,
        (rest v + ∑ e ∈ Finset.range (lineCount v),
        signInLine v e * transferValue (v.insertIdx (e + 1) .transfer)) *
          unitMasses m .after true v Q) =
      (∑ v ∈ readings B c U false, transferSign true v * rest v * unitMasses m .after true v Q) +
      (∑ v ∈ readings B c U true, transferSign true v * transferValue v *
        unitMasses m .after true v Q)
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_without_transfer hB m hm c U Q rest, sum_transfer hB m c U Q transferValue,
      sum_supported (B := B) m hm c U Q true (fun v => transferSign true v * transferValue v)]

/-- The sum over the words of `B` that are words from the beginning, as a series in the photons. -/
private def sumReadings (B : Finset PhotonWord) (D : BlockNumbers) (S : Finset Photon) (c : Sides)
    (m : Side → Series) (κ : Bool) (F : PhotonWord → ℂ) : Series := fun T =>
  ∑ U ∈ T.powerset, ∑ v ∈ readings B c U κ,
    transferSign true v * contractBlocks D S F (blocksFrom S [] [] v) *
    unitMasses m .after true v (T \ U)

/-- The equation for any finite set `B` that contains all words with at most 14 points. -/
private theorem sum_bareVertex_eq_sumReadings (B : Finset PhotonWord)
    (hB : ∀ v : PhotonWord, v.length ≤ 14 → v ∈ B) (D : BlockNumbers) (S : Finset Photon)
    (V : SlowValues) (d : ℝ) (t : Times) (c : Sides) (m : Side → Series) (hm : ∀ a, m a ∅ = 0)
    (mag : Bool) :
    (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      Series.mul (bareVertex (reducedValues D S V) mag d t c j k)
      (Series.mul (Series.pow (m .before) j) (Series.pow (m .after) k))) =
      if mag then sumReadings B D S c m false V.rest + sumReadings B D S c m true V.transfer
      else sumReadings B D S c m false V.charge := by
  funext T
  simp only [Finset.sum_apply]
  change (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, ∑ U ∈ T.powerset,
      bareVertex (reducedValues D S V) mag d t c j k U * massWeight m (T \ U) j k) = _
  calc
    _ = ∑ U ∈ T.powerset, ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
        vertexSum c U j k (reducedVertexWord D S V mag) * massWeight m (T \ U) j k := by
      simp only [bareVertex_eq_vertexSum]
      trans (∑ j ∈ Finset.range 5, ∑ U ∈ T.powerset, ∑ k ∈ Finset.range 5,
        vertexSum c U j k (reducedVertexWord D S V mag) * massWeight m (T \ U) j k)
      · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      · exact Finset.sum_comm
    _ = _ := by
      simp_rw [sum_vertex_unitMasses hB m hm, sum_reducedVertexWord hB D S V mag m hm]
      cases mag <;> simp only [ite_true, Bool.false_eq_true, ite_false, sumReadings, Pi.add_apply,
        Finset.sum_add_distrib]

-- Use the enumeration through its membership theorem during final elaboration.
attribute [local irreducible] wordsUpTo

/-- **The vertex as a sum over words from the beginning.** The sum of the vertex words with their
mass insertions, times the powers of the mass shifts, is a sum over words of points in which every
unit point has the mass shift of its side. The magnetic moment has two parts, without and with the
transfer point. -/
theorem sum_bareVertex_eq_restSum (D : BlockNumbers) (S : Finset Photon) (V : SlowValues) (d : ℝ)
    (t : Times) (c : Sides) (m : Side → Series) (hm : ∀ k, m k ∅ = 0) (mag : Bool) :
    ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      Series.mul (bareVertex (reducedValues D S V) mag d t c j k)
      (Series.mul (Series.pow (m Side.before) j) (Series.pow (m Side.after) k)) =
    if mag then restSum D S c Side.after m true ∅ true false V.rest +
        restSum D S c Side.after m true ∅ true true V.transfer
    else restSum D S c Side.after m true ∅ true false V.charge := by
  exact sum_bareVertex_eq_sumReadings (wordsUpTo 14) (fun _ h => mem_wordsUpTo.mpr h) D S V d t c m
      hm mag

end

end QED.FourLoop.GroupV.Word

end
