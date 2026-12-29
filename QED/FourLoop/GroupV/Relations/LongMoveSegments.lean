/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastMoves
public import QED.FourLoop.GroupV.Relations.ChangeOfVariablesRows

/-!
# The segments of a move with many terms

A change of the momenta turns a label with numerators into a sum over monomials. The test `movT`
allows at most 1,000 of them, because the segments of one template are numbered and there is only
room for 63 numbers. Here the list of the monomials is cut into blocks of 1,240 terms, and the
numbers of the segments begin again in every block. A number need not occur only once: two terms of
a row with the same number have different labels.

`longSegments` computes the segments, and `longTemplate_of_tests` says that they are a readable
template with the coefficients of the change of the momenta.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

open MoveRowProof MoveTestProof

/-! ### Computation by the kernel -/

/-- The first `n` entries of a list, for the kernel. -/
noncomputable def firstEntries (l : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => List.nil) (fun x _ ih n =>
    Bool.rec (List.cons x (ih (Nat.sub n 1))) List.nil (Nat.beq n 0)) l

/-- The list without its first `n` entries, for the kernel. -/
noncomputable def laterEntries (l : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => List.nil) (fun x r ih n =>
    Bool.rec (ih (Nat.sub n 1)) (List.cons x r) (Nat.beq n 0)) l

/-- The segments of a block that does not contain the own label; their numbers begin with 1. -/
noncomputable def blockSegments (o : ℕ) (E : List ℕ) : List Sg :=
  List.rec List.nil (fun x r _ => segsT o r 1 1 (lane1 x 32) 1 0) E

/-- The segments of the next `n` blocks. -/
noncomputable def laterSegments (o n : ℕ) : List ℕ → List Sg :=
  Nat.rec (fun _ => List.nil) (fun _ ih E =>
    List.append (blockSegments o (firstEntries E 1240)) (ih (laterEntries E 1240))) n

/-- **The segments of a move with the terms `E`** in `n + 1` blocks: the own label with the
coefficient 1, and minus the images. -/
noncomputable def longSegments (o n : ℕ) (E : List ℕ) : List Sg :=
  List.append (segsT o (firstEntries E 1240) 1 0 (Nat.add 0x2020202020202020202020202020000 1) 0 1)
    (laterSegments o n (laterEntries E 1240))

/-! ### The segments are readable -/

private theorem firstEntries_eq (l : List ℕ) (n : ℕ) : firstEntries l n = l.take n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (x :: ·) (ih n)

private theorem laterEntries_eq (l : List ℕ) (n : ℕ) : laterEntries l n = l.drop n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

/-- What must hold for one numbered segment: the place numbers are below `2 ^ 11`, there are at most
20 lanes, and no lane is negative. -/
private def IsReadable (u : ℕ × List LnM) : Prop :=
  u.1 + u.2.length ≤ 2 ^ 11 ∧ u.2.length ≤ 20 ∧ ∀ x ∈ u.2.zipIdx, 0 ≤ laneBase (u.1 + x.2) x.1

/-- The segments `gs` with the numbers from `g` on. -/
private def numbered (g : ℕ) (gs : List (List LnM)) : List (ℕ × List LnM) :=
  (gs.zipIdx g).map fun u => (32 * u.2, u.1)

private theorem flatten_numbered (g : ℕ) (gs : List (List LnM)) :
    ((numbered g gs).map Prod.snd).flatten = gs.flatten := by
  rw [numbered, List.map_map]
  exact congrArg List.flatten (List.zipIdx_map_fst g gs)

private theorem numbered_isReadable {g : ℕ} {acc : List LnM} {l : List LnM} (h0 : 0 < acc.length)
    (h1 : acc.length ≤ 20) (h2 : g + (acc.length + l.length + 19) / 20 ≤ 63)
    (h : ∀ u ∈ (arrange acc l).zipIdx g, Ready u.2 u.1) :
    ∀ u ∈ numbered g (arrange acc l), IsReadable u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hn, hw⟩ := arrange_bounds acc l h0 h1
  have hm := List.mem_zipIdx hx
  have hl := (hw x.1 (hm.2.2 ▸ List.getElem_mem _)).1
  refine ⟨?_, hl, h x hx⟩
  change 32 * x.2 + x.1.length ≤ 2 ^ 11
  have := hm.2.1
  norm_num
  omega

/-- A list of segments in the format of the table with the lanes `l`. -/
private def Reads (st : ℕ) (S : List Sg) (l : List LnM) : Prop :=
  ∃ gs : List (ℕ × List LnM), S = (gs.map fun u => encM st u.1 u.2) ∧
    (gs.map Prod.snd).flatten = l ∧ ∀ u ∈ gs, IsReadable u

private theorem Reads.append {st : ℕ} {S S' : List Sg} {l l' : List LnM} (h : Reads st S l)
    (h' : Reads st S' l') : Reads st (S ++ S') (l ++ l') := by
  obtain ⟨gs, rfl, rfl, h1⟩ := h
  obtain ⟨gs', rfl, rfl, h1'⟩ := h'
  refine ⟨gs ++ gs', by rw [List.map_append], by rw [List.map_append, List.flatten_append], ?_⟩
  exact fun u hu => (List.mem_append.mp hu).elim (h1 u) (h1' u)

private theorem goodKeys_of_subset {P : ℕ → Prop} {l l' : List ℕ} (h : GoodKeys P l)
    (hl : l' ⊆ l) : GoodKeys P l' := fun x hx => h x (hl hx)

private theorem segCodes_eq (st g : ℕ) (gs : List (List LnM)) :
    segCodes (ones (192 * st) 32) g gs = (numbered g gs).map fun u => encM st u.1 u.2 := by
  rw [segCodes, numbered, List.map_map]
  rfl

variable {o st r : ℕ}

private theorem reads_block (ho : o = ones (192 * st) 32) (hr : r ≤ 6) {E : List ℕ}
    (hk : GoodKeys (SmallKey r) E) (hE : E.length ≤ 1240) :
    Reads st (blockSegments o E) (E.map imageLane) := by
  cases E with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x E =>
    have ⟨hx, htail⟩ := (goodKeys_cons ..).mp hk
    have h0 : Ready 1 [imageLane x] := by
      intro u hu
      rw [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hu
      subst hu
      exact imageLane_nonneg hr hx (show 0 < 32 * 1 + 0 by decide)
    obtain ⟨he, hh⟩ := segments_correct o E hr htail [imageLane x] 1 (by simp) h0
    have hV : (segValue 1 [imageLane x]).toNat = lane1 x 32 := by
      rw [lane1_encode hr hx]
      simp [segValue]
    have hI : segImages [imageLane x] = 1 := by simp [segImages]
    have hO : segOwn [imageLane x] = 0 := by simp [segOwn]
    rw [hV, hI, hO] at he
    refine ⟨numbered 1 (arrange [imageLane x] (E.map imageLane)), ?_, ?_, ?_⟩
    · rw [← segCodes_eq, ← ho]
      exact he
    · rw [flatten_numbered, arrange_flatten]
      rfl
    · refine numbered_isReadable (by simp) (by simp) ?_ hh
      simp only [List.length_cons, List.length_nil, List.length_map] at hE ⊢
      omega

private theorem reads_later (ho : o = ones (192 * st) 32) (hr : r ≤ 6) (n : ℕ) {E : List ℕ}
    (hk : GoodKeys (SmallKey r) E) (hE : E.length ≤ 1240 * n) :
    Reads st (laterSegments o n E) (E.map imageLane) := by
  induction n generalizing E with
  | zero =>
    obtain rfl : E = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
    change Reads st (blockSegments o (firstEntries E 1240) ++
      laterSegments o n (laterEntries E 1240)) _
    rw [firstEntries_eq, laterEntries_eq]
    conv in E.map imageLane => rw [← List.take_append_drop 1240 E, List.map_append]
    exact (reads_block ho hr (goodKeys_of_subset hk (List.take_subset ..))
        (List.length_take_le ..)).append
      (ih (goodKeys_of_subset hk (List.drop_subset ..)) (by rw [List.length_drop]; omega))

private theorem reads_long (ho : o = ones (192 * st) 32) (hr : r ≤ 6) (n : ℕ) {E : List ℕ}
    (hk : GoodKeys (SmallKey r) E) (hE : E.length ≤ 1240 * (n + 1)) :
    Reads st (longSegments o n E) (ownLane :: E.map imageLane) := by
  change Reads st (segsT o (firstEntries E 1240) 1 0 _ 0 1 ++
    laterSegments o n (laterEntries E 1240)) _
  rw [firstEntries_eq, laterEntries_eq]
  have h0 : Ready 0 [ownLane] := by
    intro u hu
    rw [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hu
    subst hu
    exact ownLane_nonneg
  obtain ⟨he, hh⟩ := segments_correct o (E.take 1240) hr
    (goodKeys_of_subset hk (List.take_subset ..)) [ownLane] 0 (by simp) h0
  have hV : (segValue 0 [ownLane]).toNat = Nat.add 0x2020202020202020202020202020000 1 := by
    rw [show segValue 0 [ownLane] = laneValue 0 ownLane by simp [segValue]]
    exact ownLane_value
  have hI : segImages [ownLane] = 0 := by simp [segImages, show ownLane.own = true from rfl]
  have hO : segOwn [ownLane] = 1 := by simp [segOwn, show ownLane.own = true from rfl]
  rw [hV, hI, hO] at he
  have h1 : Reads st (segsT o (E.take 1240) 1 0 (Nat.add 0x2020202020202020202020202020000 1) 0 1)
      (ownLane :: (E.take 1240).map imageLane) := by
    refine ⟨numbered 0 (arrange [ownLane] ((E.take 1240).map imageLane)), ?_, ?_, ?_⟩
    · rw [← segCodes_eq, ← ho]
      exact he
    · rw [flatten_numbered, arrange_flatten]
      rfl
    · refine numbered_isReadable (by simp) (by simp) ?_ hh
      have := List.length_take_le 1240 E
      simp only [List.length_cons, List.length_nil, List.length_map]
      omega
  have h2 := reads_later ho hr n (goodKeys_of_subset hk (List.drop_subset 1240 E))
    (by rw [List.length_drop]; omega)
  have h3 := h1.append h2
  rwa [List.cons_append, ← List.map_append, List.take_append_drop] at h3

/-! ### The template -/

/-- A change of the momenta with the same lines, but without the forms of the numerators. The tests
of the labels do not need the forms, and without them the kernel computes no polynomial. -/
def linesOnly (M : Mv) : Mv where
  m := { M.m with gs := List.replicate 14 (0, []) }
  fs := List.replicate 14 []
  l1 := M.l1
  gb := M.gb
  grp := M.grp

private theorem linesOnly_form (M : Mv) (a : ℕ) : ((linesOnly M).m.form a).2 = [] := by
  change ((List.replicate 14 ((0 : ℤ), ([] : List (ℕ × ℤ)))).getD a (0, [])).2 = []
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem linesOnly_fs (M : Mv) (a : ℕ) : (linesOnly M).fs.getD a [] = [] := by
  change (List.replicate 14 []).getD a [] = []
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The tests of a change hold also without the forms. -/
theorem linesOnly_ok {M : Mv} {f0 : ℕ} (h : M.ok f0 = true) :
    (linesOnly M).ok f0 = true := by
  have hlen : (linesOnly M).m.gs.length = 14 := rfl
  have hlen' : (linesOnly M).fs.length = 14 := rfl
  unfold Mv.ok at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h ⊢
  obtain ⟨h1, _, _, h4, _, _, h7⟩ := h
  refine ⟨h1, hlen, hlen', h4, ?_, ?_, h7⟩
  · simp only [linesOnly_form]
    decide
  · simp only [linesOnly_form, linesOnly_fs]
    decide

/-- **What is known of a template with many terms.** `gs` has the lanes of the segments, each with
the number of its first place. The tests of the map of the labels are those of a template without
terms. -/
structure LongTemplateOk (m : Chg) (w f₀ gb : ℕ) (grp : List Group) (st : ℕ)
    (gs : List (ℕ × List LnM)) (S : List Sg) : Prop where
  labels : TemplateOk m w 1 0 f₀ gb grp st [] []
  segs : S = gs.map fun u => encM st u.1 u.2
  lane_count : ∀ u ∈ gs, u.2.length ≤ st ∧ u.1 + u.2.length ≤ 2 ^ 11
  lanes : ∀ u ∈ gs, ∀ x ∈ u.2, LaneOk w x
  lane_nonneg : ∀ u ∈ gs, ∀ (t) (ht : t < u.2.length), 0 ≤ laneZ u.1 t u.2[t]
  own_coeff : (ownEnts (gs.map Prod.snd)).sum = (m.D : ℤ) ^ digSum 14 w
  image_coeff : sameL (-1) 1 (imageEnts (gs.map Prod.snd)) (expEnts m w) = true

/-- **The test of a template of moves with many terms**, once for each change `M` with the
numerators `is`: `n + 1` blocks are enough for all terms, and the coefficients are small. -/
noncomputable def longTemplateTest (M : Mv) (n : ℕ) (is : List ℕ) : Bool :=
  (fun E => Bool.rec false (Nat.beq (Nat.land (lorL E) 0xffff0000ffff0000) 0)
    (Nat.ble (lenL E) (Nat.mul 1240 (Nat.succ n)))) (expT M.fs is)

/-- The segments that the kernel computes are a readable template of the change of the momenta. -/
theorem longTemplate_of_tests {S : StC} (hS : S.ok = true) {M : Mv} {f0 : ℕ}
    (hM : M.ok f0 = true) {f1 n u b : ℕ} {is : List ℕ} (hst : 20 ≤ S.st)
    (h : movT (linesOnly M) S.st f1 n is u = true) (hE : longTemplateTest M b is = true) :
    ∃ gs, LongTemplateOk M.m (wOf is) f0 M.gb M.grp S.st gs
      (longSegments S.o b (expT M.fs is)) := by
  have hM' := linesOnly_ok hM
  obtain ⟨_, _, hr, his, -⟩ := checks h
  have hi (a : ℕ) (ha : a ∈ is) := (isT_spec his a ha).1
  obtain ⟨_, hmove⟩ := move_complete hS hM' h fun a ha => by
    change a < (List.replicate 14 _).length
    simpa using hi a ha
  have h0 := move_check hmove
  have hE' : (Nat.ble (lenL (expT M.fs is)) (1240 * (b + 1)) &&
      Nat.beq (lorL (expT M.fs is) &&& 0xffff0000ffff0000) 0) = true := by
    have hE'' : Bool.rec false (Nat.beq (lorL (expT M.fs is) &&& 0xffff0000ffff0000) 0)
      (Nat.ble (lenL (expT M.fs is)) (1240 * (b + 1))) = true := hE
    generalize Nat.beq (lorL (expT M.fs is) &&& 0xffff0000ffff0000) 0 = z at hE'' ⊢
    generalize Nat.ble (lenL (expT M.fs is)) (1240 * (b + 1)) = y at hE'' ⊢
    cases y
    · exact hE''
    · exact hE''
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, lenL_eq] at hE'
  have hk := (expT_correct hM is hi hr).2.1
  obtain ⟨gs, hsegs, hflat, hgs⟩ := reads_long (spacing_checks hS).2.1 hr b hk hE'.1
  have hdig := digSum_wOf hi hr
  have hD : M.m.D = 1 := by
    simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hM
    exact hM.1
  have hown : (E : List ℕ) → (E.map imageLane).filter (·.own) = [] := fun E => by
    simp [List.filter_eq_nil_iff]
  have himage : (E : List ℕ) → (E.map imageLane).filter (fun x => !x.own) = E.map imageLane :=
    fun E => by simp [List.filter_eq_self]
  have hlen : M.m.fs.length = 14 := by
    simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hM
    rw [Chg.fs, List.length_map]
    exact hM.2.1
  refine ⟨gs, ⟨rfl, by decide, h0.word, h0.order, h0.fam, h0.line, by simp, by simp, by simp,
    by simp, h0.gb_eq, h0.group, h0.stationary_count, h0.sources, by simp [ownEnts], ?_⟩, hsegs,
    fun u hu => ⟨(hgs u hu).2.1.trans hst, (hgs u hu).1⟩, ?_, ?_, ?_, ?_⟩
  · simp [sameL, imageEnts, total]
  · intro u hu x hx
    have hx' : x ∈ ownLane :: (expT M.fs is).map imageLane := by
      rw [← hflat]
      exact List.mem_flatten.mpr ⟨u.2, List.mem_map_of_mem hu, hx⟩
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ⟨by decide, by decide, fun _ => rfl, by decide, by simp [ownLane]⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨hl, hh, hs⟩ := keyShift_properties hr (hk y hy)
      refine ⟨by rwa [imageLane_sh], imageLane_small y (word_mask hE'.2 y hy), by simp, ?_, ?_⟩
      · rw [imageLane_sh]
        exact hh
      · rw [imageLane_sh, hdig]
        exact hs
  · intro u hu t ht
    have := (hgs u hu).2.2 (u.2[t], t) (List.mk_mem_zipIdx_iff_getElem?.2
      (List.getElem?_eq_getElem ht))
    exact this
  · rw [ownEnts, hflat, hD]
    simp [ownLane, sgn, hown]
  · rw [imageEnts, hflat]
    have h2 : (ownLane :: (expT M.fs is).map imageLane).filter (fun x => !x.own) =
        (expT M.fs is).map imageLane := by
      rw [List.filter_cons, himage]
      rfl
    rw [h2]
    exact move_sameL (expansions_equal hM hi hr fun a ha => by rw [hlen]; exact hi a ha)

end QED.FourLoop.GroupV.Relations
