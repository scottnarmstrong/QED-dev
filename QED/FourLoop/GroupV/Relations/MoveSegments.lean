/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTestLanes

/-!
# Move Segments

Groups packed image lanes into bounded segments and proves that the segments decode correctly.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

/-- Groups the lanes into segments of at most twenty, starting with the current accumulator. -/
def arrange (acc : List LnM) : List LnM → List (List LnM)
  | [] => [acc]
  | u :: l => if acc.length = 20 then acc :: arrange [u] l else arrange (acc ++ [u]) l

/-- Cutting a list of lanes into segments keeps the lanes and their order. -/
theorem arrange_flatten (acc l : List LnM) : (arrange acc l).flatten = acc ++ l := by
  induction l generalizing acc with
  | nil => simp [arrange]
  | cons u l ih =>
    rw [arrange]
    split_ifs <;> simp only [List.flatten_cons, ih, List.cons_append, List.nil_append,
      List.append_assoc]

/-- Cutting a list into segments gives segments of at most twenty lanes, and about one segment
for each twenty lanes. -/
theorem arrange_bounds (acc l : List LnM) (ha : 0 < acc.length) (hb : acc.length ≤ 20) :
    20 * (arrange acc l).length ≤ acc.length + l.length + 19 ∧
    ∀ z ∈ arrange acc l, z.length ≤ 20 ∧ z.length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil =>
    simp only [arrange, List.length_singleton, List.length_nil, add_zero, List.mem_singleton]
    exact ⟨by omega, fun z hz => by subst z; exact ⟨hb, le_rfl⟩⟩
  | cons u l ih =>
    rw [arrange]
    split_ifs with h
    · obtain ⟨hn, hw⟩ := ih [u] (by simp) (by simp)
      simp only [List.length_singleton] at hn hw
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hb, Nat.le_add_right ..⟩
      · obtain ⟨h1, h2⟩ := hw z hz
        exact ⟨h1, by simp only [List.length_cons]; omega⟩
    · have hlen : (acc ++ [u]).length = acc.length + 1 := by simp
      obtain ⟨hn, hw⟩ := ih (acc ++ [u]) (by rw [hlen]; omega) (by rw [hlen]; omega)
      rw [hlen] at hn hw
      exact ⟨by simp only [List.length_cons]; omega, fun z hz =>
        ⟨(hw z hz).1, by have := (hw z hz).2; simp only [List.length_cons]; omega⟩⟩

/-- Records the nonnegativity conditions for the lanes of a segment. -/
def Ready (g : ℕ) (l : List LnM) : Prop :=
  ∀ u ∈ l.zipIdx, 0 ≤ laneBase (32 * g + u.2) u.1

private theorem ready_snoc {g : ℕ} {l : List LnM} {x : LnM} (hl : Ready g l)
    (hx : 0 ≤ laneBase (32 * g + l.length) x) : Ready g (l ++ [x]) := by
  intro u hu
  rw [List.zipIdx_append] at hu
  simp only [List.zipIdx_cons, List.zipIdx_nil, zero_add, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact hl _ hu
  · exact hx

private theorem ready_singleton {g : ℕ} {x : LnM} (hx : 0 ≤ laneBase (32 * g) x) : Ready g [x] := by
  intro u hu
  rw [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hu
  simpa only [hu, add_zero] using hx

/-- Packs the markers for the image lanes of a segment. -/
def segImages (l : List LnM) : ℕ :=
  (l.zipIdx.map fun u => if u.1.own then 0 else 2 ^ (192 * u.2)).sum

/-- Packs the markers for the lanes at the source label. -/
def segOwn (l : List LnM) : ℕ :=
  (l.zipIdx.map fun u => if u.1.own then 2 ^ (192 * u.2) else 0).sum

/-- Sums the encoded lane values at their positions in a segment. -/
def segValue (g : ℕ) (l : List LnM) : ℤ :=
  (l.zipIdx.map fun u => laneValue (32 * g + u.2) u.1 * 2 ^ (192 * u.2)).sum

private theorem segCode_eq (st g : ℕ) (l : List LnM) :
    encM st (32 * g) l = Sg.M (segImages l) (ones (192 * st) 32 * (segValue g l).toNat) (segOwn l)
      := rfl

/-- Encodes a segment and multiplies its value by the row-repetition word. -/
def segCode (o g : ℕ) (l : List LnM) : Sg := .M (segImages l) (o * (segValue g l).toNat) (segOwn l)
/-- Encodes successive segments starting at the given segment number. -/
def segCodes (o g : ℕ) (gs : List (List LnM)) : List Sg :=
  (gs.zipIdx g).map fun u => segCode o u.2 u.1

private theorem segValue_nonneg {g : ℕ} {l : List LnM} (h : Ready g l) : 0 ≤ segValue g l := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (laneValue_nonneg (h u hu)) (by positivity)

private theorem seg_snoc {g : ℕ} {l : List LnM} {x : LnM} (ho : x.own = false)
    (hl : Ready g l) (hx : 0 ≤ laneBase (32 * g + l.length) x) :
    segImages (l ++ [x]) = segImages l + 2 ^ (192 * l.length) ∧
    segOwn (l ++ [x]) = segOwn l ∧
    (segValue g (l ++ [x])).toNat =
      (segValue g l).toNat + (laneValue (32 * g + l.length) x).toNat * 2 ^ (192 * l.length) := by
  simp only [segImages, segOwn, segValue, List.zipIdx_append, List.map_append, List.sum_append,
    zero_add,
    List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ho, Bool.false_eq_true, ite_false, add_zero]
  refine ⟨True.intro, True.intro, ?_⟩
  change (segValue g l + laneValue (32 * g + l.length) x * 2 ^ (192 * l.length)).toNat =
    (segValue g l).toNat + (laneValue (32 * g + l.length) x).toNat * 2 ^ (192 * l.length)
  have hv := laneValue_nonneg hx
  have hp : 0 ≤ (2 : ℤ) ^ (192 * l.length) := by positivity
  rw [Int.toNat_add (segValue_nonneg hl) (mul_nonneg hv hp), Int.toNat_mul hv hp]
  norm_cast

private theorem seg_singleton {g : ℕ} {x : LnM} (ho : x.own = false) :
    segImages [x] = 1 ∧ segOwn [x] = 0 ∧
    (segValue g [x]).toNat = (laneValue (32 * g) x).toNat := by
  simp [segImages, segOwn, segValue, ho]

private theorem seg_own :
    segImages [ownLane] = 0 ∧ segOwn [ownLane] = 1 ∧
    (segValue 0 [ownLane]).toNat = 0x2020202020202020202020202020000 + 1 := by
  simp [segImages, segOwn, ownLane_value, segValue, show ownLane.own = true from rfl]

private theorem segsT_cons (o x : ℕ) (E : List ℕ) (t g K O w : ℕ) :
    segsT o (x :: E) t g K O w =
      if t = 20 then
        Sg.M O (o * K) w :: segsT o E 1 (g + 1) (lane1 x (32 * (g + 1))) 1 0
      else
        segsT o E (t + 1) g (K + lane1 x (32 * g + t) * 2 ^ (192 * t))
          (O + 2 ^ (192 * t)) w := by
  have he : segsT o (x :: E) t g K O w =
      Bool.rec (segsT o E (t + 1) g (K + (lane1 x (32 * g + t) <<< (192 * t)))
          (O + (1 <<< (192 * t))) w)
        (Sg.M O (o * K) w :: segsT o E 1 (g + 1) (lane1 x (32 * (g + 1))) 1 0)
        (Nat.beq t 20) := rfl
  rw [he]
  by_cases ht : t = 20
  · rw [ite_eq_left ht, Nat.beq_eq.mpr ht]
  · have hb : Nat.beq t 20 = false := Bool.eq_false_iff.mpr fun ht' => ht (Nat.beq_eq.mp ht')
    rw [ite_eq_right ht, hb]
    simp only [Nat.shiftLeft_eq, one_mul]

/-- Identifies the packed segment list with the encoding of the unpacked lanes. -/
theorem segments_correct (o : ℕ) (E : List ℕ) {r : ℕ} (hr : r ≤ 6)
    (hk : GoodKeys (SmallKey r) E) (acc : List LnM) (g : ℕ)
    (hpos : 0 < acc.length) (ha : Ready g acc) :
    let gs := arrange acc (E.map imageLane)
    segsT o E acc.length g (segValue g acc).toNat (segImages acc) (segOwn acc) = segCodes o g gs ∧
    ∀ u ∈ gs.zipIdx g, Ready u.2 u.1 := by
  induction E generalizing acc g with
  | nil =>
    change segsT o [] acc.length g (segValue g acc).toNat (segImages acc) (segOwn acc) =
      segCodes o g [acc] ∧ ∀ u ∈ [acc].zipIdx g, Ready u.2 u.1
    exact ⟨rfl, fun u hu => by
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hu
      simpa only [hu] using ha⟩
  | cons x E ih =>
    change segsT o (x :: E) acc.length g (segValue g acc).toNat (segImages acc) (segOwn acc) =
      segCodes o g (arrange acc (imageLane x :: E.map imageLane)) ∧
      ∀ u ∈ (arrange acc (imageLane x :: E.map imageLane)).zipIdx g, Ready u.2 u.1
    rw [segsT_cons, arrange]
    have ⟨hx, htail⟩ := (goodKeys_cons ..).mp hk
    split_ifs with h
    · have h0 := imageLane_nonneg hr hx (by omega : 0 < 32 * (g + 1))
      have h1 := ready_singleton h0
      obtain ⟨he, hh⟩ := ih htail [imageLane x] (g + 1) (by simp) h1
      obtain ⟨hI, hO, hV⟩ := seg_singleton (g := g + 1) (imageLane_own x)
      simp only [List.length_singleton, hI, hO, hV] at he
      rw [lane1_encode hr hx, he]
      refine ⟨rfl, ?_⟩
      intro u hu
      rw [List.zipIdx_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ha
      · exact hh u hu
    · have h0 := imageLane_nonneg hr hx (by omega : 0 < 32 * g + acc.length)
      have h1 := ready_snoc ha h0
      obtain ⟨he, hh⟩ := ih htail (acc ++ [imageLane x]) g (by simp) h1
      obtain ⟨hI, hO, hV⟩ := seg_snoc (imageLane_own x) ha h0
      simp only [List.length_append, List.length_singleton, hI, hO, hV] at he
      rw [lane1_encode hr hx, he]
      exact ⟨rfl, hh⟩

/-- Shows that a packed move template can be read as valid move segments. -/
theorem movS_readable {o st r : ℕ} {fs : List (List Ft)} {is : List ℕ}
    (ho : o = ones (192 * st) 32) (hr : r ≤ 6) (hk : GoodKeys (SmallKey r) (expT fs is)) :
    let gs := arrange [ownLane] ((expT fs is).map imageLane)
    movS o fs is 1 = (gs.zipIdx.map fun u => encM st (32 * u.2) u.1) ∧
    ∀ u ∈ gs.zipIdx, Ready u.2 u.1 := by
  let E := expT fs is
  let gs := arrange [ownLane] (E.map imageLane)
  have he := segments_correct o E hr hk [ownLane] 0 (by decide) (ready_singleton ownLane_nonneg)
  obtain ⟨hI, hO, hV⟩ := seg_own
  simp only [List.length_singleton, hI, hO, hV] at he
  refine ⟨he.1.trans ?_, he.2⟩
  unfold segCodes
  apply List.map_congr_left
  intro u _
  rw [segCode_eq, ho]
  rfl

end QED.FourLoop.GroupV.Relations.MoveTestProof
