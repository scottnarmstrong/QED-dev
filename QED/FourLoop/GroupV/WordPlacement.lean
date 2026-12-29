/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordProducts
public import QED.FourLoop.ProperTime.KernelIntegral
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A product of words as one layout

The words of a product are placed one after the other on one line (`exists_isPlacement`). For such a
layout the quadratic form is made of blocks, one for each word, so its determinant, its exponent and
its pairings are those of the words (`IsPlacement.gaussian_data`).
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF countF_append)
open QED.FourLoop.ProperTime (Layout layout_matrix_split
  layout_matrix_posDef)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- `e` numbers the lines of all pieces as the gaps of the layout `L`, with the same photons over
each
line. -/
def IsPlacement (B : List Piece) (L : Layout)
    (e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount) : Prop :=
  ∀ x, L.gapVec (e x) = lineVector (B.get x.1).v x.2

/-- The photon set records exactly the photon labels appearing in a piece. -/
private theorem mem_piece_photons {x : Piece} {i : Photon} :
    i ∈ x.photons ↔ Point.photon i ∈ x.v := by
  simp [Piece.photons]

/-- A photon covering a line occurs in the word itself. -/
private theorem mem_word_of_photonsOver {v : List (Point 4)} {k : ℕ} {i : Photon}
    (h : i ∈ photonsOver v k) : Point.photon i ∈ v := by
  have hc : (v.take (k + 1)).count (.photon i) = 1 := (Finset.mem_filter.mp h).2
  exact List.mem_of_mem_take (List.count_pos_iff.mp (hc.symm ▸ Nat.one_pos))

/-- The pieces in a fitting list contain every photon. -/
private theorem exists_photon_piece {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (i :
    Photon) :
    ∃ b : Fin B.length, i ∈ (B.get b).photons := by
  obtain ⟨x, hx, hi⟩ := (h.2.2.1 i).mp (Finset.mem_univ i)
  obtain ⟨b, hb⟩ := List.get_of_mem hx
  exact ⟨b, hb ▸ hi⟩

/-- The piece that contains the photon `i`. -/
private def photonPiece {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (i : Photon) :
    Fin B.length :=
  Classical.choose (exists_photon_piece h i)

/-- Pairwise disjointness makes the piece containing each photon unique. -/
private theorem photonPiece_eq_iff {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (i : Photon) (b : Fin B.length) : photonPiece h i = b ↔ i ∈ (B.get b).photons := by
  have hi := Classical.choose_spec (exists_photon_piece h i)
  change i ∈ (B.get (photonPiece h i)).photons at hi
  constructor
  · rintro rfl
    exact hi
  · intro hb
    rcases lt_trichotomy (photonPiece h i) b with hlt | heq | hgt
    · exact ((Finset.disjoint_left.mp (List.pairwise_iff_get.mp h.2.1 _ _ hlt)) hi hb).elim
    · exact heq
    · exact ((Finset.disjoint_left.mp (List.pairwise_iff_get.mp h.2.1 _ _ hgt)) hb hi).elim

/-- With one occurrence, prefix counts jump from zero to one at its position. -/
private theorem one_occurrence {α : Type*} [DecidableEq α] (a : α) (v : List α)
    (h : v.count a = 1) :
    ∃ p : Fin v.length, v.get p = a ∧
      ∀ k : ℕ, (v.take k).count a = if p.val < k then 1 else 0 := by
  induction v with
  | nil => simp at h
  | cons x v ih =>
    by_cases hx : x = a
    · subst x
      have hv : a ∉ v := List.count_eq_zero.mp (by simpa using h)
      refine ⟨⟨0, by simp⟩, rfl, ?_⟩
      intro k
      cases k with
      | zero => simp
      | succ k =>
        have hk : (v.take k).count a = 0 :=
          List.count_eq_zero.mpr (fun hmem => hv (List.mem_of_mem_take hmem))
        simp [hk]
    · obtain ⟨p, hplace, hprefix⟩ := ih (by simpa [hx] using h)
      refine ⟨p.succ, hplace, ?_⟩
      intro k
      cases k with
      | zero => simp
      | succ k => simpa [hx] using hprefix k

/-- With two occurrences, a prefix contains exactly one between the two positions. -/
private theorem two_occurrences {α : Type*} [DecidableEq α] (a : α) (v : List α)
    (h : v.count a = 2) :
    ∃ p q : Fin v.length, p < q ∧ v.get p = a ∧ v.get q = a ∧
      ∀ k : ℕ, (v.take k).count a = 1 ↔ p.val < k ∧ k ≤ q.val := by
  induction v with
  | nil => simp at h
  | cons x v ih =>
    by_cases hx : x = a
    · subst x
      have hc : v.count a = 1 := by
        rw [List.count_cons_self] at h
        omega
      obtain ⟨q, hq, hprefix⟩ := one_occurrence a v hc
      refine ⟨⟨0, by simp⟩, q.succ, by exact Nat.zero_lt_succ _, rfl, hq, ?_⟩
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [List.take_succ_cons, List.count_cons_self, hprefix k]
        dsimp
        by_cases hk : q.val < k <;> simp [hk]; omega
    · obtain ⟨p, q, hpq, hplace, hq, hprefix⟩ := ih (by simpa [hx] using h)
      refine ⟨p.succ, q.succ, by simpa using hpq, hplace, hq, ?_⟩
      intro k
      cases k with
      | zero => simp
      | succ k => simpa [hx] using hprefix k

/-- The positions of the two ends of photon `i` in the word; the photon is over the lines between
them. -/
private structure PhotonEnds (v : List (Point 4)) (i : Photon) where
  first : Fin v.length
  last : Fin v.length
  ordered : first < last
  first_ph : v.get first = .photon i
  last_ph : v.get last = .photon i
  active : ∀ k : ℕ, i ∈ photonsOver v k ↔ first.val ≤ k ∧ k < last.val

/-- The endpoints in the photon's own piece determine exactly its active lines. -/
private def photonEnds {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (i : Photon) :
    PhotonEnds (B.get (photonPiece h i)).v i := by
  let b := photonPiece h i
  have hi := mem_piece_photons.mp ((photonPiece_eq_iff h i b).mp rfl)
  have hcount := (h.1 _ (B.get_mem b)).2.1 i
  have hc : (B.get b).v.count (.photon i) = 2 := by
    rcases hcount with hzero | htwo
    · exact (List.count_eq_zero.mp hzero hi).elim
    · exact htwo
  apply Classical.choice
  obtain ⟨p, q, hpq, hplace, hq, hprefix⟩ := two_occurrences (.photon i) (B.get b).v hc
  refine ⟨⟨p, q, hpq, hplace, hq, fun k => ?_⟩⟩
  simpa [photonsOver, Nat.lt_succ_iff, Nat.succ_le_iff] using hprefix (k + 1)

/-- The lines of all pieces: a piece and one of its lines. -/
private abbrev PieceLines (B : List Piece) :=
  Σ b : Fin B.length, Fin (lineCount (B.get b).v)

/-- The number of lines of all pieces together. -/
private def totalLineCount (B : List Piece) : ℕ := ∑ b : Fin B.length, lineCount (B.get b).v

/-- The integer bound in `IsWordProduct` bounds the total number of gaps of the layout. -/
private theorem totalLineCount_le_nine {B : List Piece} (h : IsWordProduct Finset.univ 1 B) :
    totalLineCount B ≤ 9 := by
  have hn : (B.map fun x => lineCount x.v).sum = totalLineCount B := by
    unfold totalLineCount
    rw [← List.sum_ofFn]
    change _ = (List.ofFn ((fun x : Piece => lineCount x.v) ∘ B.get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
  have hcast : (↑(totalLineCount B) : ℤ) = (B.map fun x => (lineCount x.v : ℤ)).sum := by
    rw [← hn]
    simp [Function.comp_def]
  have hb := h.2.2.2
  have hu : (Finset.univ : Finset Photon).card = 4 := by simp
  rw [hu, ← hcast] at hb
  omega

/-- Each piece fits in ten consecutive point positions. -/
private theorem piece_length_le_ten {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) : (B.get b).v.length ≤ 10 := by
  have hg : lineCount (B.get b).v ≤ totalLineCount B :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (lineCount (B.get k).v)) (Finset.mem_univ b)
  have hb := totalLineCount_le_nine h
  unfold lineCount at hg
  omega

/-- The position of an end of a photon in its piece: `inl` for the first end, `inr` for the last. -/
private def pointInPiece {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (a :
    Photon ⊕ Photon) :
    Fin (B.get (photonPiece h (a.elim id id))).v.length :=
  match a with
  | .inl i => (photonEnds h i).first
  | .inr i => (photonEnds h i).last

/-- Each piece has its own consecutive point positions in the global order. -/
private def endPosition {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (a : Photon ⊕ Photon) :
    ℕ :=
  10 * (photonPiece h (a.elim id id)).val + (pointInPiece h a).val

/-- The position of a line when the pieces stand one after the other, ten places for each piece. -/
private def gapPosition {B : List Piece} (x : PieceLines B) : ℕ := 10 * x.1.val + x.2.val

/-- The point position of an endpoint identifies its photon. -/
private theorem pointInPiece_get {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (a :
    Photon ⊕ Photon) :
    ((B.get (photonPiece h (a.elim id id))).v)[(pointInPiece h a).val]? =
      some (.photon (a.elim id id)) := by
  rw [List.getElem?_eq_getElem (pointInPiece h a).isLt]
  cases a with
  | inl i => exact congrArg some (photonEnds h i).first_ph
  | inr i => exact congrArg some (photonEnds h i).last_ph

/-- Different endpoints have different global positions. -/
private theorem endPosition_injective {B : List Piece} (h : IsWordProduct Finset.univ 1 B) :
    Function.Injective (endPosition h) := by
  intro a a' he
  have ha := (pointInPiece h a).isLt
  have ha' := (pointInPiece h a').isLt
  have hlen := piece_length_le_ten h (photonPiece h (a.elim id id))
  have hlen' := piece_length_le_ten h (photonPiece h (a'.elim id id))
  unfold endPosition at he
  have hb : photonPiece h (a.elim id id) = photonPiece h (a'.elim id id) :=
    Fin.ext (by omega)
  have hk : (pointInPiece h a).val = (pointInPiece h a').val := by omega
  have hget := congrArg₂ (fun (b : Fin B.length) (k : ℕ) => (B.get b).v[k]?) hb hk
  have hi : a'.elim id id = a.elim id id := Point.photon.inj (Option.some.inj
    ((pointInPiece_get h a').symm.trans (hget.symm.trans (pointInPiece_get h a))))
  cases a with
  | inl i =>
    cases a' with
    | inl j => exact congrArg Sum.inl hi.symm
    | inr j =>
      change j = i at hi
      subst j
      have hord := (photonEnds h i).ordered
      change (photonEnds h i).first.val = (photonEnds h i).last.val at hk
      exact (Fin.ne_of_lt hord (Fin.ext hk)).elim
  | inr i =>
    cases a' with
    | inl j =>
      change j = i at hi
      subst j
      have hord := (photonEnds h i).ordered
      change (photonEnds h i).last.val = (photonEnds h i).first.val at hk
      exact (Fin.ne_of_lt hord (Fin.ext hk.symm)).elim
    | inr j => exact congrArg Sum.inr hi.symm

/-- Global positions distinguish lines within a piece and across pieces. -/
private theorem gapPosition_injective {B : List Piece} (h : IsWordProduct Finset.univ 1 B) :
    Function.Injective (gapPosition (B := B)) := by
  rintro ⟨b, g⟩ ⟨b', g'⟩ he
  have hg := g.isLt
  have hg' := g'.isLt
  have hb := piece_length_le_ten h b
  have hb' := piece_length_le_ten h b'
  unfold lineCount at hg hg'
  change 10 * b.val + g.val = 10 * b'.val + g'.val at he
  have hbb : b = b' := Fin.ext (by omega)
  subst b'
  have hgg : g = g' := Fin.ext (by omega)
  subst g'
  rfl

/-- The global endpoint interval cuts out the same lines as the local prefix count. -/
private theorem mem_photonsOver_iff_position {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (x : PieceLines B) (i : Photon) :
    i ∈ photonsOver (B.get x.1).v x.2 ↔
      endPosition h (.inl i) ≤ gapPosition x ∧ gapPosition x < endPosition h (.inr i) := by
  rcases x with ⟨b, g⟩
  change i ∈ photonsOver (B.get b).v g ↔
    10 * (photonPiece h i).val + (photonEnds h i).first.val ≤ 10 * b.val + g.val ∧
    10 * b.val + g.val < 10 * (photonPiece h i).val + (photonEnds h i).last.val
  by_cases he : photonPiece h i = b
  · subst b
    rw [(photonEnds h i).active]
    omega
  · constructor
    · intro hi
      exact (he ((photonPiece_eq_iff h i b).mpr (mem_piece_photons.mpr (mem_word_of_photonsOver
          hi)))).elim
    · intro hi
      have hg := g.isLt
      have hfirst := (photonEnds h i).first.isLt
      have hlast := (photonEnds h i).last.isLt
      have hb := piece_length_le_ten h b
      have hbi := piece_length_le_ten h (photonPiece h i)
      unfold lineCount at hg
      exact (he (Fin.ext (by omega))).elim

/-- Every position in a photon interval corresponds to a line of its piece. -/
private theorem gap_of_interval {B : List Piece} (h : IsWordProduct Finset.univ 1 B) (i :
    Photon) {a : ℕ}
    (ha : endPosition h (.inl i) ≤ a) (ha' : a < endPosition h (.inr i)) :
    ∃ x : PieceLines B, gapPosition x = a := by
  let b := photonPiece h i
  let first := (photonEnds h i).first
  let last := (photonEnds h i).last
  change 10 * b.val + first.val ≤ a at ha
  change a < 10 * b.val + last.val at ha'
  refine ⟨⟨b, ⟨a - 10 * b.val, ?_⟩⟩, ?_⟩
  · have hlast : last.val < (B.get b).v.length := last.isLt
    unfold lineCount
    omega
  · change 10 * b.val + (a - 10 * b.val) = a
    omega

/-- Concatenate the numbered lines and insert each photon interval in its own piece. -/
theorem exists_isPlacement {B : List Piece} (h : IsWordProduct Finset.univ 1 B) : ∃ L e,
    IsPlacement B L e := by
  let e : PieceLines B ≃ Fin (totalLineCount B) := finSigmaFinEquiv
  let pos : Fin (totalLineCount B) ↪ ℕ :=
    e.symm.toEmbedding.trans ⟨gapPosition, gapPosition_injective h⟩
  have hpos (x : PieceLines B) : pos (e x) = gapPosition x :=
    congrArg gapPosition (e.symm_apply_apply x)
  let L : Layout :=
    { gapCount := totalLineCount B
      gapCount_le := totalLineCount_le_nine h
      endPos := ⟨endPosition h, endPosition_injective h⟩
      endPos_lt := fun i => by
        have hi : (photonEnds h i).first.val < (photonEnds h i).last.val :=
          (photonEnds h i).ordered
        change 10 * (photonPiece h i).val + (photonEnds h i).first.val <
          10 * (photonPiece h i).val + (photonEnds h i).last.val
        omega
      gapPos := pos
      mem_range_gapPos := fun a => by
        change a ∈ Set.range pos ↔ ∃ i, endPosition h (.inl i) ≤ a ∧ a < endPosition h (.inr i)
        constructor
        · rintro ⟨j, rfl⟩
          let x := e.symm j
          have hx : pos j = gapPosition x := rfl
          obtain ⟨i, hi⟩ := (h.1 _ (B.get_mem x.1)).2.2.1 x.2.val x.2.isLt
          exact ⟨i, hx ▸ (mem_photonsOver_iff_position h x i).mp hi⟩
        · rintro ⟨i, hlo, hhi⟩
          obtain ⟨x, hx⟩ := gap_of_interval h i hlo hhi
          exact ⟨e x, (hpos x).trans hx⟩ }
  refine ⟨L, e, fun x => ?_⟩
  funext i
  change (if i ∈ L.active (e x) then 1 else 0) =
      (if i ∈ photonsOver (B.get x.1).v x.2 then 1 else 0)
  have hactive : i ∈ L.active (e x) ↔ i ∈ photonsOver (B.get x.1).v x.2 := by
    simp only [Layout.active, Finset.mem_filter, Finset.mem_univ, true_and]
    change (endPosition h (.inl i) ≤ pos (e x) ∧ pos (e x) < endPosition h (.inr i)) ↔ _
    rw [hpos]
    exact (mem_photonsOver_iff_position h x i).symm
  simp only [hactive]

section Blocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]

/-- The indices in block `b`. -/
private abbrev BlockIndex (f : ι → κ) (b : κ) := {i : ι // f i = b}

/-- A finite sum over the indices is a sum over their blocks. -/
private theorem sum_over_blocks (f : ι → κ) (g : ι → ℝ) :
    (∑ i, g i) = ∑ b, ∑ i : BlockIndex f b, g i.val := by
  calc
    (∑ i, g i) = ∑ x : Σ b, BlockIndex f b, g x.2.val :=
      (Fintype.sum_equiv (Equiv.sigmaFiberEquiv f) _ g (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma _

/-- Multiplication restricts to each block because all cross-block entries vanish. -/
private theorem mulVec_on_block (f : ι → κ) (M : Matrix ι ι ℝ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) (b : κ) (w : ι → ℝ) :
    (fun i : BlockIndex f b => (M.mulVec w) i.val) =
      (M.toSquareBlock f b).mulVec (fun i => w i.val) := by
  funext i
  change (∑ j, M i.val j * w j) = ∑ j : BlockIndex f b, M i.val j.val * w j.val
  rw [sum_over_blocks f]
  apply Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
  intro c _ hc
  apply Finset.sum_eq_zero
  intro j _
  have hij : f i.val ≠ f j.val := by
    rw [i.property, j.property]
    exact hc.symm
  rw [hz _ _ hij, zero_mul]

variable [DecidableEq ι]

/-- The value `v · M⁻¹ w` with the vectors and the matrix restricted to block `b`. -/
private def blockPair (f : ι → κ) (M : Matrix ι ι ℝ) (v w : ι → ℝ) (b : κ) : ℝ :=
  dotProduct (fun i => v i.val) ((M.toSquareBlock f b)⁻¹.mulVec fun i => w i.val)

/-- A block-diagonal determinant is the product of its block determinants. -/
private theorem det_over_blocks (f : ι → κ) (M : Matrix ι ι ℝ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) :
    M.det = ∏ b, (M.toSquareBlock f b).det :=
  Matrix.BlockTriangular.det_fintype (fun i j h => hz i j (ne_of_gt h))

/-- The inverse restricts to the inverse on each positive definite block. -/
private theorem inv_mulVec_on_block (f : ι → κ) (M : Matrix ι ι ℝ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) (hM : M.PosDef) (b : κ) (w : ι → ℝ) :
    (fun i : BlockIndex f b => (M⁻¹.mulVec w) i.val) =
      (M.toSquareBlock f b)⁻¹.mulVec (fun i => w i.val) := by
  have hb : (M.toSquareBlock f b).PosDef := hM.submatrix Subtype.val_injective
  have hMdet := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hbdet := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  have hsolve : M.mulVec (M⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mulVec]
  have h := mulVec_on_block f M hz b (M⁻¹.mulVec w)
  rw [hsolve] at h
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hbdet, Matrix.one_mulVec]

/-- The inverse pairing splits into the pairings on each block. -/
private theorem pair_over_blocks (f : ι → κ) (M : Matrix ι ι ℝ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) (hM : M.PosDef) (v w : ι → ℝ) :
    dotProduct v (M⁻¹.mulVec w) = ∑ b, blockPair f M v w b := by
  rw [dotProduct, sum_over_blocks f]
  apply Finset.sum_congr rfl
  intro b _
  change dotProduct (fun i : BlockIndex f b => v i.val)
    (fun i => (M⁻¹.mulVec w) i.val) = blockPair f M v w b
  rw [inv_mulVec_on_block f M hz hM b w, blockPair]

/-- A vector supported on one block contributes just that block's pairing. -/
private theorem pair_on_block (f : ι → κ) (M : Matrix ι ι ℝ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) (hM : M.PosDef) (v w : ι → ℝ) (b : κ)
    (hv : ∀ i, f i ≠ b → v i = 0) :
    dotProduct v (M⁻¹.mulVec w) = blockPair f M v w b := by
  rw [pair_over_blocks f M hz hM]
  apply Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
  intro c _ hc
  have hs : (fun i : BlockIndex f c => v i.val) = 0 := by
    funext i
    exact hv i.val (i.property.trans_ne hc)
  simp [blockPair, hs]

end Blocks

/-- A length for each line of each piece. -/
private abbrev PieceTimes (B : List Piece) := (b : Fin B.length) → Fin (lineCount (B.get b).v) → ℝ

/-- The lengths of the lines of the pieces, read from the gaps of the layout. -/
private abbrev placedTimes {B : List Piece} {L : Layout} (e : PieceLines B ≃ Fin L.gapCount)
    (u : L.GapVars) : PieceTimes B := fun b g => u (e ⟨b, g⟩)

/-- The part of the quadratic form that comes from the lines of a word. -/
private def lineUpdates (v : List (Point 4)) (s : Fin (lineCount v) → ℝ) : Matrix Photon Photon ℝ :=
  ∑ g, s g • Matrix.vecMulVec (lineVector v g) (lineVector v g)

/-- Reindexing the gaps of the layout gives a sum over pieces and local lines. -/
private theorem sum_over_lines {B : List Piece} {L : Layout} {R : Type*} [AddCommMonoid R]
    (e : PieceLines B ≃ Fin L.gapCount) (f : Fin L.gapCount → R) :
    (∑ j, f j) = ∑ b : Fin B.length, ∑ g : Fin (lineCount (B.get b).v), f (e ⟨b, g⟩) := by
  calc
    (∑ j, f j) = ∑ x, f (e x) := (Fintype.sum_equiv e _ f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma _

/-- The line parts of the quadratic form are the sum of the piece updates. -/
private theorem gram_by_piece {B : List Piece} {L : Layout} {e : PieceLines B ≃ Fin L.gapCount}
    (hplace : IsPlacement B L e) (t : Times) (u : L.GapVars) :
    L.gram t u = Matrix.diagonal t + ∑ b : Fin B.length,
      lineUpdates (B.get b).v (placedTimes e u b) := by
  unfold IsPlacement at hplace
  rw [layout_matrix_split, sum_over_lines e]
  simp only [lineUpdates, placedTimes, hplace]

/-- The layout source is the sum of the sources of its pieces. -/
private theorem source_by_piece {B : List Piece} {L : Layout} {e : PieceLines B ≃ Fin L.gapCount}
    (hplace : IsPlacement B L e) (u : L.GapVars) :
    L.source u = ∑ b : Fin B.length, source (B.get b).v (placedTimes e u b) := by
  unfold IsPlacement at hplace
  rw [Layout.source, sum_over_lines e]
  simp only [source, placedTimes, hplace]

/-- The parameter of each photon is positive, also for the photons that are not in the word. -/
theorem photonTime_pos {n : ℕ} (v : List (Point n)) {t : Fin n → ℝ} (ht : t ∈ orth (Fin n))
    (i : Fin n) :
    0 < photonTime v t i := by
  unfold photonTime
  split
  · exact mem_orth.mp ht i
  · exact zero_lt_one

/-- The quadratic form of a word is positive definite. -/
theorem gram_posDef {n : ℕ} (v : List (Point n)) {t : Fin n → ℝ} (ht : t ∈ orth (Fin n))
    {s : Fin (lineCount v) → ℝ} (hs : ∀ j, 0 ≤ s j) : (gram v t s).PosDef :=
  (Matrix.PosDef.diagonal (photonTime_pos v ht)).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ =>
      (by simpa using Matrix.posSemidef_vecMulVec_self_star (lineVector v j) :
        (Matrix.vecMulVec (lineVector v j) (lineVector v j)).PosSemidef).smul (hs j))

/-- A row of a piece is supported on the photons of that piece. -/
private theorem lineVector_zero_off_piece {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) {i : Photon} (hi : photonPiece h i ≠ b) :
    lineVector (B.get b).v g i = 0 := by
  apply ite_eq_right
  intro hcov
  exact hi ((photonPiece_eq_iff h i b).mpr (mem_piece_photons.mpr (mem_word_of_photonsOver hcov)))

/-- The source of a piece is supported on the same photons as its rows. -/
private theorem source_zero_off_piece {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) (s : Fin (lineCount (B.get b).v) → ℝ) {i : Photon} (hi :
        photonPiece h i ≠ b) :
    source (B.get b).v s i = 0 := by
  simp only [source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro g _
  rw [lineVector_zero_off_piece h b g hi, mul_zero]

/-- A piece contributes no matrix entries touching a photon outside it. -/
private theorem updates_zero_off_piece {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) (s : Fin (lineCount (B.get b).v) → ℝ) {i j : Photon}
    (hij : photonPiece h i ≠ b ∨ photonPiece h j ≠ b) :
    lineUpdates (B.get b).v s i j = 0 := by
  simp only [lineUpdates, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  apply Finset.sum_eq_zero
  intro g _
  rcases hij with hi | hj
  · rw [lineVector_zero_off_piece h b g hi, zero_mul, mul_zero]
  · rw [lineVector_zero_off_piece h b g hj, mul_zero, mul_zero]

/-- The matrix of the layout has no entries between different pieces. -/
private theorem layout_gram_off_blocks {B : List Piece} {L : Layout} {e :
    PieceLines B ≃ Fin L.gapCount}
    (h : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e) (t : Times) (u : L.GapVars)
    (i j : Photon) (hij : photonPiece h i ≠ photonPiece h j) : L.gram t u i j = 0 := by
  rw [gram_by_piece hplace, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ (hij ∘ congrArg (photonPiece h)),
    zero_add, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  apply updates_zero_off_piece h
  exact not_and_or.mp (fun hb => hij (hb.1.trans hb.2.symm))

/-- A piece matrix also has no entries joining different pieces. -/
private theorem piece_gram_off_blocks {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) (t : Times) (s : Fin (lineCount (B.get b).v) → ℝ)
    (i j : Photon) (hij : photonPiece h i ≠ photonPiece h j) : gram (B.get b).v t s i j = 0 := by
  change (Matrix.diagonal (photonTime (B.get b).v t) + lineUpdates (B.get b).v s) i j = 0
  rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ (hij ∘ congrArg (photonPiece h)), zero_add]
  apply updates_zero_off_piece h
  exact not_and_or.mp (fun hb => hij (hb.1.trans hb.2.symm))

/-- On a piece's photon block the matrix of the layout is that of the piece. -/
private theorem layout_gram_on_block {B : List Piece} {L : Layout} {e :
    PieceLines B ≃ Fin L.gapCount}
    (h : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e) (t : Times) (u : L.GapVars)
    (b : Fin B.length) :
    (L.gram t u).toSquareBlock (photonPiece h) b =
      (gram (B.get b).v t (placedTimes e u b)).toSquareBlock (photonPiece h) b := by
  rw [gram_by_piece hplace]
  apply Matrix.ext
  intro i j
  change (Matrix.diagonal t + ∑ c : Fin B.length, lineUpdates (B.get c).v (placedTimes e u c))
      i.val j.val =
    (Matrix.diagonal (photonTime (B.get b).v t) +
        lineUpdates (B.get b).v (placedTimes e u b)) i.val j.val
  simp only [Matrix.add_apply, Matrix.sum_apply]
  have htime : photonTime (B.get b).v t i.val = t i.val := by
    have hi := mem_piece_photons.mp ((photonPiece_eq_iff h i.val b).mp i.property)
    exact ite_eq_left hi
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp only [Matrix.diagonal_apply, htime]
  · intro c _ hc
    exact updates_zero_off_piece h c _ (Or.inl (i.property.trans_ne hc.symm))

/-- On every other photon block a piece matrix is the identity. -/
private theorem piece_gram_on_other_block {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b c : Fin B.length) (t : Times) (s : Fin (lineCount (B.get b).v) → ℝ) (hc : c ≠ b) :
    (gram (B.get b).v t s).toSquareBlock (photonPiece h) c = 1 := by
  apply Matrix.ext
  intro i j
  change (Matrix.diagonal (photonTime (B.get b).v t) + lineUpdates (B.get b).v s) i.val j.val =
    (1 : Matrix (BlockIndex (photonPiece h) c) _ ℝ) i j
  have hi : Point.photon i.val ∉ (B.get b).v := fun hm =>
    hc (i.property.symm.trans ((photonPiece_eq_iff h i.val b).mpr (mem_piece_photons.mpr hm)))
  rw [Matrix.add_apply, updates_zero_off_piece h b s (Or.inl (i.property.trans_ne hc)), add_zero]
  simp only [Matrix.diagonal_apply, Matrix.one_apply, photonTime, ite_eq_right hi, Subtype.ext_iff]

/-- Padding by identity blocks does not alter the piece determinant. -/
private theorem piece_det_on_block {B : List Piece} (h : IsWordProduct Finset.univ 1 B)
    (b : Fin B.length) (t : Times) (s : Fin (lineCount (B.get b).v) → ℝ) :
    (gram (B.get b).v t s).det = ((gram (B.get b).v t s).toSquareBlock (photonPiece h) b).det := by
  rw [det_over_blocks (photonPiece h) _ (piece_gram_off_blocks h b t s)]
  apply Finset.prod_eq_single_of_mem b (Finset.mem_univ b)
  intro c _ hc
  rw [piece_gram_on_other_block h b c t s hc, Matrix.det_one]

/-- On a piece's photon block the linear term of the layout is that of the piece. -/
private theorem layout_source_on_block {B : List Piece} {L : Layout} {e :
    PieceLines B ≃ Fin L.gapCount}
    (h : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e) (u : L.GapVars) (b :
        Fin B.length) :
    (fun i : BlockIndex (photonPiece h) b => L.source u i.val) =
      fun i => source (B.get b).v (placedTimes e u b) i.val := by
  rw [source_by_piece hplace]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
  intro c _ hc
  exact source_zero_off_piece h c _ (i.property.trans_ne hc.symm)

/-- On a piece's photon block the pairing of the layout is that of the piece. -/
private theorem blockPair_layout_eq {B : List Piece} {L : Layout} {e :
    PieceLines B ≃ Fin L.gapCount}
    (h : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e) (t : Times) (u : L.GapVars)
    (b : Fin B.length) (v w : Times) :
    blockPair (photonPiece h) (L.gram t u) v w b =
      blockPair (photonPiece h) (gram (B.get b).v t (placedTimes e u b)) v w b := by
  rw [blockPair, blockPair, layout_gram_on_block h hplace]

/-- The determinant, exponent and within-piece pairings come from the photon blocks. -/
theorem IsPlacement.gaussian_data {B : List Piece} {L : Layout}
    {e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount}
    (hplace : IsPlacement B L e) (h : IsWordProduct Finset.univ 1 B) {t : Times} (ht :
        t ∈ orth Photon) {u : L.GapVars}
    (hu : u ∈ orth (Fin L.gapCount)) :
    let s := fun (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) => u (e ⟨b, g⟩)
    (L.gram t u).det = ∏ b, (gram (B.get b).v t (s b)).det ∧ L.exponent t u = ∑ b,
        exponent (B.get b).v t (s b) ∧
    (∀ b g, L.invForm t u (L.gapVec (e ⟨b, g⟩)) (L.source u) =
      gramInv (B.get b).v t (s b) (lineVector (B.get b).v g) (source (B.get b).v (s b))) ∧
    ∀ b g g', L.invForm t u (L.gapVec (e ⟨b, g⟩)) (L.gapVec (e ⟨b, g'⟩)) =
      gramInv (B.get b).v t (s b) (lineVector (B.get b).v g) (lineVector (B.get b).v g') := by
  let f := photonPiece h
  let s := placedTimes e u
  let M := L.gram t u
  let M' (b : Fin B.length) := gram (B.get b).v t (s b)
  let w (b : Fin B.length) := source (B.get b).v (s b)
  let r (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) := lineVector (B.get b).v g
  have hM := layout_matrix_posDef L ht hu
  have hM' (b : Fin B.length) : (M' b).PosDef :=
    gram_posDef _ ht (fun g => (mem_orth.mp hu (e ⟨b, g⟩)).le)
  have hz := layout_gram_off_blocks h hplace t u
  have hlocal (b : Fin B.length) (v z : Times) (hv : ∀ i, f i ≠ b → v i = 0) :
      blockPair f (M' b) v z b = gramInv (B.get b).v t (s b) v z :=
    (pair_on_block f (M' b) (piece_gram_off_blocks h b t (s b)) (hM' b) v z b hv).symm
  have hrow (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) (i : Photon) (hi : f i ≠ b) :
      r b g i = 0 := lineVector_zero_off_piece h b g hi
  have hsrc (b : Fin B.length) (i : Photon) (hi : f i ≠ b) :
      w b i = 0 := source_zero_off_piece h b (s b) hi
  have hblock (b : Fin B.length) (v z : Times) :
      blockPair f M v z b = blockPair f (M' b) v z b :=
    blockPair_layout_eq h hplace t u b v z
  have hsource (b : Fin B.length) (x : Times) :
      blockPair f M x (L.source u) b = blockPair f M x (w b) b := by
    unfold blockPair
    rw [layout_source_on_block h hplace u b]
  have hboth (b : Fin B.length) :
      blockPair f M (L.source u) (L.source u) b = blockPair f M (w b) (w b) b := by
    rw [hsource]
    unfold blockPair
    rw [layout_source_on_block h hplace u b]
  have hline (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) :
      L.gapVec (e ⟨b, g⟩) = r b g := hplace ⟨b, g⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change M.det = ∏ b, (M' b).det
    rw [det_over_blocks f M hz]
    apply Finset.prod_congr rfl
    intro b _
    rw [show M.toSquareBlock f b =
        (M' b).toSquareBlock f b from layout_gram_on_block h hplace t u b,
      ← piece_det_on_block h b t (s b)]
  · change dotProduct (L.source u) (M⁻¹.mulVec (L.source u)) =
      ∑ b, gramInv (B.get b).v t (s b) (w b) (w b)
    rw [pair_over_blocks f M hz hM]
    apply Finset.sum_congr rfl
    intro b _
    rw [hboth b, hblock b, hlocal b _ _ (hsrc b)]
  · intro b g
    change L.invForm t u (L.gapVec (e ⟨b, g⟩)) (L.source u) =
        gramInv (B.get b).v t (s b) (r b g) (w b)
    rw [hline]
    change dotProduct (r b g) (M⁻¹.mulVec (L.source u)) = _
    rw [pair_on_block f M hz hM _ _ b (hrow b g), hsource b, hblock b,
      hlocal b _ _ (hrow b g)]
  · intro b g g'
    change L.invForm t u (L.gapVec (e ⟨b, g⟩)) (L.gapVec (e ⟨b, g'⟩)) =
      gramInv (B.get b).v t (s b) (r b g) (r b g')
    rw [hline, hline]
    change dotProduct (r b g) (M⁻¹.mulVec (r b g')) = _
    rw [pair_on_block f M hz hM _ _ b (hrow b g), hblock b,
      hlocal b _ _ (hrow b g)]

end

end QED.FourLoop.GroupV.Word

end
