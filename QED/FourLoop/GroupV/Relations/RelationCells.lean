/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationDecoding

/-!
# Relation Cells

How the relation checker specifies the packed cells of each segment.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- The checks on a lane of a packed template. -/
structure LaneOk (u : Ln) : Prop where
  up_lt : u.up < 2 ^ 112
  co_lt : u.c + 7 * (u.f.map Prod.snd).sum < 2 ^ 16
  weight_le : (u.f.map Prod.snd).sum ≤ 32
  index_lt : ∀ w ∈ u.f, w.1 < 14
  shift_bounds : ∀ j < 14, -1 ≤ upAt u.up j ∧ upAt u.up j ≤ 1

/-- The checks relating the packed segments to their readable template. -/
structure TemplateOk (P : Prob) (k : ℕ) (q : Scal) (i j : ℕ) (A B : ℤ)
    (s st cE : ℕ) (gs : List (List Ln)) (S : List Sg) : Prop where
  segments : S = encR s st cE gs
  scale_ne : A ≠ 0
  st_ge : 2 ≤ st
  mask_lt : s < 2 ^ (P.sec k).N
  exchange_lt : cE < 2 ^ 16
  length_le : gs.length ≤ 63
  lanes : ∀ l ∈ gs, l.length < st ∧ l.length ≤ 32 ∧ ∀ u ∈ l, LaneOk u
  linear : sameL A B (entI s cE gs) (entT (P.relTerms k q 0 i j)) = true

/-- A template that passes the test `relOk` satisfies the conditions of `TemplateOk`. -/
theorem templateOk {P k q i j A B s st cE gs S}
    (h : relOk P k q i j A B s st cE gs S = true) :
    TemplateOk P k q i j A B s st cE gs S := by
  simp only [relOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hS, hA⟩, hst⟩, hs⟩, hE⟩, hlen⟩, hl⟩, hlin⟩ := h
  refine ⟨hS, hA, hst, hs, hE, hlen, ?_, hlin⟩
  intro l hmem
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hl l hmem
  refine ⟨h₁, h₂, fun u hu => ?_⟩
  obtain ⟨⟨⟨⟨h₄, h₅⟩, h₆⟩, h₇⟩, h₈⟩ := h₃ u hu
  exact ⟨h₄, h₅, h₆, h₇, h₈⟩

/-- A digit beyond the packed ones is zero. -/
theorem digit_pack_out {w n i : ℕ} {v : ℕ → ℕ} (hv : ∀ j < n, v j < 2 ^ w) (hi : n ≤ i) :
    digit w (pack w n v) i = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt ((pack_lt hv).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left
      w hi)))]
  exact Nat.zero_mod _

private theorem masked_rows {Y n b : ℕ} (hY : 0 < Y) (hn : n ≤ 32)
    {u : ℕ → ℕ} (hu : ∀ r < n, u r < 2 ^ Y) (hb : b < 2 ^ Y) :
    pack Y n u &&& (ones Y 32 * b) = pack Y n (fun r => u r &&& b) := by
  rw [ones_mul_pack hY 32 b, land_pack Y 32 (pack Y n u) (fun _ => b) (fun _ _ => hb)]
  rw [← pack_extend (w := Y) (m := 32) hn (fun r => u r &&& b)]
  apply pack_congr
  intro r hr
  by_cases h : r < n
  · rw [ite_eq_left h, digit_pack hu h]
  · rw [ite_eq_right h, digit_pack_out hu (by omega), Nat.zero_and]

/-- A sequence with value `z` at index `j` and zero elsewhere. -/
def once (j z : ℕ) (i : ℕ) := if i = j then z else 0

/-- The packing of a sequence with one nonzero value `z` at `j < n` is `z` at the field `j`. -/
theorem pack_once {w n j : ℕ} (h : j < n) (z : ℕ) :
    pack w n (once j z) = z * 2 ^ (w * j) := by
  unfold pack
  conv_rhs => lhs; rw [← show once j z j = z by simp [once]]
  refine sum_eq_single_of_mem (f := fun i => once j z i * 2 ^ (w * i)) j (mem_range.mpr h) (fun i _
      hii => ?_)
  simp [once, hii]

/-- The values of a sequence with one nonzero value below `2 ^ w` are below `2 ^ w`. -/
theorem once_lt {w j z : ℕ} (h : z < 2 ^ w) (i : ℕ) : once j z i < 2 ^ w := by
  unfold once
  split
  · exact h
  · positivity

private theorem rowHead_mul (f c r : ℕ) :
    rowHead f c r = (f + (32 * c + r) * 2 ^ 18) * 2 ^ 128 := by
  unfold rowHead
  rw [show (2 : ℕ) ^ 146 = 2 ^ 18 * 2 ^ 128 by rw [← pow_add]]
  ring

/-- The exponent bytes plus the family and row identifiers of a row of the certificate are below
`2 ^ 175`. -/
theorem row_bound {v : ℕ → ℕ} (hv : ∀ j < 14, v j < 256)
    {f c r : ℕ} (hf : f < 32) (hc : c < NC) (hr : r < 32) :
    bytes v + rowHead f c r < 2 ^ 175 := by
  have h₁ := bytes_lt hv
  have h₂ : 32 * c + r < 2 ^ 18 := by rw [NC_eq] at hc; omega
  unfold rowHead
  omega

private theorem const_bound {J : ℕ} (hJ : J < 32 * 63) {t : ℕ} (ht : t < 32) {u : Ln}
    (hu : LaneOk u) : constI J u t < 2 ^ 191 := by
  have h₁ := hu.up_lt
  have h₂ := hu.co_lt
  unfold constI
  split <;> omega

/-- The packed contents of one relation lane after evaluating the seed factors. -/
def fullI (s J : ℕ) (u : Ln) (t : ℕ) (U D : ℕ → ℕ) (K : ℕ) : ℕ :=
  K + constI J u t +
    (weighted (select (fun j => s.testBit j) u) U +
      weighted (select (fun j => !s.testBit j) u) D)

/-- Weighted sums over the factors inside and outside a set of indices add up to one weighted sum
over all factors. -/
theorem weighted_partition (s : ℕ) (u : Ln) (v w : ℕ → ℕ) :
    weighted (select (fun j => s.testBit j) u) v +
      weighted (select (fun j => !s.testBit j) u) w =
    weighted u.f (fun j => if s.testBit j then v j else w j) := by
  unfold select weighted
  rw [sum_filter_map, sum_filter_map]
  generalize u.f = ws
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_add_add_comm, ih]
    congr 1
    by_cases h : s.testBit p.1 = true
    · simp [h]
    · simp [Bool.eq_false_of_not_eq_true h]

/-- The contents of a relation lane with bounded data are below `2 ^ 191`. -/
theorem fullI_bound {s J t : ℕ} (hJ : J < 32 * 63) (ht : t < 32) {u : Ln} (hu : LaneOk u)
    {U D : ℕ → ℕ} (hU : ∀ j < 14, U j ≤ 7) (hD : ∀ j < 14, D j ≤ 7)
    {K : ℕ} (hK : K < 2 ^ 175) : fullI s J u t U D K < 2 ^ 191 := by
  have hco : weighted u.f (fun j => if s.testBit j then U j else D j) ≤
      7 * (u.f.map Prod.snd).sum := by
    rw [mul_comm, ← weighted_const]
    exact weighted_le fun p hp => by
      split
      · exact hU _ (hu.index_lt _ hp)
      · exact hD _ (hu.index_lt _ hp)
  have h₁ := hu.up_lt
  have h₂ := hu.co_lt
  unfold fullI constI
  rw [weighted_partition]
  split <;> omega

private theorem lane_add {l : List Ln} (x y : ℕ) (f g : Ln → ℕ → ℕ) (i : ℕ) :
    lane l x f i + lane l y g i = lane l (x + y) (fun a j => f a j + g a j) i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [lane]
    by_cases hi : i < l.length
    · simp only [indexed_eq _ _ _ hi]
    · simp only [indexed_none _ _ _ (show l.length ≤ i by omega), add_zero]

private theorem const_pack {l : List Ln} {st J : ℕ} (hlen : l.length < st) (hl : l.length ≤ 32)
    (hJ : J < 32 * 63) (h : ∀ u ∈ l, LaneOk u) :
    pack 192 st (lane l 0 (constI J)) < 2 ^ (192 * st) := by
  have _ := hlen
  apply pack_lt
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i =>
    simp only [lane]
    by_cases hj : i < l.length
    · rw [indexed_eq _ _ _ hj]
      exact (const_bound hJ (by omega) (h _ (List.getElem_mem hj))).trans (by omega)
    · rw [indexed_none _ _ _ (by omega)]
      exact Nat.zero_lt_succ _

/-- The cells of a segment of a chunk are computed by `cellsS` from the words of the chunk. -/
theorem cells_at (a : Dat) (g : ℕ) {S : Sg} (h : a.s[g]? = some S) :
    cells a g = cellsS (2 ^ (192 * a.st * a.n)) a.im (a.U + a.c6 - a.D) a.U a.D S := by
  cases a
  simp only [cells, nth_eq, h, Option.elim_some]
  rfl

private theorem mask_factor_row {l : List Ln} {st : ℕ} (hn : l.length < st) (b : ℕ → Bool)
    (ok : ∀ u ∈ l, LaneOk u) {n : ℕ} (hn' : n ≤ 32)
    (v : ℕ → ℕ → ℕ) (H : ℕ → ℕ)
    (hv : ∀ r < n, ∀ j < 14, v r j ≤ 7)
    (hx : ∀ r < n, bytes (v r) + H r * 2 ^ 128 < 2 ^ 175)
    (hst : 0 < st) :
    (pack (192 * st) n (fun r => bytes (v r) + H r * 2 ^ 128) * encodedFactor b l) &&&
        (ones (192 * st) 32 * pack 192 st (maskI l)) =
      pack (192 * st) n (fun r => pack 192 st (lane l 0 (fun u _ => weighted (select b u) (v r))))
          := by
  have hf := fun u hu => (ok u hu).index_lt
  have hw := fun u hu => (ok u hu).weight_le
  rw [← pack_mul, masked_rows (by omega) hn' _ (pack_lt (fun i _ => maskI_lt l i))]
  · exact pack_congr fun r hr => factor_mask hn b hf hw (hv r hr) _ (hx r hr)
  · intro r hr
    rw [factor_product hn b hf]
    apply pack_lt
    exact fun j _ => lane_factor_lt b hf hw (hv r hr) _ (hx r hr) j

private theorem encI_pack {s st J : ℕ} {l : List Ln} (h : l.length < st) :
    encI s st J l = .I (pack 192 st (lane l 1 (fun _ _ => 1)))
      (ones (192 * st) 32 * pack 192 st (lane l 0 (constI J)))
      (encodedFactor (fun j => s.testBit j) l) (encodedFactor (fun j => !s.testBit j) l)
      (ones (192 * st) 32 * pack 192 st (maskI l)) := by
  rw [lane_pack h, lane_pack h, maskI, lane_pack h]
  simp only [encI, constI, encodedFactor, one_mul, zero_add, Sg.I.injEq, true_and]
  constructor
  · apply congrArg List.sum
    refine List.map_congr_left fun u _ => ?_
    apply congrArg List.sum
    exact List.map_congr_left fun p _ => by
      by_cases h : s.testBit p.1 = true
      · simp [h]
      · simp [Bool.eq_false_of_not_eq_true h]
  · apply congrArg (ones (192 * st) 32 * ·)
    apply congrArg List.sum
    exact List.map_congr_left fun u _ => by split <;> simp_all

private theorem pack_lane_mask {l : List Ln} (st x : ℕ) :
    x * pack 192 st (lane l 1 (fun _ _ => 1)) = pack 192 st (lane l x (fun _ _ => x)) := by
  rw [mul_comm x, ← pack_mul]
  apply pack_congr
  intro i hi
  cases i with
  | zero => simp [lane]
  | succ i =>
    simp only [lane]
    by_cases ht : i < l.length
    · simp only [indexed_eq _ _ _ ht, one_mul]
    · simp only [indexed_none _ _ _ (show l.length ≤ i by omega), zero_mul]

/-- The packed relation segment is the concatenation of its decoded rows. -/
theorem cells_I {a : Dat} {s f c g st J : ℕ} {l : List Ln}
    (hst : st = a.st) (h₂ : 2 ≤ st) (hc : c < NC) (H : Seeds a s f c)
    (hseg : a.s[g]? = some (encI s st J l))
    (hn : l.length < st) (hl : l.length ≤ 32) (hJ : J < 32 * 63) (ok : ∀ u ∈ l, LaneOk u) :
    cells a g = pack (192 * a.st) a.n (fun r => pack 192 a.st
      (lane l (bytes (fun j => 6 + seedU (192 * a.st) s a.U r j -
          seedD (192 * a.st) s a.D r j) + rowHead f c r)
        (fun u t => fullI s J u t (seedU (192 * a.st) s a.U r)
          (seedD (192 * a.st) s a.D r) (bytes (fun j => 6 + seedU (192 * a.st) s a.U r j -
          seedD (192 * a.st) s a.D r j) + rowHead f c r)))) := by
  subst st
  rw [cells_at a g hseg, encI_pack hn]
  let Y := 192 * a.st
  let U := fun r => seedU Y s a.U r
  let D := fun r => seedD Y s a.D r
  let K := fun r => bytes (fun j => 6 + U r j - D r j) + rowHead f c r
  let F := fun r => f + (32 * c + r) * 2 ^ 18
  change (a.U + a.c6 - a.D) * pack 192 a.st (lane l 1 (fun _ _ => 1)) +
        (ones Y 32 * pack 192 a.st (lane l 0 (constI J))) % 2 ^ (Y * a.n) +
        ((a.U * encodedFactor (fun j => s.testBit j) l &&& (ones Y 32 * pack 192 a.st (maskI l))) +
        (a.D * encodedFactor (fun j => !s.testBit j) l &&& (ones Y 32 * pack 192 a.st (maskI l)))) =
        pack Y a.n (fun r => pack 192 a.st (lane l (K r) (fun u t => fullI s J u t (U r) (D r) (K
            r))))
  have hU (r j : ℕ) : U r j ≤ 7 := seedU_le ..
  have hD (r j : ℕ) : D r j ≤ 7 := seedD_le ..
  have hF (r : ℕ) (hr : r < a.n) : bytes (U r) + F r * 2 ^ 128 < 2 ^ 175 := by
    rw [← rowHead_mul]
    exact row_bound (fun j _ => (hU r j).trans_lt (by decide)) H.fam_lt hc (hr.trans_le H.n_le)
  have hG (r : ℕ) : bytes (D r) + 0 * 2 ^ 128 < 2 ^ 175 := by
    rw [zero_mul, add_zero]
    exact (bytes_lt fun j _ => (hD r j).trans_lt (by decide)).trans (by omega)
  have hu : a.U = pack Y a.n (fun r => bytes (U r) + F r * 2 ^ 128) := by
    rw [H.u_eq]
    exact pack_congr fun r _ => by rw [← rowHead_mul f c r]
  have hd : a.D = pack Y a.n (fun r => bytes (D r) + 0 * 2 ^ 128) := by
    rw [H.d_eq]
    exact pack_congr fun r _ => by simp [D, Y]
  have hk : a.U + a.c6 - a.D = pack Y a.n K := H.k_eq
  rw [hk, ← pack_mul, ones_mul_pack (show 0 < Y by dsimp [Y]; omega),
    pack_cut H.n_le _ (fun _ _ => const_pack hn hl hJ ok), hu, hd,
    mask_factor_row hn _ ok H.n_le U F (fun r _ j _ => hU r j) hF (by omega),
    mask_factor_row hn _ ok H.n_le D (fun _ => 0) (fun r _ j _ => hD r j) (fun r _ => hG r) (by
        omega)]
  dsimp only [Y]
  simp only [← pack_add]
  apply pack_congr
  intro r hr
  rw [pack_lane_mask]
  simp only [← pack_add]
  apply pack_congr
  intro t ht
  simp only [lane_add, add_zero, fullI]

/-- The fixed fields for the extra term multiplied by `-(d - 4)`. -/
def Econst (cE : ℕ) := digs (2 ^ 14 - 1) 2 + (16 * 63 * 4 + 2) * 2 ^ 133 + cE

/-- Each active row of a dimension segment contains one encoded term. -/
theorem cells_E {a : Dat} {s f c g cE : ℕ} (hst : 2 ≤ a.st) (hc : c < NC)
    (hE : cE < 2 ^ 16) (H : Seeds a s f c) (hseg : a.s[g]? = some (encE a.st cE)) :
    cells a g = pack (192 * a.st) a.n (fun r => pack 192 a.st
      (once 1 (bytes (fun j => 6 + seedU (192 * a.st) s a.U r j -
          seedD (192 * a.st) s a.D r j) + rowHead f c r + Econst cE))) := by
  have _ := hc
  rw [cells_at a g hseg]
  let Y := 192 * a.st
  change (a.U + a.c6 - a.D) <<< 192 + (ones Y 32 * (Econst cE * 2 ^ 192)) % 2 ^ (Y * a.n) = _
  have hC : Econst cE < 2 ^ 192 := by
    have hb := bytes_lt (a := fun _ => 2) (by decide)
    unfold Econst
    rw [full_digs]
    omega
  rw [Nat.shiftLeft_eq, H.k_eq, ← pack_mul, ones_mul_pack (show 0 < Y by dsimp [Y]; omega)]
  have hOnce (z : ℕ) : pack 192 a.st (once 1 z) = z * 2 ^ 192 := by
    simpa only [Nat.mul_one] using pack_once (w := 192) (show 1 < a.st by omega) z
  rw [← hOnce (Econst cE)]
  dsimp only [Y]
  rw [pack_cut H.n_le _ (fun _ _ => pack_lt (fun i _ => once_lt hC i)), ← pack_add]
  apply pack_congr
  intro r hr
  rw [hOnce, ← add_mul, hOnce]

end QED.FourLoop.GroupV.Relations.RelationRowProof
