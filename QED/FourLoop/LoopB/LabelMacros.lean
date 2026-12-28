/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelNullTerm
public import QED.FourLoop.LoopB.LabelSharedTwo

/-!
# Certificates which share combinations with the value zero

Many certificates use the same combinations of relations. Such a combination is a block of the
shared tables. It is proved once to be null, and then every certificate may use it as a block, with
a multiplier in `x`. Here the blocks of a certificate may have any numbers in the shared list.

* `infsAt`: what the test of the rows needs of the templates. A row for a block may have any block;
* `BlockIs`: the template of a block is a given combination. This follows from `blockSrcOk` for a
  written combination, and from `nullSrcOk` for `nullSideAt`, which is read off from the terms;
* `AtTests`: the tests of one certificate, with the list `v` of the numbers and the multipliers of
  its blocks;
* `AtTests.reducesIn`: **the reduction**, with a remainder of labels which satisfy a condition;
* `NullCert`, `NullCert.Ok`: a certificate without remainder for one combination, which uses only
  combinations with smaller numbers;
* `null_of_certs`: **all combinations of a list of such certificates are null**;
* `AtTests.reducesIn_drop`: **the reduction of a certificate which uses null combinations**. They do
  not occur in the conclusion.
-/

@[expose] public section

noncomputable section

open Finset
open QED.Algebra.RowCert hiding Tab
open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Move moveAt shiftDigs Chg)

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert (Tab)

/-! ### Templates and blocks -/

/-- What the test of the rows needs of the template. The rows from `n₀` on may belong to blocks. -/
def Src.infAt (p : PTab) (t : MTab) (n₀ : Nat) (x : Src) : Inf :=
  Src.rec (motive := fun _ => Inf) .nil (fun r q n c w => (Src.ip r q n c w).inf p t n₀ (nat_lit 0))
    (fun j q n => (Src.mv j q n).inf p t n₀ (nat_lit 0))
    (fun _ _ _ w => .mk (fun κ j => cif Nat.beq κ (nat_lit 0) then Nat.ble n₀ j else false)
      (fun _ => nat_lit 0) fun _ => w) x

/-- The templates with a number below `nO`. -/
def infsAt (p : PTab) (t : MTab) (n₀ nO : Nat) (src : Nat → Src) (o : Nat) : Inf :=
  cif Nat.blt o nO then (src o).infAt p t n₀ else .nil

variable {P : QED.Algebra.RowCert.Box} {fr : Bool} {p : PTab} {t : MTab} {look : ℕ → Term}
  {src : ℕ → Src} {zero : ℕ → Bool} {nT nR nB nO : ℕ}

/-- **The block `i` of the shared list is the combination `s`.** -/
def BlockIs (P : QED.Algebra.RowCert.Box) (look : ℕ → Term) (src : ℕ → Src) (nR i : ℕ) (s : Side) :
    Prop :=
  ∃ q n w, src (nR + i) = .bk i q n w ∧ IsTpl P look (nR + i) q n (fun _ => 0) (fun _ => w)
    (fun κ => κ = 0) fun _ => sideF s

theorem blockIs_of_src (box : P.ok = true) {i : ℕ} {s : Side}
    (h : blockSrcOk P look src nR i s = true) : BlockIs P look src nR i s := by
  obtain ⟨q, n, w, h1, h2⟩ := blockSrcOk_spec h
  exact ⟨q, n, w, h1, (sideOk_sound box h2).2.2⟩

/-- **The combination which is stored as the block `i`**, for a box with the digits of the table. -/
def nullSideAt (P : QED.Algebra.RowCert.Box) (look : ℕ → Term) (src : ℕ → Src) (nR i : ℕ) : Side :=
  Src.rec (motive := fun _ => Side) [] (fun _ _ _ _ _ => []) (fun _ _ _ => [])
    (fun _ q n _ => termSide P look (nR + i) q n) (src (nR + i))

/-- The test of the terms of this combination, with the mask `M`. -/
def nullSrcOk (P : QED.Algebra.RowCert.Box) (zero : ℕ → Bool) (M : ℕ) (look : ℕ → Term)
    (src : ℕ → Src) (nR i : ℕ) : Bool :=
  Src.rec (motive := fun _ => Bool) false (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun i' q n w => cif Nat.beq i' i then termsRun P zero M look (Nat.add nR i) q n w else false)
    (src (Nat.add nR i))

theorem nullSrcOk_sound (box : P.ok = true) {c M i : ℕ} (hM : capOk P c M = true)
    (h : nullSrcOk P zero M look src nR i = true) :
    BlockIs P look src nR i (nullSideAt P look src nR i) ∧
      (∀ u ∈ nullSideAt P look src nR i, zero u.1 = false) ∧
        ∀ u ∈ nullSideAt P look src nR i, ∀ v ∈ u.2, v.2.1 ≤ 1 := by
  rw [nullSrcOk] at h
  rw [nullSideAt]
  cases hx : src (nR + i) with
  | bk i' q n w =>
    have hx' : src (Nat.add nR i) = .bk i' q n w := hx
    rw [hx'] at h
    obtain ⟨h1, h⟩ := of_cif h
    obtain rfl : i' = i := Nat.eq_of_beq_eq_true h1
    obtain ⟨-, h2, h3⟩ := termsRun_sound box hM h
    exact ⟨⟨q, n, w, hx, h2⟩, h3⟩
  | _ =>
    have hx' := hx
    change src (Nat.add nR i) = _ at hx'
    rw [hx'] at h
    exact absurd h Bool.false_ne_true

/-! ### The reduction -/

/-- **With these tests the certificate proves a reduction**, for blocks with any numbers. The list
`v` has the number of each block in the shared list and its multiplier, and `s k` is the block with
the number `k`. The other hypotheses are those of `reducesBy_of_sources`. -/
theorem reducesBy_of_blocks {T₀ : Tab} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (box : P.ok = true) {B : QED.Algebra.RowCert.Box} {c : Cfg}
    (mul : ∀ g, IsMul P (c.norm g) (B.pol g)) {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (test : LabelTest P B ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m R20 isZ D)
    (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' : ℕ}
    {n : ℕ} {s : ℕ → Side} {v : List (ℕ × ℕ)}
    (hv : (List.range m).flatMap l = v.map fun b => (b.2, s b.1)) (count : N = n + v.length)
    (rows : ∀ j < N, ByLabel.RowGood c (infsAt p t n nO fun o => L.at dL (2 ^ d' / 2) o) j
      (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infsAt p t n nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : blocksAt c (R.at dR tr) nR v n = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, BlockIs P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i)) (room : ∀ b ∈ v, b.1 < nB)
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.checkBy (ByLabel.act P.cfg R dR tr T dT) isZ
      (ByLabel.zeroR zero) ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesIn B ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14))
      (fun L => RemS ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m L ∧ D L ∧ Listed R20 K ls L)
      l m := by
  set S := (Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14) with hS
  set src : ℕ → Src := fun o => L.at dL (2 ^ d' / 2) o with hsrc
  set look : ℕ → Term := fun x => T.at dT 2048 x with hlook
  obtain ⟨s1, s2⟩ := srcsOk_sound dL srcs
  have hlen : ((List.range m).flatMap l).length = v.length := by rw [hv, List.length_map]
  have hinf {o : ℕ} (ho : o < nO) : infsAt p t n nO src o = (src o).infAt p t n := by
    have h : Nat.blt o nO = true := Nat.ble_eq_true_of_le ho
    rw [infsAt, rec_eq, ite_eq_left h]
  have hinf' {o : ℕ} (ho : ¬ o < nO) : infsAt p t n nO src o = .nil := by
    have h : ¬ Nat.blt o nO = true := fun h => ho (Nat.le_of_ble_eq_true h)
    rw [infsAt, rec_eq, ite_eq_right h]
  -- the relations and the blocks
  have key : ∀ o < nO, IsTpl P look o (src o).q (src o).n ((src o).infAt p t n).img
        ((src o).infAt p t n).ws (fun κ => ∃ j, ((src o).infAt p t n).ok κ j = true)
        ((src o).F S s) ∧
      ∀ κ j, ((src o).infAt p t n).ok κ j = true → κ < 2 ^ 62 ∧
        ((src o).infAt p t n).img κ < 2 ^ 62 ∧
          (j < n → ∃ r, S.ok r κ = true ∧ (src o).F S s κ = relF S r κ) := by
    intro o ho
    obtain ⟨-, h1⟩ := s1 o ho
    change (match src o with
      | .nil => False
      | .ip r q n c w => ∃ ok tm, partAt p r = .mk ok tm ∧
          partOk fr (16 ^ 14) look o q n c w tm = true
      | .mv j q n => o < 2 ^ 20 ∧ ∃ M l, moveAt t j = .mk M l ∧
          l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F (q + n) q = true
      | .bk i _ _ _ => o = nR + i ∧ i < nB) at h1
    cases hx : src o with
    | nil => rw [hx] at h1; exact absurd h1 id
    | ip r q n' c w =>
      rw [hx] at h1
      obtain ⟨ok, tm, h2, h3⟩ := h1
      exact srcSpec_ip (n := n) (i₀ := 0) box free parts h2 h3
    | mv j q n' =>
      rw [hx] at h1
      obtain ⟨h2, M, l', h3, h4⟩ := h1
      exact srcSpec_mv (p := p) (n := n) (i₀ := 0) moves h2 h3 h4
    | bk i q n' w =>
      rw [hx] at h1
      obtain ⟨rfl, h2⟩ := h1
      obtain ⟨q', n'', w', e, h3⟩ := sides i h2
      obtain ⟨-, rfl, rfl, rfl⟩ := Src.bk.inj (hx.symm.trans e)
      have hk {κ j : ℕ} (h : ((Src.bk i q n' w).infAt p t n).ok κ j = true) : κ = 0 ∧ n ≤ j := by
        obtain ⟨h5, h6⟩ := of_cif h
        exact ⟨Nat.eq_of_beq_eq_true h5, Nat.le_of_ble_eq_true h6⟩
      refine ⟨isTpl_mono h3 fun κ ⟨_, hκ⟩ => (hk hκ).1, fun κ j hκ => ⟨?_, ?_, fun hj => ?_⟩⟩
      · rw [(hk hκ).1]
        norm_num
      · exact (by norm_num : (0 : ℕ) < 2 ^ 62)
      · exact absurd (hk hκ).2 (not_le.2 hj)
  refine reduces_of_label_blocks (nO := nO) (q := fun o => (src o).q) (k := fun o => (src o).n)
    (F := fun o => (src o).F S s) (u := fun i => nR + (v.getD i (0, 0)).1) mul test
    (by rw [hlen]; exact count) rows weight (fun i hi => ?_)
    (ByLabel.termsOk_sound noTerm terms) (fun o ho => ⟨(s1 o ho).1, ?_⟩) s2 ?_ ?_ ?_ run start stop
    total
  · have hi' : i < v.length := hlen ▸ hi
    obtain ⟨h1, h2⟩ := blocksAt_sound blocks i hi'
    refine ⟨by rw [h1, List.getD_eq_getElem _ _ hi'], ?_⟩
    rw [← h2]
    simp only [hv, List.getElem_map]
  · rw [hinf ho]
    exact (key o ho).1
  · intro o κ j h
    by_cases ho : o < nO
    · rw [hinf ho] at h ⊢
      exact ⟨ho, ((key o ho).2 κ j h).1, ((key o ho).2 κ j h).2.1⟩
    · rw [hinf' ho] at h
      exact absurd h Bool.false_ne_true
  · intro o κ j hj h
    by_cases ho : o < nO
    · rw [hinf ho] at h
      exact ((key o ho).2 κ j h).2.2 hj
    · rw [hinf' ho] at h
      exact absurd h Bool.false_ne_true
  · intro i hi κ _
    have hi' : i < v.length := hlen ▸ hi
    obtain ⟨q, n', w, h3, -⟩ := sides _ (room _ (List.getElem_mem hi'))
    have h4 : ((List.range m).flatMap l)[i] = (v[i].2, s v[i].1) := by
      simp only [hv, List.getElem_map]
    rw [List.getD_eq_getElem _ _ hi', h3, Src.F, h4]
    exact (blockF_single B _ _).symm

end QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumberB

open QED.FourLoop.LoopB.Families

/-! ### The tests of one certificate -/

variable {P : QED.Algebra.RowCert.Box} {fr : Bool} {p : PTab} {t : MTab} {T : BT Term}
  {dT : B32 (B8 Term)} {L : BT Src} {dL : B32 (B8 Src)} {dS nT nR nB nO : ℕ}

/-- **The tests of one certificate over shared tables**, without `d` in the multipliers. It has `n`
rows for relations and one for each block, `rows` in all. The list `v` has the number of each block
in the shared list and its multiplier. A label of the remainder satisfies `u`. -/
structure AtTests (u : ℕ → Bool) (P : QED.Algebra.RowCert.Box) (p : PTab) (t : MTab) (T : BT Term)
    (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src)) (dS nR nO : ℕ) (v : List (ℕ × ℕ))
    (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (d n rows Wt A : ℕ)
    (cuts : List (ℕ × ℕ)) : Prop where
  /-- The box has two orders in `d - 4`. -/
  two : P.E = 2
  /-- The table of rows, joined from its parts by `RowsPart.nd`. -/
  rowPart : RowsPart P.cfgFree (infsAt p t n nO fun o => L.at dL (2 ^ dS / 2) o) rows dR R d 0 0 Wt
  /-- The table of rows has room for all rows. -/
  rowSize : Nat.ble rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) = true
  /-- The number of the rows. -/
  count : Nat.beq rows (Nat.add n v.length) = true
  /-- The rows of the blocks. -/
  blocks : blocksAt P.cfgFree (fun j => R.at dR (2 ^ d / 2) j) nR v n = true
  /-- The pieces of the labels, one for each cut. -/
  labels : PiecesOf (fun A B W ls => checkBy (act P.cfg R dR (2 ^ d / 2) T dT)
    (zeroBy P.cfg.isZ P.free.cfg.isZ (zeroR u)) (zeroR zeroLab) ((rows + 1) * 2 ^ 20) A B W ls =
      true) A cuts
  /-- The comparison for the whole certificate. -/
  cut : cutsOk P A cuts Wt = true

/-- What is known of the blocks of the shared list: the block `i` is the combination `s i`, whose
coefficients have at most the degree one in `d`. -/
structure SidesAre (P : QED.Algebra.RowCert.Box) (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src)
    (dL : B32 (B8 Src)) (dS nR nB : ℕ) (s : ℕ → Side) : Prop where
  /-- The combinations. -/
  is : ∀ i < nB, BlockIs P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ dS / 2) o) nR i (s i)
  /-- The degrees. -/
  deg : ∀ i < nB, ∀ u ∈ s i, ∀ v ∈ u.2, v.2.1 ≤ 1

variable {u : ℕ → Bool} {v : List (ℕ × ℕ)} {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)}
  {d n rows Wt A : ℕ} {cuts : List (ℕ × ℕ)} {s : ℕ → Side} {T₀ : QED.Algebra.RowCert.Tab}

/-- **The reduction of one certificate**, for the blocks of the list `v`. -/
theorem AtTests.reducesIn (h : AtTests u P p t T dT L dL dS nR nO v R dR d n rows Wt A cuts)
    (hs : SharedTests p t fr T dT L dL dS nT nR nB nO) (ha : SidesAre P T dT L dL dS nR nB s)
    (room : ∀ b ∈ v, b.1 < nB) (free : fr = true → P.D + 1 ≤ P.S) (parts : p.Of T₀)
    (moves : MovesGood P (sys (.nd T₀ (t.tab 56))) t) {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (hl : (List.range m).flatMap l = v.map fun b => (b.2, s b.1)) :
    ReducesIn P.free (sys (.nd T₀ (t.tab 56))) (fun L => u L = true) l m := by
  obtain ⟨box, K, b, W, ls, run, start, stop, total⟩ := h.labels.exists_run h.cut
  obtain ⟨r1, r2⟩ := rows_of_part h.rowPart h.rowSize
  have deg : degOk ((List.range m).flatMap l) = true := by
    rw [hl, degOk, List.all_eq_true]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    refine List.all_eq_true.2 fun w hw => List.all_eq_true.2 fun z hz => Nat.ble_eq_true_of_le ?_
    exact ha.deg b.1 (room b hb) w hw z hz
  exact (reducesBy_of_blocks box (IsMul.norm_free box) (labelTest_two box h.two deg u) free parts
    moves hs.noTerm hl (Nat.eq_of_beq_eq_true h.count) r1 r2 h.blocks hs.terms hs.srcs ha.is room
    run start stop total).mono fun _ h => h.2.1

/-- **The reduction of one certificate which uses null combinations.** Its own blocks are `v`, and
`w` are the null combinations, which do not occur in the conclusion. -/
theorem AtTests.reducesIn_drop {w : List (ℕ × ℕ)}
    (h : AtTests u P p t T dT L dL dS nR nO (v ++ w) R dR d n rows Wt A cuts)
    (hs : SharedTests p t fr T dT L dL dS nT nR nB nO) (ha : SidesAre P T dT L dL dS nR nB s)
    (room : ∀ b ∈ v ++ w, b.1 < nB) (free : fr = true → P.D + 1 ≤ P.S) (parts : p.Of T₀)
    (moves : MovesGood P (sys (.nd T₀ (t.tab 56))) t) {l : ℕ → List (ℕ × Side)}
    (hl : l 0 = v.map fun b => (b.2, s b.1))
    (hw : ∀ b ∈ w, Null P.free (sys (.nd T₀ (t.tab 56))) (s b.1)) :
    ReducesIn P.free (sys (.nd T₀ (t.tab 56))) (fun L => u L = true) l 1 := by
  refine ReducesIn.drop (z := fun _ => w.map fun b => (b.2, s b.1))
    (h.reducesIn hs ha room free parts moves ?_) fun _ _ b hb => ?_
  · rw [List.range_one, List.flatMap_singleton, hl, List.map_append]
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact hw b' hb'

/-! ### Null combinations -/

/-- The multiplier `g` is a constant which is not zero. -/
def constWord (P : QED.Algebra.RowCert.Box) (g : ℕ) : Bool :=
  (List.range P.D).all fun i => Bool.xor (Nat.beq i 0) (Nat.beq
    (g / T64 / 2 ^ (P.W * i) % 2 ^ P.H) (2 ^ (P.H - 1)))

theorem constWord_sound (box : P.ok = true) {g : ℕ} (h : constWord P g = true) :
    ∃ c : ℤ, c ≠ 0 ∧ P.free.pol g = (c : Pol2) := by
  have hD : 1 ≤ P.D := (Box.dims box).2.2.2.1
  have h1 (i : ℕ) (hi : i < P.D) := List.all_eq_true.1 h i (List.mem_range.2 hi)
  have e (i : ℕ) : P.free.digit g i 0 =
      ((g / T64 / 2 ^ (P.W * i) % 2 ^ P.H : ℕ) : ℤ) - (2 ^ (P.H - 1) : ℕ) := by
    simp [Box.digit, Box.free]
  refine ⟨P.free.digit g 0 0, fun h0 => ?_, ?_⟩
  · have h2 := h1 0 hD
    rw [e, sub_eq_zero, Nat.cast_inj] at h0
    rw [h0] at h2
    simp at h2
  · have h3 : ∑ i ∈ range P.D, Polynomial.monomial i (P.free.digit g i 0) =
        Polynomial.monomial 0 (P.free.digit g 0 0) := by
      refine sum_eq_single_of_mem 0 (mem_range.2 hD) fun i hi hi' => ?_
      have h2 := h1 i (mem_range.1 hi)
      have h4 : Nat.beq i 0 = false := Bool.eq_false_iff.2 fun h => hi' (Nat.eq_of_beq_eq_true h)
      rw [h4, Bool.false_xor] at h2
      rw [e, Nat.eq_of_beq_eq_true h2, sub_self, Polynomial.monomial_zero_right]
    have h5 : P.free.pol g = Polynomial.monomial 0
        (∑ i ∈ range P.D, Polynomial.monomial i (P.free.digit g i 0)) := by
      rw [Box.pol]
      exact sum_range_one _
    rw [h5, h3]
    simp

/-- **A certificate that a combination is null.** The multiplier `g` of the combination is a
constant, and `w` has the numbers and the multipliers of the other null combinations in use. The
other data are those of `SysCert`. -/
structure NullCert where
  g : ℕ
  w : List (ℕ × ℕ)
  R : BT ByLabel.Row
  dR : B32 (B8 ByLabel.Row)
  d : ℕ
  n : ℕ
  rows : ℕ
  Wt : ℕ
  A : ℕ
  cuts : List (ℕ × ℕ)

/-- **The tests of the certificate for the block `k`.** The null combinations have the numbers from
`f₀` on, and only combinations with smaller numbers than `k` are used. No label has a remainder. -/
structure NullCert.Ok (c : NullCert) (P : QED.Algebra.RowCert.Box) (p : PTab) (t : MTab)
    (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src)) (dS nR nO f₀ k : ℕ) :
    Prop where
  /-- The multiplier of the combination. -/
  const : constWord P c.g = true
  /-- The combinations in use have smaller numbers. -/
  used : (c.w.all fun b => Nat.ble f₀ b.1 && Nat.blt b.1 k) = true
  /-- The tests of the certificate. -/
  tests : AtTests (fun _ => false) P p t T dT L dL dS nR nO ((k, c.g) :: c.w) c.R c.dR c.d c.n
    c.rows c.Wt c.A c.cuts

/-- **All combinations of a list of certificates are null.** They are the last blocks of the shared
list, from the number `f₀` on, and the certificate `i` belongs to the block `f₀ + i`. -/
theorem null_of_certs {cs : List NullCert} {f₀ : ℕ}
    (h : ∀ (i : ℕ) (hi : i < cs.length), (cs[i]).Ok P p t T dT L dL dS nR nO f₀ (f₀ + i))
    (hs : SharedTests p t fr T dT L dL dS nT nR nB nO) (ha : SidesAre P T dT L dL dS nR nB s)
    (hN : f₀ + cs.length ≤ nB) (free : fr = true → P.D + 1 ≤ P.S) (parts : p.Of T₀)
    (moves : MovesGood P (sys (.nd T₀ (t.tab 56))) t)
    (hz : ∀ i < cs.length, ∀ u ∈ s (f₀ + i), zeroLab u.1 = false) :
    ∀ i < cs.length, Null P.free (sys (.nd T₀ (t.tab 56))) (s (f₀ + i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := h i hi
    have h4 : ∀ b ∈ (cs[i]).w, f₀ ≤ b.1 ∧ b.1 < f₀ + i := fun b hb => by
      have h5 := List.all_eq_true.1 h2 b hb
      rw [Bool.and_eq_true] at h5
      exact ⟨Nat.le_of_ble_eq_true h5.1, Nat.blt_eq.mp h5.2⟩
    obtain ⟨c, hc, hg⟩ := constWord_sound (h3.labels.exists_run h3.cut).1 h1
    have h6 := h3.reducesIn hs ha (fun b hb => (List.mem_cons.1 hb).elim
      (fun e => by rw [e]; change f₀ + i < nB; omega) fun hb => by have := h4 b hb; omega) free
      parts moves (l := fun _ => ((cs[i]).g, s (f₀ + i)) :: (cs[i]).w.map fun b => (b.2, s b.1))
      (m := 1) (by rw [List.range_one, List.flatMap_singleton, List.map_cons])
    refine (h6.mono fun _ h => absurd h Bool.false_ne_true).null hg hc (hz i hi) fun b hb => ?_
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨h7, h8⟩ := h4 b' hb'
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h7
    change Null _ _ (s b'.1)
    rw [hj]
    exact ih j (by omega) (by omega)

/-- The combinations of the shared list: the written ones `s` below `f₀`, and then those which are
read off from the terms. -/
def sidesFrom (P : QED.Algebra.RowCert.Box) (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src)
    (dL : B32 (B8 Src)) (dS nR f₀ : ℕ) (s : ℕ → Side) (i : ℕ) : Side :=
  if i < f₀ then s i else
    nullSideAt P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ dS / 2) o) nR i

/-- **The blocks from their tests.** The written ones are compared, and the others, from the number
`f₀` on, are tested by `nullSrcOk` with one mask. -/
theorem sidesAre_of {f₀ c M : ℕ} (box : P.ok = true) (hM : capOk P c M = true)
    (h1 : ∀ i < f₀, blockSrcOk P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ dS / 2) o) nR i
      (s i) = true) (h2 : ∀ i < f₀, ∀ u ∈ s i, ∀ v ∈ u.2, v.2.1 ≤ 1)
    (h3 : ∀ i < nB, f₀ ≤ i → nullSrcOk P zeroLab M (fun x => T.at dT 2048 x)
      (fun o => L.at dL (2 ^ dS / 2) o) nR i = true) :
    SidesAre P T dT L dL dS nR nB (sidesFrom P T dT L dL dS nR f₀ s) ∧
      ∀ i < nB, f₀ ≤ i → ∀ u ∈ sidesFrom P T dT L dL dS nR f₀ s i, zeroLab u.1 = false := by
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi hf => ?_⟩
  · by_cases hf : i < f₀
    · rw [sidesFrom, ite_eq_left hf]
      exact blockIs_of_src box (h1 i hf)
    · rw [sidesFrom, ite_eq_right hf]
      exact (nullSrcOk_sound box hM (h3 i hi (not_lt.1 hf))).1
  · by_cases hf : i < f₀
    · rw [sidesFrom, ite_eq_left hf]
      exact h2 i hf
    · rw [sidesFrom, ite_eq_right hf]
      exact (nullSrcOk_sound box hM (h3 i hi (not_lt.1 hf))).2.2
  · rw [sidesFrom, ite_eq_right (not_lt.2 hf)]
    exact (nullSrcOk_sound box hM (h3 i hi hf)).2.1

end QED.FourLoop.LoopB.NumberB

end
