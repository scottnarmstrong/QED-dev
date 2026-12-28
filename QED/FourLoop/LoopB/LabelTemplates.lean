/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MoveTest
public import QED.Algebra.RowCert.LabelParts

/-!
# The list of the templates of a certificate by labels

Every template of a certificate by labels has an entry `Src` in a table, which says where it comes
from: a relation of integration by parts, a move, or a block of the target. The relations and the
moves are not stored a second time. The entry has only their number in the table of relations
(`PTab`) or in the table of moves (`MTab`).

* `Src.inf`: what the test of the rows needs of a template;
* `srcsOk`: the test of the list, which compares the terms of all relations and moves;
* `blockSrcOk`: the comparison of one block, which may be done in another file;
* `reducesBy_of_sources`: the same for any test of the sums, and for multipliers of another box;
* `reducesIn_of_sources`: the same with the labels of the remainder in the lists of the labels;
* `reduces_of_sources`: **with these tests the certificate proves a reduction** for the table
  `Tab.nd T (t.tab 56)`, where `T` has the relations of integration by parts.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open Finset
open QED.Algebra.RowCert
open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel (Term R0 R20 Digs Inf Labs partOk sideOk wDigs)
open QED.DimReg.GaussCert hiding Tab

/-! ### Functions for the kernel -/

noncomputable section

/-- A table of relations of integration by parts, with the condition on the seed and the list of
the terms. -/
inductive PTab where
  /-- No relation. -/
  | nil
  /-- A relation. -/
  | leaf (ok : Nat → Bool) (t : List Tm)
  /-- The relations with an even and with an odd number. -/
  | nd (l r : PTab)

/-- A relation of integration by parts, or nothing. -/
inductive PRel where
  /-- Nothing. -/
  | nil
  /-- The condition on the seed and the terms. -/
  | mk (ok : Nat → Bool) (t : List Tm)

/-- The relation with the number `r`. -/
def partAt (p : PTab) : Nat → PRel :=
  PTab.rec (motive := fun _ => Nat → PRel) (fun _ => .nil) (fun ok t _ => .mk ok t)
    (fun _ _ => halfAt) p

/-- Where a template comes from. It has the `n` terms with the numbers `q, q + 1, …`. -/
inductive Src where
  /-- No template. -/
  | nil
  /-- The relation `r` of integration by parts. There are `c` terms with the weight one, and `w`
  counts the others for each digit. -/
  | ip (r q n c : Nat) (w : Digs)
  /-- The move `j`. -/
  | mv (j q n : Nat)
  /-- The block `i` of the target, with the weight `w`. -/
  | bk (i q n w : Nat)

/-- What the test of the rows needs of the template. The blocks of the certificate are the blocks
`i₀, i₀ + 1, …` of the list, and the row of the block `i` is `n₀ + (i - i₀)`. -/
def Src.inf (p : PTab) (t : MTab) (n₀ i₀ : Nat) (x : Src) : Inf :=
  Src.rec (motive := fun _ => Inf) .nil
    (fun r _ _ c w => PRel.rec (motive := fun _ => Inf) .nil
      (fun ok _ => .mk (fun κ _ => ok κ) (fun κ => κ) (wDigs c w)) (partAt p r))
    (fun j _ n => Move.rec (motive := fun _ => Inf) .nil
      (fun M l => .mk (fun κ _ => l.c.ok (nat_lit 56) κ)
        (fun κ => Nat.sub (shiftDigs M.C κ M.G) (nat_lit 72057594037927936)) fun _ => n)
      (moveAt t j))
    (fun i _ _ w => .mk (fun κ j => cif Nat.beq κ (nat_lit 0) then
        cif Nat.ble n₀ j then Nat.beq (Nat.add j i₀) (Nat.add n₀ i) else false else false)
      (fun _ => nat_lit 0) fun _ => w) x

/-- The templates with a number below `nO`. -/
def infs (p : PTab) (t : MTab) (n₀ i₀ nO : Nat) (src : Nat → Src) (o : Nat) : Inf :=
  cif Nat.blt o nO then (src o).inf p t n₀ i₀ else .nil

/-- **The test of the template `o`**, which adds the number of its terms. The condition `fr` is
true if the relations are those for every `t`. There are `nT` terms and `nB` blocks, and the first
block has the template `nR`. The terms of a block are not compared here. -/
def srcRun (fr : Bool) (p : PTab) (t : MTab) (look : Nat → Term)
    (nT nR nB : Nat) (x : Src) (K : Kt) : Kt := fun o s =>
  Src.rec (motive := fun _ => Bool) false
    (fun r q n c w => cif Nat.ble (Nat.add q n) nT then
      PRel.rec (motive := fun _ => Bool) false (fun _ tm =>
        cif partOk fr (nat_lit 72057594037927936) look o q n c w tm then
          K (Nat.succ o) (Nat.add s n) else false) (partAt p r) else false)
    (fun j q n => cif Nat.ble (Nat.add q n) nT then
      cif Nat.blt o (nat_lit 1048576) then
        Move.rec (motive := fun _ => Bool) false (fun M l => force (Nat.add q n) fun q₁ =>
          force (Nat.mul (Nat.sub (nat_lit 1048576) o) R0) fun b =>
            cif l.run look b (nat_lit 72057594037927936) M.F q₁ q then
              K (Nat.succ o) (Nat.add s n) else false) (moveAt t j) else false else false)
    (fun i q n _ => cif Nat.ble (Nat.add q n) nT then
      cif Nat.beq o (Nat.add nR i) then
        cif Nat.blt i nB then K (Nat.succ o) (Nat.add s n) else false else false else false) x

/-- **The test of the list of the templates**, which has `nO` entries and the depth `d`. -/
def srcsOk (fr : Bool) (p : PTab) (t : MTab) (look : Nat → Term)
    (nT nR nB : Nat) (l : BT Src) (d nO : Nat) : Bool :=
  cif Nat.ble nO (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) then
    l.run (entryRun (srcRun fr p t look nT nR nB) (fun _ => true) nO) nO d
      (fun _ s => Nat.beq s nT) (nat_lit 0) (nat_lit 0) else false

/-- **The test of the block `i`**: its template is the whole list `s`. -/
def blockSrcOk (P : QED.Algebra.RowCert.Box) (look : Nat → Term) (src : Nat → Src) (nR i : Nat)
    (s : Side) : Bool :=
  Src.rec (motive := fun _ => Bool) false (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun i' q n w => cif Nat.beq i' i then sideOk P look (Nat.add nR i) q n w s else false)
    (src (Nat.add nR i))

end

/-! ### The relations of integration by parts -/

/-- The table `p` has the relations of `T`. -/
def PTab.Of : PTab → Tab → Prop
  | .nil, _ => True
  | .leaf ok t, .leaf ok' T => ok = ok' ∧ (∀ κ, ok κ = true → κ < 2 ^ 62) ∧
      ∀ κ, T κ = Tpl.body (digK κ) t
  | .nd l r, .nd l' r' => l.Of l' ∧ r.Of r'
  | _, _ => False

theorem PTab.Of.spec {ok : ℕ → Bool} {tm : List Tm} : ∀ {p : PTab} {T : Tab} {r : ℕ}, p.Of T →
    partAt p r = .mk ok tm → T.cond r = ok ∧ (∀ κ, ok κ = true → κ < 2 ^ 62) ∧
      ∀ κ, T.terms r κ = Tpl.body (digK κ) tm
  | .nil, _, _, _, h => PRel.noConfusion h
  | .leaf ok' t, .leaf ok'' T, r, h0, h => by
    obtain ⟨rfl, rfl⟩ := PRel.mk.inj h
    exact ⟨h0.1.symm, h0.2.1, h0.2.2⟩
  | .nd l r, .nd l' r', j, h0, h => by
    have h : halfAt (partAt l) (partAt r) j = .mk ok tm := h
    rw [nd_terms, nd_cond]
    rw [halfAt_eq] at h ⊢
    rw [halfAt_eq]
    split_ifs at h ⊢
    · exact PTab.Of.spec h0.1 h
    · exact PTab.Of.spec h0.2 h
  | .leaf _ _, .nil, _, h0, _ => absurd h0 id
  | .leaf _ _, .nd _ _, _, h0, _ => absurd h0 id
  | .nd _ _, .nil, _, h0, _ => absurd h0 id
  | .nd _ _, .leaf _ _, _, h0, _ => absurd h0 id

/-! ### What the tests give -/

/-- The first term. -/
def Src.q : Src → ℕ
  | .nil => 0
  | .ip _ q _ _ _ => q
  | .mv _ q _ => q
  | .bk _ q _ _ => q

/-- The number of the terms. -/
def Src.n : Src → ℕ
  | .nil => 0
  | .ip _ _ n _ _ => n
  | .mv _ _ n => n
  | .bk _ _ n _ => n

/-- The polynomials of the template at a seed. The blocks are `s i`. -/
noncomputable def Src.F (S : Sys) (s : ℕ → Side) : Src → ℕ → ℕ →₀ Pol2
  | .nil => 0
  | .ip r _ _ _ _ => relF S (2 * r)
  | .mv j _ _ => relF S (2 * j + 1)
  | .bk i _ _ _ => fun _ => sideF (s i)

variable {P : QED.Algebra.RowCert.Box} {fr : Bool} {p : PTab} {t : MTab} {look : ℕ → Term}
  {nT nR nB : ℕ}

/-- The literal which stands for `16 ^ 14` in the functions for the kernel. -/
theorem lit_pow : (nat_lit 72057594037927936) = 16 ^ 14 := by norm_num

/-- What the test of the template `o` gives. -/
def SrcGood (fr : Bool) (p : PTab) (t : MTab) (look : ℕ → Term) (nT nR nB o : ℕ) (x : Src) :
    Prop :=
  x.q + x.n ≤ nT ∧ match x with
    | .nil => False
    | .ip r q n c w => ∃ ok tm, partAt p r = .mk ok tm ∧
        partOk fr (16 ^ 14) look o q n c w tm = true
    | .mv j q n => o < 2 ^ 20 ∧ ∃ M l, moveAt t j = .mk M l ∧
        l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F (q + n) q = true
    | .bk i _ _ _ => o = nR + i ∧ i < nB

theorem srcGood_of_srcRun {x : Src} {K : Kt} {o s : ℕ}
    (h : srcRun fr p t look nT nR nB x K o s = true) :
    SrcGood fr p t look nT nR nB o x ∧ K (o + 1) (s + x.n) = true := by
  cases x with
  | nil => exact absurd h Bool.false_ne_true
  | ip r q n c w =>
    obtain ⟨h1, h⟩ := of_cif_true h
    have h1 : q + n ≤ nT := Nat.le_of_ble_eq_true h1
    cases h2 : partAt p r with
    | nil => rw [h2] at h; exact absurd h Bool.false_ne_true
    | mk ok tm =>
      rw [h2] at h
      obtain ⟨h3, h⟩ := of_cif_true h
      exact ⟨⟨h1, ok, tm, h2, h3⟩, h⟩
  | mv j q n =>
    obtain ⟨h1, h⟩ := of_cif_true h
    obtain ⟨h2, h⟩ := of_cif_true h
    have h1 : q + n ≤ nT := Nat.le_of_ble_eq_true h1
    cases h3 : moveAt t j with
    | nil => rw [h3] at h; exact absurd h Bool.false_ne_true
    | mk M l =>
      rw [h3] at h
      simp only [force_eq] at h
      obtain ⟨h4, h⟩ := of_cif_true h
      exact ⟨⟨h1, Nat.le_of_ble_eq_true h2, M, l, h3, h4⟩, h⟩
  | bk i q n w =>
    obtain ⟨h1, h⟩ := of_cif_true h
    obtain ⟨h2, h⟩ := of_cif_true h
    obtain ⟨h3, h⟩ := of_cif_true h
    exact ⟨⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.le_of_ble_eq_true h3⟩, h⟩

/-- **An accepted list of templates.** -/
theorem srcsOk_sound {L : BT Src} (dL : B32 (B8 Src)) {d nO : ℕ}
    (h : srcsOk fr p t look nT nR nB L d nO = true) :
    (∀ o < nO, SrcGood fr p t look nT nR nB o (L.at dL (2 ^ d / 2) o)) ∧
      ∑ o ∈ range nO, (L.at dL (2 ^ d / 2) o).n = nT := by
  obtain ⟨h1, h2⟩ := of_cif_true h
  obtain ⟨h3, -, h4⟩ := BT.run_sound (p := SrcGood fr p t look nT nR nB) (w := fun _ x => x.n)
    (z := fun _ => True) (d := dL) (fun _ _ _ _ _ hr => srcGood_of_srcRun hr) (fun _ _ => trivial)
    (fun _ => trivial) (Nat.le_of_ble_eq_true h1) h2
  exact ⟨h3, h4⟩

/-- The comparison of the terms with a move gives the relation, at every accepted seed
(`template_free`, `template_one`). -/
def MovesGood (P : QED.Algebra.RowCert.Box) (S : Sys) (t : MTab) : Prop :=
  ∀ (j : ℕ) (M : MoveMap) (l : Leaf) (o q q₁ : ℕ) (look : ℕ → Term), moveAt t j = .mk M l →
    o < 2 ^ 20 → l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F q₁ q = true →
      S.ok (2 * j + 1) = l.c.ok 56 ∧
      (∀ κ, l.c.ok 56 κ = true → κ < 2 ^ 62 ∧ M.im 14 κ < 2 ^ 62) ∧
      IsTpl P look o q (q₁ - q) (M.im 14) (fun _ => q₁ - q) (fun κ => l.c.ok 56 κ = true)
        (relF S (2 * j + 1))

theorem even_terms (l r : Tab) (j : ℕ) : (Tab.nd l r).terms (2 * j) = l.terms j ∧
    (Tab.nd l r).cond (2 * j) = l.cond j := by
  rw [nd_terms, nd_cond, halfAt_eq, halfAt_eq, show 2 * j % 2 = 0 by omega,
    show 2 * j / 2 = j by omega]
  exact ⟨rfl, rfl⟩

theorem blockSrcOk_spec {src : ℕ → Src} {i : ℕ} {s : Side}
    (h : blockSrcOk P look src nR i s = true) : ∃ q n w, src (nR + i) = .bk i q n w ∧
      sideOk P look (nR + i) q n w s = true := by
  rw [blockSrcOk] at h
  cases hx : src (nR + i) with
  | bk i' q n w =>
    have hx' : src (Nat.add nR i) = .bk i' q n w := hx
    rw [hx'] at h
    obtain ⟨h1, h⟩ := of_cif_true h
    obtain rfl : i' = i := Nat.eq_of_beq_eq_true h1
    exact ⟨q, n, w, rfl, h⟩
  | _ =>
    have hx' := hx
    change src (Nat.add nR i) = _ at hx'
    rw [hx'] at h
    exact absurd h Bool.false_ne_true

theorem isTpl_mono {term : ℕ → Term} {o q n : ℕ} {im ws : ℕ → ℕ} {ok ok' : ℕ → Prop}
    {F : ℕ → ℕ →₀ Pol2} (h : IsTpl P term o q n im ws ok F) (hk : ∀ κ, ok' κ → ok κ) :
    IsTpl P term o q n im ws ok' F :=
  h.imp fun _ hD => ⟨hD.1, fun κ hκ => hD.2 κ (hk κ hκ)⟩

/-- What `reduces_of_label_checks` needs of the template `x` with the number `o`. -/
def SrcSpec (P : QED.Algebra.RowCert.Box) (S : Sys) (p : PTab) (t : MTab) (look : ℕ → Term)
    (n i₀ : ℕ) (s : ℕ → Side) (o : ℕ) (x : Src) : Prop :=
  IsTpl P look o x.q x.n (x.inf p t n i₀).img (x.inf p t n i₀).ws
    (fun κ => ∃ j, (x.inf p t n i₀).ok κ j = true) (x.F S s) ∧
  ∀ κ j, (x.inf p t n i₀).ok κ j = true → κ < 2 ^ 62 ∧ (x.inf p t n i₀).img κ < 2 ^ 62 ∧
    (j < n → ∃ r, S.ok r κ = true ∧ x.F S s κ = relF S r κ)

section Spec

variable {T₀ : Tab} {zero : ℕ → Bool} {n i₀ : ℕ} {s : ℕ → Side} {o : ℕ}

/-- A relation of integration by parts. -/
theorem srcSpec_ip (box : P.ok = true) (free : fr = true → P.D + 1 ≤ P.S) (parts : p.Of T₀)
    {r q n' c : ℕ} {w : Digs} {ok : ℕ → Bool} {tm : List Tm} (h2 : partAt p r = .mk ok tm)
    (h3 : partOk fr (16 ^ 14) look o q n' c w tm = true) :
    SrcSpec P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) p t look n i₀ s o (.ip r q n' c w) := by
  set S := (Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14) with hS
  obtain ⟨h4, h5, h6⟩ := parts.spec h2
  obtain ⟨-, -, h7⟩ := partOk_sound box free h3
  have e : (Src.ip r q n' c w).inf p t n i₀ =
      .mk (fun κ _ => ok κ) (fun κ => κ) (wDigs c w) := by
    change PRel.rec (motive := fun _ => Inf) _ _ (partAt p r) = _
    rw [h2]
  have e1 : S.ok (2 * r) = ok := (even_terms _ _ r).2.trans h4
  have e2 (κ : ℕ) : S.T (2 * r) κ = Tpl.body (digK κ) tm :=
    (congrFun (even_terms _ _ r).1 κ).trans (h6 κ)
  have h8 : (fun κ => (tm.map fun m => Finsupp.single (κ + m.s - 16 ^ 14)
      (wordPol (m.word (digK κ)))).sum) = relF S (2 * r) :=
    funext fun κ => (relF_body rfl (e2 κ)).symm
  rw [h8] at h7
  rw [SrcSpec, e]
  exact ⟨isTpl_mono h7 fun _ _ => trivial, fun κ j hκ => ⟨h5 κ hκ, h5 κ hκ,
    fun _ => ⟨2 * r, by rw [e1]; exact hκ, rfl⟩⟩⟩

theorem inf_mv' {j q n' : ℕ} {M : MoveMap} {l : Leaf} (h3 : moveAt t j = .mk M l) :
    (Src.mv j q n').inf p t n i₀ = .mk (fun κ _ => l.c.ok (nat_lit 56) κ)
      (fun κ => Nat.sub (shiftDigs M.C κ M.G) (nat_lit 72057594037927936)) fun _ => n' := by
  change Move.rec (motive := fun _ => Inf) _ _ (moveAt t j) = _
  rw [h3]

theorem im_lit (M : MoveMap) : (fun κ => Nat.sub (shiftDigs M.C κ M.G)
    (nat_lit 72057594037927936)) = M.im 14 := by
  funext κ
  rw [MoveMap.im, ← lit_pow]
  generalize (nat_lit 72057594037927936) = U
  rfl

theorem inf_mv {j q n' : ℕ} {M : MoveMap} {l : Leaf} (h3 : moveAt t j = .mk M l) :
    (Src.mv j q n').inf p t n i₀ = .mk (fun κ _ => l.c.ok 56 κ) (M.im 14) (fun _ => n') := by
  rw [inf_mv' h3, im_lit]

theorem img_mk (ok : ℕ → ℕ → Bool) (f ws : ℕ → ℕ) (κ : ℕ) : (Inf.mk ok f ws).img κ = f κ := rfl

/-- A move. -/
theorem srcSpec_mv {S : Sys} (moves : MovesGood P S t) {j q n' : ℕ} {M : MoveMap} {l : Leaf}
    (h2 : o < 2 ^ 20) (h3 : moveAt t j = .mk M l)
    (h4 : l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F (q + n') q = true) :
    SrcSpec P S p t look n i₀ s o (.mv j q n') := by
  obtain ⟨h5, h6, h7⟩ := moves j M l o q (q + n') look h3 h2 h4
  have e := inf_mv (p := p) (n := n) (i₀ := i₀) (q := q) (n' := n') h3
  rw [Nat.add_sub_cancel_left] at h7
  rw [SrcSpec, e]
  clear e
  have hb (κ : ℕ) (hκ : l.c.ok 56 κ = true) :
      (Inf.mk (fun κ _ => l.c.ok 56 κ) (M.im 14) fun _ => n').img κ < 2 ^ 62 := by
    rw [img_mk]
    exact (h6 κ hκ).2
  exact ⟨isTpl_mono h7 fun κ ⟨_, hκ⟩ => hκ, fun κ _ hκ => ⟨(h6 κ hκ).1, hb κ hκ,
    fun _ => ⟨2 * j + 1, by rw [h5]; exact hκ, rfl⟩⟩⟩

/-- A block of the target. -/
theorem srcSpec_bk {S : Sys} (box : P.ok = true) {i q n' w : ℕ}
    (h3 : sideOk P look o q n' w (s i) = true) :
    SrcSpec P S p t look n i₀ s o (.bk i q n' w) := by
  obtain ⟨-, -, h4⟩ := sideOk_sound box h3
  have hk {κ j : ℕ} (h : ((Src.bk i q n' w).inf p t n i₀).ok κ j = true) : κ = 0 ∧ n ≤ j := by
    obtain ⟨h5, h6⟩ := of_cif_true h
    obtain ⟨h7, -⟩ := of_cif_true h6
    exact ⟨Nat.eq_of_beq_eq_true h5, Nat.le_of_ble_eq_true h7⟩
  have h0 : (0 : ℕ) < 2 ^ 62 := by norm_num
  refine ⟨isTpl_mono h4 fun κ ⟨_, hκ⟩ => (hk hκ).1, fun κ j hκ => ⟨?_, h0, fun hj => ?_⟩⟩
  · rw [(hk hκ).1]
    exact h0
  · exact absurd (hk hκ).2 (not_le.2 hj)

end Spec

/-- **With these tests the certificate proves a reduction**, for any test `isZ` of the sums. The box
`P` does the arithmetic. The multipliers and the conclusion belong to the box `B`, and `c` is the
configuration for the tests of the multipliers. The other hypotheses are those of
`reduces_of_sources`. -/
theorem reducesBy_of_sources {T₀ : Tab} {zero : ℕ → Bool} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (box : P.ok = true) {B : Box} {c : Cfg} (mul : ∀ g, IsMul P (c.norm g) (B.pol g))
    {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (test : LabelTest P B ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m R20 isZ D)
    (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' nO : ℕ}
    {n i₀ : ℕ} {s : ℕ → Side}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood c (infs p t n i₀ nO fun o => L.at dL (2 ^ d' / 2) o) j
      (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infs p t n i₀ nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : ByLabel.blocksOk c (R.at dR tr) ((List.range m).flatMap l) n
      (nR + i₀) = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, blockSrcOk P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i) = true)
    (mine : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      i₀ + i < nB ∧ ((List.range m).flatMap l)[i].2 = s (i₀ + i))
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
  have hinf {o : ℕ} (ho : o < nO) : infs p t n i₀ nO src o = (src o).inf p t n i₀ := by
    have h : Nat.blt o nO = true := Nat.ble_eq_true_of_le ho
    rw [infs, rec_eq, ite_eq_left h]
  have hinf' {o : ℕ} (ho : ¬ o < nO) : infs p t n i₀ nO src o = .nil := by
    have h : ¬ Nat.blt o nO = true := fun h => ho (Nat.le_of_ble_eq_true h)
    rw [infs, rec_eq, ite_eq_right h]
  -- the relations and the blocks
  have key : ∀ o < nO, SrcSpec P S p t look n i₀ s o (src o) := by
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
      exact srcSpec_ip box free parts h2 h3
    | mv j q n' =>
      rw [hx] at h1
      obtain ⟨h2, M, l', h3, h4⟩ := h1
      exact srcSpec_mv moves h2 h3 h4
    | bk i q n' w =>
      rw [hx] at h1
      obtain ⟨rfl, h2⟩ := h1
      obtain ⟨q', n'', w', e, h3⟩ := blockSrcOk_spec (sides i h2)
      obtain ⟨-, rfl, rfl, rfl⟩ := Src.bk.inj (hx.symm.trans e)
      exact srcSpec_bk box h3
  refine reduces_of_label_checks (nO := nO) (q := fun o => (src o).q) (k := fun o => (src o).n)
    (F := fun o => (src o).F S s) (nR := nR + i₀) mul test count rows weight blocks
    (ByLabel.termsOk_sound noTerm terms) (fun o ho => ⟨(s1 o ho).1, ?_⟩) s2 ?_ ?_ ?_ run start stop
    total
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
    obtain ⟨h1, h2⟩ := mine i hi
    obtain ⟨q, n', w, h3, -⟩ := blockSrcOk_spec (sides _ h1)
    rw [add_assoc, h3, Src.F, ← h2]
    exact (blockF_single B _ _).symm

/-- **With these tests the certificate proves a reduction**, and each label of the remainder is in
the lists of the labels. The hypotheses are those of `reduces_of_sources`. -/
theorem reducesIn_of_sources {T₀ : Tab} {zero : ℕ → Bool} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (box : P.ok = true) (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' nO : ℕ}
    {n i₀ : ℕ} {s : ℕ → Side}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood P.cfg (infs p t n i₀ nO fun o => L.at dL (2 ^ d' / 2) o) j
      (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infs p t n i₀ nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : ByLabel.blocksOk P.cfg (R.at dR tr) ((List.range m).flatMap l) n
      (nR + i₀) = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, blockSrcOk P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i) = true)
    (mine : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      i₀ + i < nB ∧ ((List.range m).flatMap l)[i].2 = s (i₀ + i))
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.check (ByLabel.act P.cfg R dR tr T dT) P.cfg.isZ
      (ByLabel.zeroR zero) ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesIn P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14))
      (fun L => RemS ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m L ∧ Listed R20 K ls L) l m :=
  (reducesBy_of_sources box (IsMul.norm box) (labelTest_isZ box R20) free parts moves noTerm count
    rows weight blocks terms srcs sides mine run start stop total).mono fun _ h => ⟨h.1, h.2.2⟩

/-- **With these tests the certificate proves a reduction.** The list of the templates and the
table of the terms may be the same for several certificates; the blocks of this one are the blocks
`i₀, i₀ + 1, …` of the list. The hypotheses are:

* `rows`, `weight`: what the test of the rows gives (`rowsOk_sound`), also for a table in parts;
* `blocks`, `terms`: the tests `blocksOk` and `termsOk`;
* `srcs`, `sides`: the test of the list of the templates, and the comparisons of the blocks;
* `parts`, `moves`: the tables of relations are those of the system;
* `mine`: the blocks of the certificate are blocks of the list;
* `run`, `start`, `stop`, `total`: the pieces of the list of labels, with all weights. -/
theorem reduces_of_sources {T₀ : Tab} {zero : ℕ → Bool} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (box : P.ok = true) (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' nO : ℕ}
    {n i₀ : ℕ} {s : ℕ → Side}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood P.cfg (infs p t n i₀ nO fun o => L.at dL (2 ^ d' / 2) o) j
      (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infs p t n i₀ nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : ByLabel.blocksOk P.cfg (R.at dR tr) ((List.range m).flatMap l) n
      (nR + i₀) = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, blockSrcOk P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i) = true)
    (mine : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      i₀ + i < nB ∧ ((List.range m).flatMap l)[i].2 = s (i₀ + i))
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.check (ByLabel.act P.cfg R dR tr T dT) P.cfg.isZ
      (ByLabel.zeroR zero) ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    Reduces P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m :=
  (reducesIn_of_sources box free parts moves noTerm count rows weight blocks terms srcs sides mine
    run start stop total).reduces fun _ h => h.1

end QED.FourLoop.LoopB.Families

end
