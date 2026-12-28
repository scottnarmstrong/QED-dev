/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelMacros
public import QED.FourLoop.LoopB.LabelRelationsAll
public import QED.FourLoop.LoopB.PiecesConv
public import QED.FourLoop.LoopB.Slopes

/-!
# The certificates of a system of differential equations over shared tables

The functions are integrals with the labels `label j`, for `j < K`. There are three kinds of
certificates: the derivative of one of the first `N` functions in the mass, one of the functions, or
a relation, each with a combination of the functions that is equal to it at `d = 4`. All
certificates share the box, the table of terms and the list of templates. They may use combinations
of relations which are proved once to be null.

* `SysTab`: the shared tables. The blocks of the list of templates are the functions, then the `N`
  derivatives, then the empty combination, see `written`, and from the number `firstNull` on the
  null combinations;
* `SysRows`: the multipliers, the rows and the labels of a certificate; `SysRows.Ok` are its tests;
* `SysRows.NullOk`, `NullsOk`: the certificates of the null combinations;
* `SysTab.Ok`: the tests of the shared tables, with these certificates;
* `SysCert`, `SysCert.Ok`: the certificates and their tests;
* `SysCert.Ok.good`: **the certificate is good**, `Pieces.GoodConv`;
* `sysPiece_good`: the same for the derivatives of all `N` functions.

The multipliers do not contain `d`. In a certificate of `SysCert` a label can have a remainder, a
multiple of `d - 4`, if it passes the test `u`, which implies that its integral converges at
`d = 4`.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families (sys zeroLab Src convLab infsAt partsFree partsFree_of tabFree
  movesGood_free prob slopeSide blockSrcOk nullSrcOk labsOk)

namespace QED.FourLoop.LoopB.NumberB

/-! ### The shared tables -/

/-- **The shared tables**: the box `P`; the bound `c` and the mask `M` for the coefficients of the
null combinations; the moves; the table `T` of `nT` terms; the list `L` of `nO` templates, whose
blocks are those from the number `nR` on. There are `nB` blocks. -/
structure SysTab where
  P : QED.Algebra.RowCert.Box
  c : ℕ
  M : ℕ
  mv : MTab
  T : BT Term
  dT : B32 (B8 Term)
  L : BT Src
  dL : B32 (B8 Src)
  dS : ℕ
  nT : ℕ
  nR : ℕ
  nB : ℕ
  nO : ℕ

variable {K : ℕ} [NeZero K] (N : ℕ) (label : Fin K → ℕ)

/-- **The written blocks**: the `K` functions, then the derivatives of the first `N` functions, and
the empty combination. -/
def written (i : ℕ) : Side :=
  bif Nat.blt i K then one (label (Fin.ofNat K i)) else
    bif Nat.blt i (K + N) then slopeSide (one (label (Fin.ofNat K (i - K)))) else []

/-- The number of the first null combination among the blocks. -/
def firstNull (K N : ℕ) : ℕ := K + N + 1

/-- `f i = true` for the `n` numbers from `a` on. -/
def allFrom (f : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => f a && ih (a + 1)) n a

variable {N} {label} {t : SysTab} {u : ℕ → Bool}

theorem allFrom_get {f : ℕ → Bool} : ∀ {n a : ℕ}, allFrom f a n = true →
    ∀ i, a ≤ i → i < a + n → f i = true
  | 0, _, _, _, h1, h2 => absurd h2 (not_lt.2 h1)
  | n + 1, a, h, i, h1, h2 => by
    have h' : (f a && allFrom f (a + 1) n) = true := h
    rw [Bool.and_eq_true] at h'
    obtain rfl | h1 := h1.eq_or_lt
    · exact h'.1
    · exact allFrom_get h'.2 i h1 (by omega)

/-- Two neighbouring parts. -/
theorem allFrom_append {f : ℕ → Bool} {a m n : ℕ} (h : allFrom f a m = true)
    (h' : allFrom f (a + m) n = true) : allFrom f a (m + n) = true := by
  have key : ∀ {n a : ℕ}, (∀ i, a ≤ i → i < a + n → f i = true) → allFrom f a n = true := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro a h
      change (f a && allFrom f (a + 1) n) = true
      rw [Bool.and_eq_true]
      exact ⟨h a le_rfl (by omega), ih fun i h1 h2 => h i (by omega) (by omega)⟩
  refine key fun i h1 h2 => ?_
  by_cases hi : i < a + m
  · exact allFrom_get h i h1 hi
  · exact allFrom_get h' i (not_lt.1 hi) (by omega)

/-! ### The tests of the rows -/

/-- **The rows of a certificate.** The number `g₀` is the multiplier of its first block, and `w` has
the numbers of the null combinations in use, with their multipliers. The table `R` has `rows` rows
with the weight `Wt`, of which `n` belong to relations, and `ls` is the list of the labels between
`A` and `top`. -/
structure SysRows where
  g₀ : ℕ
  w : List (ℕ × ℕ)
  R : BT ByLabel.Row
  dR : B32 (B8 ByLabel.Row)
  d : ℕ
  n : ℕ
  rows : ℕ
  Wt : ℕ
  A : ℕ
  top : ℕ
  ls : List Labs

/-- The test of the rows: each row belongs to its template, and the weights add up to `Wt`. -/
def SysRows.rowsOk (t : SysTab) (r : SysRows) : Bool :=
  rowsPart t.P.cfgFree (infsAt partsFree t.mv r.n t.nO fun o => t.L.at t.dL (2 ^ t.dS / 2) o)
    r.rows r.R r.d 0 0 r.Wt

/-- The test of the rows for the blocks `v`, and of their number. -/
def SysRows.blocksOk (t : SysTab) (r : SysRows) (v : List (ℕ × ℕ)) : Bool :=
  Nat.ble r.rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) r.d)) &&
    (Nat.beq r.rows (Nat.add r.n v.length) &&
      blocksAt t.P.cfgFree (fun j => r.R.at r.dR (2 ^ r.d / 2) j) t.nR v r.n)

/-- **The test of the labels**: every coefficient vanishes, or the label passes the test `u` and
the coefficient vanishes at `d = 4`. -/
def SysRows.labelsOk (t : SysTab) (u : ℕ → Bool) (r : SysRows) : Bool :=
  checkBy (act t.P.cfg r.R r.dR (2 ^ r.d / 2) t.T t.dT)
      (zeroBy t.P.cfg.isZ t.P.free.cfg.isZ (zeroR u)) (zeroR zeroLab) ((r.rows + 1) * 2 ^ 20) r.A
      r.top r.Wt r.ls &&
    cutsOk t.P r.A [(r.top, r.Wt)] r.Wt

/-- **The tests of the rows of a certificate** with the blocks `v`. -/
structure SysRows.Ok (t : SysTab) (u : ℕ → Bool) (r : SysRows) (v : List (ℕ × ℕ)) : Prop where
  rows : r.rowsOk t = true
  blocks : r.blocksOk t v = true
  labels : r.labelsOk t u = true

theorem SysRows.Ok.tests {r : SysRows} {v : List (ℕ × ℕ)} (h : r.Ok t u v) (h2 : t.P.E = 2) :
    AtTests u t.P partsFree t.mv t.T t.dT t.L t.dL t.dS t.nR t.nO v r.R r.dR r.d r.n r.rows r.Wt r.A
      [(r.top, r.Wt)] := by
  have h3 := h.blocks
  simp only [SysRows.blocksOk, Bool.and_eq_true] at h3
  have h4 := h.labels
  rw [SysRows.labelsOk, Bool.and_eq_true] at h4
  exact
    { two := h2
      rowPart := part_of_rowsPart _ h.rows
      rowSize := h3.1
      count := h3.2.1
      blocks := h3.2.2
      labels := ⟨⟨r.ls, h4.1⟩, trivial⟩
      cut := h4.2 }

/-! ### The null combinations -/

/-- The multiplier of the block itself is a constant, and the combinations in use have numbers from
`f₀` on and below `k`. -/
def SysRows.usesOk (P : QED.Algebra.RowCert.Box) (r : SysRows) (f₀ k : ℕ) : Bool :=
  constWord P r.g₀ && r.w.all fun b => Nat.ble f₀ b.1 && Nat.blt b.1 k

/-- **The certificate that the block `k` is null.** No label has a remainder. -/
structure SysRows.NullOk (t : SysTab) (r : SysRows) (f₀ k : ℕ) : Prop where
  uses : r.usesOk t.P f₀ k = true
  tests : r.Ok t (fun _ => false) ((k, r.g₀) :: r.w)

/-- The certificates of the list belong to the blocks `k, k + 1, …`. -/
def NullsOk (t : SysTab) (f₀ : ℕ) : ℕ → List SysRows → Prop
  | _, [] => True
  | k, r :: l => r.NullOk t f₀ k ∧ NullsOk t f₀ (k + 1) l

/-- Two neighbouring parts of the list. -/
theorem NullsOk.append {f₀ : ℕ} : ∀ {l l' : List SysRows} {k : ℕ}, NullsOk t f₀ k l →
    NullsOk t f₀ (k + l.length) l' → NullsOk t f₀ k (l ++ l')
  | [], _, _, _, h => h
  | _ :: l, _, k, h, h' => ⟨h.1, NullsOk.append h.2 (by
      rwa [List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc] at h')⟩

/-- Two neighbouring parts, with a test for the number `m` of the first block of the second part. -/
theorem NullsOk.append_at {f₀ k m : ℕ} {l l' : List SysRows} (h : NullsOk t f₀ k l)
    (e : Nat.beq (k + l.length) m = true) (h' : NullsOk t f₀ m l') : NullsOk t f₀ k (l ++ l') :=
  h.append (Nat.eq_of_beq_eq_true e ▸ h')

theorem NullsOk.get {f₀ : ℕ} : ∀ {l : List SysRows} {k : ℕ}, NullsOk t f₀ k l →
    ∀ (i : ℕ) (hi : i < l.length), l[i].NullOk t f₀ (k + i)
  | _ :: _, _, h, 0, _ => h.1
  | _ :: l, k, h, i + 1, hi => by
    have h1 := h.2.get i (Nat.lt_of_succ_lt_succ hi)
    rwa [Nat.add_assoc, Nat.add_comm 1] at h1

/-- The data in the form of `NullCert`. -/
def SysRows.nullCert (r : SysRows) : NullCert :=
  ⟨r.g₀, r.w, r.R, r.dR, r.d, r.n, r.rows, r.Wt, r.A, [(r.top, r.Wt)]⟩

variable (N) (label)

/-- The test of the box and the mask. -/
def SysTab.boxOk (t : SysTab) : Bool :=
  Nat.beq t.P.E 2 && (Nat.ble (t.P.D + 1) t.P.S && (t.P.ok && capOk t.P t.c t.M))

/-- The test of one written block. -/
def SysTab.writtenOk (t : SysTab) (i : ℕ) : Bool :=
  blockSrcOk t.P (fun x => t.T.at t.dT 2048 x) (fun o => t.L.at t.dL (2 ^ t.dS / 2) o) t.nR i
      (written N label i) &&
    (written N label i).all fun u => u.2.all fun v => Nat.ble v.2.1 1

/-- The test of the terms of one null combination. -/
def SysTab.termsOk (t : SysTab) (i : ℕ) : Bool :=
  nullSrcOk t.P zeroLab t.M (fun x => t.T.at t.dT 2048 x)
    (fun o => t.L.at t.dL (2 ^ t.dS / 2) o) t.nR i

/-- **The tests of the shared tables**, with the certificates `ns` of the null combinations. -/
structure SysTab.Ok (t : SysTab) (ns : List SysRows) : Prop where
  box : t.boxOk = true
  shared : SharedTests partsFree t.mv true t.T t.dT t.L t.dL t.dS t.nT t.nR t.nB t.nO
  written : allFrom (t.writtenOk N label) 0 (firstNull K N) = true
  count : Nat.beq (firstNull K N + ns.length) t.nB = true
  terms : allFrom t.termsOk (firstNull K N) ns.length = true
  nulls : NullsOk t (firstNull K N) (firstNull K N) ns

/-- The combination of the block `i`. -/
def SysTab.side (t : SysTab) : ℕ → Side :=
  sidesFrom t.P t.T t.dT t.L t.dL t.dS t.nR (firstNull K N) (written N label)

variable {N} {label} {ns : List SysRows}

theorem SysTab.Ok.boxes (ht : t.Ok N label ns) :
    t.P.E = 2 ∧ t.P.D + 1 ≤ t.P.S ∧ t.P.ok = true ∧ capOk t.P t.c t.M = true := by
  have h := ht.box
  simp only [SysTab.boxOk, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2.1, h.2.2⟩

theorem SysTab.Ok.sides (ht : t.Ok N label ns) :
    SidesAre t.P t.T t.dT t.L t.dL t.dS t.nR t.nB (t.side N label) ∧ ∀ i < t.nB, firstNull K N ≤ i →
      ∀ u ∈ t.side N label i, zeroLab u.1 = false := by
  obtain ⟨-, -, h3, h4⟩ := ht.boxes
  have hB := Nat.eq_of_beq_eq_true ht.count
  have hw (i : ℕ) (hi : i < firstNull K N) := allFrom_get ht.written i (Nat.zero_le i) (by omega)
  refine sidesAre_of h3 h4 (fun i hi => ?_) (fun i hi u hu v hv => ?_) fun i hi h => ?_
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact this.1
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 this.2 u hu) v hv)
  · exact allFrom_get ht.terms i h (by omega)

theorem SysTab.side_written {i : ℕ} (hi : i < firstNull K N) :
    t.side N label i = written N label i := by
  rw [SysTab.side, sidesFrom, ite_eq_left hi]

/-- **All null combinations are null.** -/
theorem SysTab.Ok.null (ht : t.Ok N label ns) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.mv.ok 14 8 true ms = true) {i : ℕ} (h1 : firstNull K N ≤ i) (h2 : i < t.nB) :
    Null t.P.free (sys (tabFree (t.mv.tab 56))) (t.side N label i) := by
  obtain ⟨h3, h4, h5, -⟩ := ht.boxes
  have hB := Nat.eq_of_beq_eq_true ht.count
  obtain ⟨h6, h7⟩ := ht.sides
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  refine null_of_certs (cs := ns.map SysRows.nullCert) (f₀ := firstNull K N) (fun i hi => ?_)
    ht.shared h6 (by rw [List.length_map]; omega) (fun _ => h4) partsFree_of
    (movesGood_free chg mvs h5 h4) (fun i hi => ?_) j (by rw [List.length_map]; omega)
  · rw [List.length_map] at hi
    rw [List.getElem_map]
    have h := ht.nulls.get i hi
    have h8 := h.uses
    rw [SysRows.usesOk, Bool.and_eq_true] at h8
    exact ⟨h8.1, h8.2, h.tests.tests h3⟩
  · rw [List.length_map] at hi
    exact h7 _ (by omega) (Nat.le_add_right _ _)

/-! ### The certificates -/

/-- **A certificate**: the number `b` of its own block, which is a derivative, a function or the
empty combination; the list `v` of the functions in the combination, with their multipliers; and the
rows. -/
structure SysCert where
  b : ℕ
  v : List (ℕ × ℕ)
  r : SysRows

variable (N) (label)

/-- The certificate as a certificate with one piece. -/
def SysCert.pieces (t : SysTab) (c : SysCert) : Pieces K where
  P := t.P.free
  tab := tabFree (t.mv.tab 56)
  l := c.v.length
  σ j := Fin.ofNat K (c.v.get j).1
  home _ := 0
  g₀ := c.r.g₀
  g j := (c.v.get j).2
  bp _ := written N label c.b
  m := 1
  ρ := 0

/-- The numbers of the blocks: the own block and the functions are written blocks, and the others
are null combinations. The labels are accepted. -/
def SysCert.numsOk (t : SysTab) (c : SysCert) : Bool :=
  Nat.blt c.b (firstNull K N) && (c.v.all (fun b => Nat.blt b.1 K) &&
    (c.r.w.all (fun b => Nat.ble (firstNull K N) b.1 && Nat.blt b.1 t.nB) &&
      labsOk (((c.pieces N label t).cert fun j => one (label j)).blocks 0)))

/-- **The certificate passes its tests.** -/
structure SysCert.Ok (t : SysTab) (u : ℕ → Bool) (c : SysCert) : Prop where
  nums : c.numsOk N label t = true
  rows : c.r.Ok t u ((c.b, c.r.g₀) :: (c.v ++ c.r.w))

variable {N} {label} {c : SysCert}

/-- **The certificate is good**: its own block reduces at `d = 4` to the functions of the
combination. -/
theorem SysCert.Ok.good (hc : c.Ok N label t u) (hu : ∀ L, u L = true → convLab L = true)
    (ht : t.Ok N label ns) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.mv.ok 14 8 true ms = true) :
    (c.pieces N label t).GoodConv fun j => one (label j) := by
  obtain ⟨h3, h4, h5, -⟩ := ht.boxes
  have hB := Nat.eq_of_beq_eq_true ht.count
  have h1 := hc.nums
  simp only [SysCert.numsOk, Bool.and_eq_true] at h1
  obtain ⟨h1, h6, h7, h8⟩ := h1
  have h1 : c.b < firstNull K N := Nat.blt_eq.mp h1
  have h6 (b : ℕ × ℕ) (hb : b ∈ c.v) : b.1 < K := Nat.blt_eq.mp (List.all_eq_true.1 h6 b hb)
  have h7 (b : ℕ × ℕ) (hb : b ∈ c.r.w) : firstNull K N ≤ b.1 ∧ b.1 < t.nB := by
    have h := List.all_eq_true.1 h7 b hb
    rw [Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.blt_eq.mp h.2⟩
  have hK : K < firstNull K N := by rw [firstNull]; omega
  have hl : ((c.pieces N label t).cert fun j => one (label j)).blocks 0 =
      ((c.b, c.r.g₀) :: c.v).map fun b => (b.2, t.side N label b.1) := by
    rw [Passage.Cert.blocks, blocksOf, List.map_cons, SysTab.side_written h1]
    refine congrArg (List.cons _) (List.ext_getElem (by simp [SysCert.pieces, Pieces.cert])
      fun i hi hi' => ?_)
    rw [List.length_map] at hi'
    have h9 := h6 _ (List.getElem_mem hi')
    rw [List.getElem_ofFn, List.getElem_map, SysTab.side_written (h9.trans hK), written]
    have h10 : Nat.blt c.v[i].1 K = true := Nat.blt_eq.mpr h9
    rw [h10]
    rfl
  exact
    { reduces := ((hc.rows.tests h3).reducesIn_drop (v := (c.b, c.r.g₀) :: c.v) (w := c.r.w)
          (l := ((c.pieces N label t).cert fun j => one (label j)).blocks)
          ht.shared ht.sides.1 (fun b hb => by
            rw [List.cons_append, List.mem_cons, List.mem_append] at hb
            obtain rfl | hb | hb := hb
            · exact h1.trans_le (by omega)
            · exact ((h6 b hb).trans hK).trans_le (by omega)
            · exact (h7 b hb).2) (fun _ => h4) partsFree_of (movesGood_free chg mvs h5 h4) hl
          fun b hb => ht.null chg mvs (h7 b hb).1 (h7 b hb).2).mono hu
      home := fun _ => Nat.one_pos
      labs := fun i hi => by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; exact h8
      low := rfl
      order := Nat.one_pos }

/-- **All derivatives.** The certificate `i` of the list belongs to the derivative of the function
`i`. -/
theorem sysPiece_good {cs : List SysCert} (dc : SysCert) (hN : N ≤ K)
    (hc : ∀ c ∈ cs, c.Ok N label t u) (hb : cs.map SysCert.b = (List.range N).map (K + ·))
    (hu : ∀ L, u L = true → convLab L = true) (ht : t.Ok N label ns)
    {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m) (mvs : t.mv.ok 14 8 true ms = true) (i : Fin N) :
    ((cs.getD i dc).pieces N label t).GoodConv (fun j => one (label j)) ∧
      ((cs.getD i dc).pieces N label t).bp 0 = slopeSide (one (label (i.castLE hN))) := by
  have hl : cs.length = N := by simpa using congrArg List.length hb
  have h1 : (i : ℕ) < cs.length := hl ▸ i.2
  rw [List.getD_eq_getElem _ _ h1]
  refine ⟨(hc _ (List.getElem_mem h1)).good hu ht chg mvs, ?_⟩
  have h2 : (cs[(i : ℕ)]).b = K + i := by
    have := congrArg (fun l => l[(i : ℕ)]?) hb
    simpa [h1] using this
  have h3 : Nat.blt (K + i) K = false := by
    rw [Bool.eq_false_iff]
    exact fun h => absurd (Nat.blt_eq.mp h) (by omega)
  have h4 : Nat.blt (K + i) (K + N) = true := Nat.blt_eq.mpr (by omega)
  change written N label _ = _
  rw [h2, written, h3, h4, Bool.cond_false, Bool.cond_true, Nat.add_sub_cancel_left]
  congr 3
  exact Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le hN))

end QED.FourLoop.LoopB.NumberB

end
