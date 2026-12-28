/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelSystem
public import QED.Algebra.RowCert.LabelAppend

/-!
# A certificate of a system which is tested in parts

A long certificate needs too much memory for one theorem. Here its tests are cut into parts, which
can be proved in separate files, and the result is the same statement `SysCert.Ok`.

* `SysRows.Cuts`: the parts of the list of labels, each with its last label and its weight, and the
  sums of the weights before the subtrees of the table of rows;
* `SysRows.LabelPart`, `SysRows.RowPart`: the test of one part;
* `SysRows.cutsOk`: the few comparisons for the whole certificate;
* `AllBelow`: a statement for all numbers below `n`, written as a conjunction;
* `SysCert.ok_of_parts`: **the certificate passes its tests if all parts pass theirs**.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.CompactCert (rec_eq)
open QED.Algebra.RowCert.ByLabel
open QED.FourLoop.LoopB.Families (infsAt partsFree zeroLab)

namespace QED.FourLoop.LoopB.NumberB

/-- The parts of a certificate. An entry of `ls` is a part of the list of the labels, with an upper
bound for its labels, which is the lower bound of the next part, and with its weight. The subtrees
of the table of rows are those in the depth `e`, and `ws` has the sum of the weights before each of
them, and at the end the sum of all weights. -/
structure SysRows.Cuts where
  ls : List (List Labs × ℕ × ℕ)
  e : ℕ
  ws : List ℕ

/-- The number `i` of a list, or zero. -/
def numAt (l : List ℕ) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih i => Nat.rec (motive := fun _ => ℕ) a (fun i _ => ih i) i) l i

/-- The part `i` of the labels. -/
def SysRows.Cuts.part (p : SysRows.Cuts) (i : ℕ) : List Labs × ℕ × ℕ := p.ls.getD i ([], 0, 0)

/-- All parts of the labels together. -/
def SysRows.Cuts.all (p : SysRows.Cuts) : List Labs := p.ls.flatMap (·.1)

/-- The lower bound of the labels of the part `i`. -/
def SysRows.Cuts.start (A : ℕ) (p : SysRows.Cuts) : ℕ → ℕ
  | 0 => A
  | i + 1 => (p.part i).2.1

variable (t : SysTab) (u : ℕ → Bool) (r : SysRows) (p : SysRows.Cuts)

/-- **The test of the part `i` of the labels.** -/
abbrev SysRows.LabelPart (i : ℕ) : Prop :=
  checkBy (act t.P.cfg r.R r.dR (2 ^ r.d / 2) t.T t.dT)
    (zeroBy t.P.cfg.isZ t.P.free.cfg.isZ (zeroR u)) (zeroR zeroLab) ((r.rows + 1) * 2 ^ 20)
    (p.start r.A i) (p.part i).2.1 (p.part i).2.2 (p.part i).1 = true

/-- **The test of the part `i` of the rows.** -/
abbrev SysRows.RowPart (i : ℕ) : Prop :=
  rowsPart t.P.cfgFree (infsAt partsFree t.mv r.n t.nO fun o => t.L.at t.dL (2 ^ t.dS / 2) o)
    r.rows (r.R.sub p.e i) (r.d - p.e) (i * (256 * 2 ^ (r.d - p.e))) (numAt p.ws i)
    (numAt p.ws (i + 1)) = true

/-- The comparisons for the whole certificate. -/
def SysRows.cutsOk : Bool :=
  Nat.beq (p.start r.A p.ls.length) r.top &&
    (Nat.beq (p.ls.foldr (fun c s => c.2.2 + s) 0) r.Wt && (Nat.ble r.Wt 67108864 &&
      (Nat.blt 0 p.ls.length && (ByLabel.cutsOk t.P r.A [(r.top, r.Wt)] r.Wt &&
        (r.R.deep p.e && (Nat.ble p.e r.d && (Nat.beq (numAt p.ws 0) 0 &&
          Nat.beq (numAt p.ws (2 ^ p.e)) r.Wt)))))))

/-- The statement `q` for the `n` numbers from `i` on. -/
def AllBelow (q : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, i => q i ∧ AllBelow q n (i + 1)

variable {t u r p}

theorem AllBelow.get {q : ℕ → Prop} : ∀ {n i : ℕ}, AllBelow q n i → ∀ k < n, q (i + k)
  | _ + 1, _, h, 0, _ => h.1
  | n + 1, i, h, k + 1, hk => by
    have := h.2.get k (Nat.lt_of_succ_lt_succ hk)
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

/-- **All labels from the parts.** -/
theorem SysRows.labels_of_parts {act : ℕ → ℕ → ℕ → Kn → Kn} (hs : Shifts act)
    {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {X : ℕ} : ∀ (l : List (List Labs × ℕ × ℕ)) (A : ℕ),
      l ≠ [] → l.foldr (fun c s => c.2.2 + s) 0 ≤ 67108864 →
      (∀ i < l.length, checkBy act isZ zero X (SysRows.Cuts.start A ⟨l, 0, []⟩ i)
        (l.getD i ([], 0, 0)).2.1 (l.getD i ([], 0, 0)).2.2 (l.getD i ([], 0, 0)).1 = true) →
      checkBy act isZ zero X A (SysRows.Cuts.start A ⟨l, 0, []⟩ l.length)
        (l.foldr (fun c s => c.2.2 + s) 0) (l.flatMap (·.1)) = true
  | [], _, h, _, _ => absurd rfl h
  | [c], A, _, _, h => by simpa [SysRows.Cuts.start, SysRows.Cuts.part] using h 0 Nat.one_pos
  | c :: c' :: l, A, _, hW, h => by
    have h1 := h 0 (Nat.succ_pos _)
    have h2 := SysRows.labels_of_parts hs (isZ := isZ) (zero := zero) (X := X) (c' :: l) c.2.1
      (List.cons_ne_nil _ _) (le_trans (Nat.le_add_left _ _) hW) fun i hi => by
        have h3 := h (i + 1) (Nat.succ_lt_succ hi)
        cases i <;> exact h3
    exact checkBy_append hs h1 h2 hW

variable {N K : ℕ} [NeZero K] {label : Fin K → ℕ} {c : SysCert}

/-- **The certificate passes its tests if all parts pass theirs.** -/
theorem SysCert.ok_of_parts (p : SysRows.Cuts) (nums : c.numsOk N label t = true)
    (blocks : c.r.blocksOk t ((c.b, c.r.g₀) :: (c.v ++ c.r.w)) = true)
    (lists : c.r.ls = p.all) (cuts : c.r.cutsOk t p = true)
    (rows : AllBelow (c.r.RowPart t p) (2 ^ p.e) 0)
    (labels : AllBelow (c.r.LabelPart t u p) p.ls.length 0) : c.Ok N label t u := by
  simp only [SysRows.cutsOk, Bool.and_eq_true] at cuts
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := cuts
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h7 := Nat.le_of_ble_eq_true h7
  refine ⟨nums, ?_, blocks, ?_⟩
  · have h := rowsPart_of_subs (d := c.r.d - p.e) (j := 0) (w := numAt p.ws) h6 fun i hi => by
      have := rows.get i hi
      rw [Nat.zero_add] at this ⊢
      exact this
    rw [Nat.sub_add_cancel h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9] at h
    exact h
  · have h := SysRows.labels_of_parts (shifts_act t.P.cfg c.r.R c.r.dR (2 ^ c.r.d / 2) t.T t.dT)
      (isZ := zeroBy t.P.cfg.isZ t.P.free.cfg.isZ (zeroR u)) (zero := zeroR zeroLab)
      (X := (c.r.rows + 1) * 2 ^ 20) p.ls c.r.A
      (fun e => by rw [e] at h4; exact absurd h4 Bool.false_ne_true) (by rwa [h2]) fun i hi => by
        have := labels.get i hi
        rw [Nat.zero_add] at this
        cases i <;> exact this
    have e : SysRows.Cuts.start c.r.A ⟨p.ls, 0, []⟩ p.ls.length = c.r.top := by
      rw [← h1]; cases p.ls.length <;> rfl
    rw [e, h2, show p.ls.flatMap (·.1) = c.r.ls from lists.symm] at h
    rw [SysRows.labelsOk, h, h5]
    rfl

end QED.FourLoop.LoopB.NumberB

end
