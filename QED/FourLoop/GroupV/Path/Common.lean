/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MeanRelation
public import QED.FourLoop.GroupV.Path.MeanMove
public import QED.FourLoop.GroupV.Path.MeanZero
import Mathlib.Tactic.IntervalCases

/-!
# The common constants of the sectors: finite tests

The test `checkSource` looks up relations, changes of the momenta and zero sectors in three trees.
Here the entries of these trees are tested against the family of integrals. For each entry one gives
the data from which it is made, in a second tree of the same shape. `sources_of_tests` says that
then every entry that can be looked up is true.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-- A test for the entries of two trees of the same shape. -/
def LookupTree.all2 {α β : Type} (f : α → β → Bool) : LookupTree α → LookupTree β → Bool
  | .nil, .nil => true
  | .node a l r, .node b l' r' => f a b && (LookupTree.all2 f l l' && LookupTree.all2 f r r')
  | _, _ => false

/-- A property that follows from the test of each entry holds for every entry that can be looked up.
-/
theorem LookupTree.get_all2 {α β : Type} {f : α → β → Bool} {P : α → Prop} (hP : ∀ a b,
    f a b = true → P a) (d : α) (hd : P d) :
    ∀ (t : LookupTree α) (s : LookupTree β), LookupTree.all2 f t s = true → ∀ i,
        P (LookupTree.get d t i) := by
  intro t
  induction t with
  | nil => intro _ _ _; exact hd
  | node a l r ihl ihr =>
    intro s h i
    cases s with
    | nil => simp [LookupTree.all2] at h
    | node b l' r' =>
      simp only [LookupTree.all2, Bool.and_eq_true] at h
      have h1 : LookupTree.get d (.node a l r) i = if Nat.beq i 0 = true then a else
          if Nat.beq (i.pred % 2) 0 = true then LookupTree.get d l (i.pred / 2) else LookupTree.get
              d r (i.pred / 2) := by
        simp only [← QED.Algebra.CompactCert.rec_eq]
        rfl
      rw [h1]
      split_ifs
      exacts [hP a b h.1, ihl l' h.2.1 _, ihr r' h.2.2 _]

/-- The subtree with the number `i` at the depth `n`: the binary digits of `i`, the lowest first,
say left (`0`) or right (`1`). -/
def LookupTree.subtree {α : Type} : ℕ → ℕ → LookupTree α → LookupTree α
  | 0, _, t => t
  | _ + 1, _, .nil => .nil
  | n + 1, i, .node _ l r =>
    Nat.rec (LookupTree.subtree n (i / 2) l) (fun _ _ => LookupTree.subtree n (i / 2) r) (i % 2)

/-- The test of the entries above the depth `n`. -/
def LookupTree.all2Above {α β : Type} (f : α → β → Bool) : ℕ → LookupTree α → LookupTree β → Bool
  | 0, _, _ => true
  | _ + 1, .nil, .nil => true
  | n + 1, .node a l r, .node b l' r' =>
    f a b && (LookupTree.all2Above f n l l' && LookupTree.all2Above f n r r')
  | _ + 1, _, _ => false

/-- **The test in parts**: the entries above the depth `n`, and each subtree at this depth. -/
theorem LookupTree.all2_of_subtrees {α β : Type} {f : α → β → Bool} :
    ∀ (n : ℕ) (t : LookupTree α) (s : LookupTree β), LookupTree.all2Above f n t s = true →
      (∀ i < 2 ^ n, LookupTree.all2 f (t.subtree n i) (s.subtree n i) = true) →
      LookupTree.all2 f t s = true
  | 0, _, _, _, h => h 0 (by simp)
  | _ + 1, .nil, .nil, _, _ => rfl
  | _ + 1, .nil, .node _ _ _, h, _ => absurd h (by simp [LookupTree.all2Above])
  | _ + 1, .node _ _ _, .nil, h, _ => absurd h (by simp [LookupTree.all2Above])
  | n + 1, .node a l r, .node b l' r', h, h1 => by
    simp only [LookupTree.all2Above, Bool.and_eq_true] at h
    simp only [LookupTree.all2, Bool.and_eq_true]
    refine ⟨h.1, LookupTree.all2_of_subtrees n l l' h.2.1 fun i hi => ?_,
      LookupTree.all2_of_subtrees n r r' h.2.2 fun i hi => ?_⟩
    · have h2 := h1 (2 * i) (by rw [pow_succ]; omega)
      have h3 : 2 * i % 2 = 0 := by omega
      have h4 : 2 * i / 2 = i := by omega
      simp only [LookupTree.subtree, h3, h4] at h2
      exact h2
    · have h2 := h1 (2 * i + 1) (by rw [pow_succ]; omega)
      have h3 : (2 * i + 1) % 2 = 1 := by omega
      have h4 : (2 * i + 1) / 2 = i := by omega
      simp only [LookupTree.subtree, h3, h4] at h2
      exact h2

end QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.Path

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (dgt dgt_add_ones dgt_lt dgt_testBit testBit_three)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The test of a change of the momenta: the numbers of its two families are below 17, and the
finite check of the change is accepted. -/
def checkFamilyChange (m : Chg) : Bool := Nat.blt m.k 17 && (Nat.blt m.k' 17 &&
  prob.chOk (prob.tab m.k') m)

/-- The changes of an accepted list are correct. -/
theorem familyChange_of_check {cs : List Chg} (h : cs.all checkFamilyChange = true) :
    ∀ m ∈ cs, m.k < 17 ∧ m.k' < 17 ∧ prob.ChgOk m := fun m hm => by
  have h1 := List.all_eq_true.1 h m hm
  simp only [checkFamilyChange, Bool.and_eq_true, Nat.blt_eq] at h1
  exact ⟨h1.1, h1.2.1, Prob.good rfl h1.2.2⟩

/-- The relation "label minus the same label", used for a change of the momenta alone. The constant
is `16 ^ 14`, the label without a shift. -/
def selfTemplate : TemplateTerms := .c 72057594037927936 1 0 .z .z (.c 72057594037927936 0 1 .z .z
    .z)

/-- The test of a relation: `(i, j)` are the numbers of the derivative and of the vector; for `none`
it is `selfTemplate`. -/
noncomputable def checkTemplate (q : Template) : Option (ℕ × ℕ) → Bool
  | none => decide (q.t = selfTemplate)
  | some (i, j) => if h : q.h < 17 then Nat.blt i 4 && (Nat.ble j 4 &&
      (decide (q.t = templateOf (prob.relTerms q.h (scal ⟨q.h, h⟩) 0 i j)) && (smallTemplate q.t &&
      (Nat.ble (coeffBudget (templateBound q.t)) 2500 &&
      (prob.relTerms q.h (scal ⟨q.h, h⟩) 0 i j).all fun u => u.lin.all fun w => Nat.blt w.2.2.natAbs
          4096)))) else false

/-- The test of a change: `(c, w)` are the number of the change in the list and the powers of the
numerators. -/
def checkChange (cs : List Chg) (T : MomentumChange) (u : ℕ × ℕ) : Bool := match cs[u.1]? with
  | none => false
  | some m => decide (changeOf m u.2 = T) && checkNumerators m u.2 T

/-- The test of a zero sector. -/
def checkZeroSectorEntry (Z : ZeroSector) (_ : Unit) : Bool := if h : Z.h < 17 then checkZeroSector
    ⟨Z.h, h⟩ Z else false

/-- The conjunction used by the packed tests is Boolean conjunction. -/
private theorem packed_and (a b : Bool) : lazyAnd a b = (a && b) := by
  cases a <;> rfl

/-- The two bit tests exclude zero and the digits above thirteen. -/
private theorem nibble_bounds {n : ℕ} (hn : n < 16)
    (hupper : (n.testBit 1 && n.testBit 2 && n.testBit 3) = false)
    (hlower : ((n.testBit 0 || n.testBit 1) || (n.testBit 2 || n.testBit 3)) = true) :
    1 ≤ n ∧ n ≤ 13 := by
  have hn₀ : n ≠ 0 := by
    rintro rfl
    exact Bool.noConfusion hlower
  refine ⟨by omega, ?_⟩
  by_contra! h
  interval_cases n <;> exact Bool.noConfusion hupper

/-- The low-bit mask selects the low bit in each of the fourteen digits. -/
private theorem label_mask_bit {a : ℕ} (ha : a < 14) :
    (4803839602528529 : ℕ).testBit (4 * a) = true := by
  interval_cases a <;> rfl

/-- The numerator mask selects the high bit in each of the last three digits. -/
private theorem numerator_mask_bit {a : ℕ} (ha : a < 14) (hnum : 11 ≤ a) :
    (38421334321004544 : ℕ).testBit (4 * a + 3) = true := by
  interval_cases a <;> rfl

/-- A checked label has digits in `[1, 13]` and nonpositive numerator powers. -/
private theorem okX_bounds {x : ℕ} (hx : validSeed x = true) :
    (∀ a < 14, 1 ≤ dgt x a ∧ dgt x a ≤ 13) ∧
      (∀ a < 14, 11 ≤ a → dgt x a ≤ 6) := by
  simp only [validSeed, packed_and, Bool.and_eq_true, Nat.beq_eq] at hx
  have hd (a : ℕ) (ha : a < 14) : 1 ≤ dgt x a ∧ dgt x a ≤ 13 := by
    have hu : (((x >>> 1) &&& (x >>> 2) &&& (x >>> 3)) &&& 4803839602528529).testBit
        (4 * a) = (0 : ℕ).testBit (4 * a) :=
      congrArg (fun n : ℕ => n.testBit (4 * a)) hx.1
    let o := x ||| (x >>> 1)
    have hl : ((o ||| (o >>> 2)) &&& 4803839602528529).testBit (4 * a) =
        (4803839602528529 : ℕ).testBit (4 * a) :=
      congrArg (fun n : ℕ => n.testBit (4 * a)) hx.2.1
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, label_mask_bit ha, Bool.and_true,
      Nat.zero_testBit] at hu
    simp only [o, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, label_mask_bit ha,
      Bool.and_true, ← Nat.add_assoc] at hl
    have hb (b : ℕ) (hb : b < 4) : x.testBit (b + 4 * a) = (dgt x a).testBit b := by
      rw [Nat.add_comm, dgt_testBit _ _ _ hb]
    have hb₀ : x.testBit (4 * a) = (dgt x a).testBit 0 := by
      simpa only [Nat.zero_add] using hb 0 (by omega)
    rw [hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hu
    rw [hb₀, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hl
    exact nibble_bounds (dgt_lt x a) hu hl
  refine ⟨hd, fun a ha hnum => ?_⟩
  have hn : ((x + 4803839602528529) &&& 38421334321004544).testBit (4 * a + 3) =
      (0 : ℕ).testBit (4 * a + 3) := congrArg (fun n : ℕ => n.testBit (4 * a + 3)) hx.2.2
  simp only [Nat.testBit_and, numerator_mask_bit ha hnum, Bool.and_true, Nat.zero_testBit] at hn
  rw [show (4803839602528529 : ℕ) = QED.Algebra.CompactCert.onesN 14 from rfl, testBit_three,
    dgt_add_ones 14 x (fun j hj => (hd j hj).2.trans (by omega)) a ha,
    decide_eq_false_iff_not] at hn
  omega

/-- The relation "label minus the same label" is true. It is not a relation of integration by parts.
-/
theorem selfTemplate_true {F : ℕ → ℂ} {z e : ℂ} {h : ℕ} : TemplateTrue F z e ⟨h, selfTemplate⟩ := by
  refine ⟨?_, ?_, fun x hx _ u hu => ?_, fun x _ _ => ?_⟩
  · have h1 : smallTemplate selfTemplate = true := by decide +kernel
    exact h1
  · have h1 : coeffBudget (templateBound selfTemplate) ≤ 2500 := by decide +kernel
    exact h1
  · have h1 : u.1 = 72057594037927936 := by
      simp only [selfTemplate, TemplateTerms.list, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl
    rw [h1, Nat.add_sub_cancel]
    exact fun a ha => ((okX_bounds hx).1 a ha).2.trans (by norm_num)
  · have h1 (A B : ℂ) : A + B = B + A := add_comm _ _
    simp only [selfTemplate, TemplateTerms.val, TemplateTerms.list, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    ring

/-- **Every entry that can be looked up is true.** The default entries are the roots of the trees.
-/
theorem sources_of_tests {cs : List Chg} {q : Template} {T : MomentumChange} {Z : ZeroSector}
    {lq rq : LookupTree Template} {lm rm : LookupTree MomentumChange} {lz rz : LookupTree
    ZeroSector}
    {eq : LookupTree (Option (ℕ × ℕ))} {em : LookupTree (ℕ × ℕ)} {ez : LookupTree Unit}
    (hc : ∀ m ∈ cs, m.k < 17 ∧ m.k' < 17 ∧ prob.ChgOk m)
    (hq : (LookupTree.node q lq rq).all2 checkTemplate eq = true) (hm : (LookupTree.node T lm
        rm).all2 (checkChange cs) em = true)
    (hz : (LookupTree.node Z lz rz).all2 checkZeroSectorEntry ez = true) {d z : ℝ} (hd : Irr d)
        (hd0 : 0 < d) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∀ i, TemplateTrue (prob.packVal 14 d z) z ((d : ℂ) - 4) (LookupTree.get q (.node q lq rq) i)) ∧
    (∀ i, MomentumChangeTrue (prob.packVal 14 d z) z (LookupTree.get T (.node T lm rm) i)) ∧
    ∀ i, ZeroSectorTrue (prob.packVal 14 d z) (LookupTree.get Z (.node Z lz rz) i) := by
  have h1 (a : Template) (b : Option (ℕ × ℕ)) (h : checkTemplate a b = true) : TemplateTrue
      (prob.packVal 14 d z) z ((d : ℂ) - 4) a := by
    rcases b with _ | ⟨i, j⟩
    · obtain ⟨h0, t⟩ := a
      obtain rfl : t = selfTemplate := of_decide_eq_true h
      exact selfTemplate_true
    · simp only [checkTemplate] at h
      split_ifs at h with h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact templateSound ⟨a.h, h2⟩ i j a (Nat.blt_eq.mp h.1) (Nat.ble_eq.mp h.2.1) rfl h.2.2.1
          h.2.2.2.1 (Nat.ble_eq.mp h.2.2.2.2.1) h.2.2.2.2.2 d z hd hz1
  have h2 (a : MomentumChange) (b : ℕ × ℕ) (h : checkChange cs a b = true) : MomentumChangeTrue
      (prob.packVal 14 d z) z a := by
    unfold checkChange at h
    split at h
    · cases h
    · rename_i m hm
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨c1, c2, c3⟩ := hc m (List.mem_of_getElem? hm)
      exact momentumChangeSound ⟨m.k, c1⟩ ⟨m.k', c2⟩ m b.2 a rfl rfl c3 h.1 h.2 d z hd hd0 hz0 hz1
  have h3 (a : ZeroSector) (b : Unit) (h : checkZeroSectorEntry a b = true) : ZeroSectorTrue
      (prob.packVal 14 d z) a := by
    unfold checkZeroSectorEntry at h
    split_ifs at h with h4
    exact zeroSectorSound ⟨a.h, h4⟩ a h d z hd hd0 hz1
  have r1 : (∃ b, checkTemplate q b = true) := by
    cases eq with
    | nil => simp [LookupTree.all2] at hq
    | node b _ _ => exact ⟨b, by simp only [LookupTree.all2, Bool.and_eq_true] at hq; exact hq.1⟩
  have r2 : (∃ b, checkChange cs T b = true) := by
    cases em with
    | nil => simp [LookupTree.all2] at hm
    | node b _ _ => exact ⟨b, by simp only [LookupTree.all2, Bool.and_eq_true] at hm; exact hm.1⟩
  have r3 : (∃ b, checkZeroSectorEntry Z b = true) := by
    cases ez with
    | nil => simp [LookupTree.all2] at hz
    | node b _ _ => exact ⟨b, by simp only [LookupTree.all2, Bool.and_eq_true] at hz; exact hz.1⟩
  exact ⟨LookupTree.get_all2 h1 q (r1.elim (h1 q)) _ _ hq, LookupTree.get_all2 h2 T (r2.elim (h2 T))
      _ _ hm,
    LookupTree.get_all2 h3 Z (r3.elim (h3 Z)) _ _ hz⟩

end QED.FourLoop.GroupV.Path

end
