/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCCfgG
import Mathlib.Data.List.Sections
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checks for a whole family: configurations and orders

This file is independent of the family. A family (`PFam`) has forest elements `X` with integer data
and blocks `Y`. A piece is a term `T_X` or a difference `T_X - T_XY` with the block `Y` decoupled;
a pattern is a list of pieces whose signed sum is the subtracted density.

* A configuration of a piece is one natural number `c`: the three chords (`pfBe`), the critical
  rays (`pfCr`), the two chords between which the difference gains (`pfO`, `pfI`) and the circuits
  of the lines (`pfBit`). `pfCfg` is the check of one configuration.
* The lines are grouped in classes; an order lists the largest line of each class. `pfRun` checks a
  list of orders: for each order it reads a pattern from the hint `h`, or two patterns for the two
  sides of a region `α k * α i ≤ α j ^ 2`, and looks for a configuration of every piece.
* `pfRun_sound`: if all orders pass, then for all positive parameters there is a pattern such that
  every piece has a configuration in the table for which the parameters are in its region (`PfAt`).

The hints are not trusted: a wrong hint makes the check fail.
-/

public section

namespace QED.ThreeLoopE.SetEPC

/-! ### Definitions -/

/-- The integer data of a family with forest elements `X` and blocks `Y`. -/
structure PFam (X Y : Type) where
  /-- The powers of the lines. -/
  ν : Fin 8 → ℕ
  /-- The degree bounds of the numerator. -/
  facts : List PFact
  /-- The largest number of covariances in the numerator. -/
  n : ℕ
  /-- The lines of a term. -/
  line : X → PLine
  /-- The leading parts of a term. -/
  tops : X → List PBlk
  /-- The loop momenta and the degree of a block. -/
  blk : Y → PBlk
  /-- The forest element with one more block. -/
  join : X → Y → X

/-- A piece: the term `X`, or its difference with a block decoupled. -/
abbrev PPiece (X Y : Type) := X × Option Y

/-- The lines `L`, with zero for the denominator without a parameter. -/
@[expose] def pRow (L : Fin 9 → Fin 3 → ℤ) (i : Fin 9) : Fin 3 → ℤ :=
  if i = 8 then ![0, 0, 0] else L i

/-- The chord `r` of a configuration. -/
@[expose] def pfBe (c : ℕ) (r : Fin 3) : Fin 8 := Fin.ofNat 8 ((c >>> (3 * r.val)) % 8)

/-- The chords as denominators. -/
@[expose] def pfB (c : ℕ) (r : Fin 3) : Fin 9 := (pfBe c r).castSucc

/-- The critical rays. -/
@[expose] def pfCr (c : ℕ) : Fin 3 → Bool := ![false, c.testBit 9, c.testBit 10]

/-- The chord from which a difference gains. -/
@[expose] def pfO (c : ℕ) : Fin 3 := Fin.ofNat 3 ((c >>> 11) % 4)

/-- The chord up to which a difference gains. -/
@[expose] def pfI (c : ℕ) : Fin 3 := Fin.ofNat 3 ((c >>> 13) % 4)

/-- The chord `r` may lie on the circuit of the line `e`. -/
@[expose] def pfBit (c : ℕ) (e : Fin 8) (r : Fin 3) : Bool := c.testBit (15 + 3 * e.val + r.val)

/-- A condition for the eight lines, written for evaluation. -/
@[expose] def pAll8 (p : Fin 8 → Bool) : Bool :=
  p 0 && (p 1 && (p 2 && (p 3 && (p 4 && (p 5 && (p 6 && p 7))))))

/-- The circuits of `c` contain those of the lines `M`. -/
@[expose] def pfMsk (c : ℕ) (M : Fin 9 → Fin 3 → ℤ) : Bool :=
  pAll8 fun e => pAll fun r => pfBit c e r || decide (M e.castSucc r = 0)

section Defs

variable {X Y : Type} (F : PFam X Y)

/-- **The check of one configuration** of the piece `(x, y)`. -/
@[expose] def pfCfg (x : X) : Option Y → ℕ → Bool
  | none, c => pCfgG1 F.ν F.facts F.n (F.line x) (F.tops x) (pfB c) &&
      pEval (pBas (F.line x).L (pfB c)) fun B => pfMsk c (pAct (F.line x).L B)
  | some y, c =>
      pCfgG2 F.ν F.facts F.n (F.line x) (F.line (F.join x y)) (F.tops x) (F.blk y) (pfCr c)
        (pfO c) (pfI c) (pfB c) &&
      pEval (pBas (F.line (F.join x y)).L (pfB c)) fun B =>
        pfMsk c (pAct (F.line x).L B) && pfMsk c (pAct (F.line (F.join x y)).L B)

/-- The representative of the line `e`: the element of `s` in its class. -/
@[expose] def pfRep (G : List (List (Fin 8))) (s : List (Fin 8)) (e : Fin 8) : Fin 8 :=
  match s, G with
  | m :: s, g :: G => if g.elem e then m else pfRep G s e
  | _, _ => e

/-- A region condition: `none`, or the three chords `i, j, k` and the side of
`α k * α i ≤ α j ^ 2`. -/
abbrev PfReg := Option (Bool × ℕ)

/-- The region gives the ray `t`: the chords of `c` are those of the region, and the difference
gains between the chords `u` and `v`. -/
@[expose] def pfReg (z : PfReg) (near : Bool) (u v : Fin 3) (c : ℕ) : Bool :=
  match z with
  | none => false
  | some (n, t) => (n == near) && Nat.beq (c % 512) t && decide (pfO c = u) && decide (pfI c = v)

/-- The critical rays are covered: by a line outside the first chords, or by the region. -/
@[expose] def pfRay (rep : Fin 8 → Fin 8) (rk : Fin 8 → ℕ) (z : PfReg) (c : ℕ) : Bool :=
  (!c.testBit 9 || !pAll8 (fun g => !(decide (rep g = g) && !pfBit c g 0 &&
    (pfBit c g 1 || pfBit c g 2) && Nat.ble (rk g) (rk (pfBe c 0)))) || pfReg z true 1 2 c) &&
  (!c.testBit 10 || !pAll8 (fun g => !(decide (rep g = g) && !pfBit c g 0 && !pfBit c g 1 &&
    pfBit c g 2 && (Nat.ble (rk g) (rk (pfBe c 0)) || Nat.ble (rk g) (rk (pfBe c 1))))) ||
    pfReg z false 0 1 c)

/-- The configuration `c` fits the order. -/
@[expose] def pfUse (rep : Fin 8 → Fin 8) (rk : Fin 8 → ℕ) (z : PfReg) (c : ℕ) : Bool :=
  pAll (fun r => decide (rep (pfBe c r) = pfBe c r)) &&
  decide (pfO c ≤ pfI c) &&
  Nat.ble (rk (pfBe c 0)) (rk (pfBe c 1)) && Nat.ble (rk (pfBe c 1)) (rk (pfBe c 2)) &&
  pAll8 (fun e => pAll fun r => !pfBit c e r || Nat.ble (rk (pfBe c r)) (rk e)) &&
  pfRay rep rk z c

/-- The first three independent lines of `L` in the order `o`, encoded. -/
@[expose] def pfKey (L : Fin 9 → Fin 3 → ℤ) (o : List (Fin 8)) : ℕ :=
  let u := o.headD 0
  let v := (o.find? fun e => !pAll fun r => decide
    (L u.castSucc r * L e.castSucc (r + 1) = L u.castSucc (r + 1) * L e.castSucc r)).getD 0
  let w := (o.find? fun e => decide
    (pDet ![L u.castSucc, L v.castSucc, L e.castSucc] ≠ 0)).getD 0
  u.val + 8 * v.val + 64 * w.val

variable (tab : X → Option Y → List ℕ) (pats : List (List (PPiece X Y)))

/-- Every piece of the pattern `q` has a configuration that fits the order. -/
@[expose] def pfFit (rep : Fin 8 → Fin 8) (o : List (Fin 8)) (rk : Fin 8 → ℕ) (z : PfReg)
    (q : ℕ) : Bool :=
  match pats[q]? with
  | none => false
  | some l => l.all fun p => (fun key => (tab p.1 p.2).any fun c => Nat.beq (c % 512) key &&
      pfUse rep rk z c)
        (pfKey (F.line (match p.2 with | none => p.1 | some y => F.join p.1 y)).L o)

/-- **The check of one order.** The hint is `q + 32 q' + 1024 t` with the patterns `q`, `q'` for the
two sides of the region with the chords `t`; if `q = q'`, no region is used. -/
@[expose] def pfOrd (G : List (List (Fin 8))) (s o : List (Fin 8)) (h : ℕ) : Bool :=
  let rk := fun e => o.idxOf (pfRep G s e)
  if Nat.beq (h % 32) (h / 32 % 32) then pfFit F tab pats (pfRep G s) o rk none (h % 32) else
    pfFit F tab pats (pfRep G s) o rk (some (true, h / 1024)) (h % 32) &&
      pfFit F tab pats (pfRep G s) o rk (some (false, h / 1024)) (h / 32 % 32)

/-- **The check of a list of orders**; the hint of one order has 19 bits. -/
@[expose] def pfRun (G : List (List (Fin 8))) (s : List (Fin 8)) : List (List (Fin 8)) → ℕ → Bool
  | [], _ => true
  | o :: l, h => pfOrd F tab pats G s o (h % 524288) && pfRun G s l (h / 524288)

/-- A large number from its digits to the base `10 ^ 90`, the lowest digit first. -/
@[expose] def pfNum : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 10 ^ 90 * pfNum l

end Defs

/-! ### One configuration in one order -/

/-- The parameters are in the region of the configuration `c`. -/
structure PfAt (c : ℕ) (α : Fin 8 → ℝ) : Prop where
  bit : ∀ e r, pfBit c e r = true → α e ≤ α (pfBe c r)
  le₀₁ : α (pfBe c 1) ≤ α (pfBe c 0)
  le₁₂ : α (pfBe c 2) ≤ α (pfBe c 1)
  crit : PCrit (pfCr c) (pfO c) (pfI c) fun r => Real.log (α (pfBe c r))

theorem pAll8_iff {p : Fin 8 → Bool} : pAll8 p = true ↔ ∀ e, p e = true := by
  simp [pAll8, Fin.forall_fin_succ]

private theorem gap_nonneg {x : Fin 3 → ℝ} (h1 : x 1 ≤ x 0) (h2 : x 2 ≤ x 1) {o i : Fin 3}
    (h : o ≤ i) : 0 ≤ pGap x o i := by
  have hx : x i ≤ x o := by
    fin_cases o <;> fin_cases i <;> simp at h ⊢ <;> first | assumption | exact h2.trans h1
  unfold pGap; linarith [min_le_min_right 0 hx]

/-- The chord `r` of the code `t` of three chords. -/
theorem pfBe_mod (c : ℕ) (r : Fin 3) : pfBe (c % 512) r = pfBe c r := by
  unfold pfBe
  congr 1
  simp only [Nat.shiftRight_eq_div_pow]
  fin_cases r <;> simp <;> omega

/-- The parameters are on the side of the region that `z` names. -/
@[expose] def PfRegAt (α : Fin 8 → ℝ) : PfReg → Prop
  | none => True
  | some (n, t) => decide (α (pfBe t 2) * α (pfBe t 0) ≤ α (pfBe t 1) ^ 2) = n

theorem pfUse_sound {rep : Fin 8 → Fin 8} {rk : Fin 8 → ℕ} {z : PfReg} {c : ℕ}
    {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e)
    (hrk : ∀ e f, rep f = f → rk f ≤ rk e → α e ≤ α f) (hz : PfRegAt α z)
    (h : pfUse rep rk z c = true) : PfAt c α := by
  simp only [pfUse, Bool.and_eq_true, pAll_iff, pAll8_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have bit : ∀ e r, pfBit c e r = true → α e ≤ α (pfBe c r) := fun e r hb =>
    hrk _ _ (h1 r) ((h5 e r).resolve_left (by rw [hb]; simp))
  have l1 := hrk _ _ (h1 0) h3
  have l2 := hrk _ _ (h1 1) h4
  have L : ∀ {a b : Fin 8}, α a ≤ α b → Real.log (α a) ≤ Real.log (α b) := fun h =>
    Real.log_le_log (hα _) h
  have m0 : 0 ≤ max (Real.log (α (pfBe c 0))) 0 := le_max_right _ _
  have hg := gap_nonneg (x := fun r => Real.log (α (pfBe c r))) (L l1) (L l2) h2
  have reg : ∀ {n u v}, pfReg z n u v c = true → pfO c = u ∧ pfI c = v ∧
      decide (α (pfBe c 2) * α (pfBe c 0) ≤ α (pfBe c 1) ^ 2) = n := fun {n u v} h => by
    match z, hz, h with
    | some (n', t), hz, h =>
      simp only [pfReg, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, ho⟩, hi⟩ := h
      simp only [PfRegAt, pfBe_mod] at hz
      exact ⟨ho, hi, hz⟩
  have hnr : ∀ {a b c' : Fin 8}, α a * α b ≤ α c' ^ 2 ↔
      Real.log (α a) + Real.log (α b) ≤ 2 * Real.log (α c') := fun {a b c'} => by
    rw [← Real.log_mul (hα a).ne' (hα b).ne', show 2 * Real.log (α c') = Real.log (α c' ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log_iff (mul_pos (hα a) (hα b)) (pow_pos (hα c') 2)).symm
  simp only [pfRay, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h6
  have cov : ∀ {p : Fin 8 → Bool}, (pAll8 fun g => !p g) = false → ∃ g, p g = true := fun h => by
    by_contra hc
    push Not at hc
    rw [pAll8_iff.2 fun g => by simpa using hc g] at h
    exact absurd h (by simp)
  have a1 := L l1; have a2 := L l2
  refine ⟨bit, l1, l2, fun t ht => ?_⟩
  fin_cases t
  · simp [pfCr] at ht
  · change c.testBit 9 = true at ht
    rcases h6.1 with (h | h) | h
    · rw [ht] at h; simp at h
    · obtain ⟨g, hg'⟩ := cov h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at hg'
      obtain ⟨⟨⟨q1, -⟩, q2⟩, q3⟩ := hg'
      have e1 : α (pfBe c 0) ≤ α g := hrk _ _ q1 q3
      have e2 : α g ≤ α (pfBe c 1) := q2.elim (bit g 1) fun h => (bit g 2 h).trans l2
      have e3 : α (pfBe c 1) = α (pfBe c 0) := le_antisymm l1 (e1.trans e2)
      simp only [pStep, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e3, sub_self]
      exact add_nonneg hg m0
    · obtain ⟨ho, hi, hn⟩ := reg h
      have hn := hnr.1 (of_decide_eq_true hn)
      simp only [ho, hi, pStep, pGap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      generalize Real.log (α (pfBe c 0)) = x0 at *
      generalize Real.log (α (pfBe c 1)) = x1 at *
      generalize Real.log (α (pfBe c 2)) = x2 at *
      rcases le_total x0 0 with b0 | b0 <;> rcases le_total x1 0 with b1 | b1 <;>
        rcases le_total x2 0 with b2 | b2 <;> simp only [min_eq_left, min_eq_right, max_eq_left,
          max_eq_right, b0, b1, b2] <;> linarith
  · change c.testBit 10 = true at ht
    rcases h6.2 with (h | h) | h
    · rw [ht] at h; simp at h
    · obtain ⟨g, hg'⟩ := cov h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at hg'
      obtain ⟨⟨⟨⟨q1, -⟩, -⟩, q2⟩, q3⟩ := hg'
      have e1 : α (pfBe c 1) ≤ α g := q3.elim (fun h => l1.trans (hrk _ _ q1 h)) (hrk _ _ q1)
      have e3 : α (pfBe c 2) = α (pfBe c 1) := le_antisymm l2 (e1.trans (bit g 2 q2))
      simp only [pStep, Fin.reduceFinMk, Matrix.cons_val, e3, sub_self]
      exact add_nonneg hg m0
    · obtain ⟨ho, hi, hn⟩ := reg h
      have hn := not_le.1 (mt hnr.2 (of_decide_eq_false hn))
      simp only [ho, hi, pStep, pGap, Fin.reduceFinMk, Matrix.cons_val]
      generalize Real.log (α (pfBe c 0)) = x0 at *
      generalize Real.log (α (pfBe c 1)) = x1 at *
      generalize Real.log (α (pfBe c 2)) = x2 at *
      rcases le_total x0 0 with b0 | b0 <;> rcases le_total x1 0 with b1 | b1 <;>
        rcases le_total x2 0 with b2 | b2 <;> simp only [min_eq_left, min_eq_right, max_eq_left,
          max_eq_right, b0, b1, b2] <;> linarith

/-! ### All orders -/

/-- Earlier elements of a sorted list are larger. -/
theorem pf_le_of_idxOf {α : Fin 8 → ℝ} {o : List (Fin 8)} (h : o.Pairwise fun a b => α b ≤ α a)
    {u v : Fin 8} (hu : u ∈ o) (hv : v ∈ o) (huv : o.idxOf u ≤ o.idxOf v) : α v ≤ α u := by
  have h1 := List.idxOf_lt_length_iff.2 hu
  have h2 := List.idxOf_lt_length_iff.2 hv
  rcases huv.eq_or_lt with h3 | h3
  · have : u = v := by
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
    rw [this]
  · have := List.pairwise_iff_getElem.1 h _ _ h1 h2 h3
    rwa [List.getElem_idxOf h1, List.getElem_idxOf h2] at this

/-- Every class has a largest line. -/
theorem pf_exists_rep (α : Fin 8 → ℝ) : ∀ G : List (List (Fin 8)), (∀ g ∈ G, g ≠ []) →
    ∃ s ∈ G.sections, ∀ e, (∃ g ∈ G, e ∈ g) → α e ≤ α (pfRep G s e) ∧ pfRep G s e ∈ s
  | [], _ => ⟨[], by simp, fun e ⟨g, hg, _⟩ => absurd hg (by simp)⟩
  | g :: G, h => by
    obtain ⟨s, hs, h1⟩ := pf_exists_rep α G fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨m, hm, h2⟩ : ∃ m ∈ g, ∀ e ∈ g, α e ≤ α m := by
      obtain ⟨m, hm, h2⟩ := g.toFinset.exists_max_image α
        (List.toFinset_nonempty_iff g |>.2 (h g List.mem_cons_self))
      exact ⟨m, List.mem_toFinset.1 hm, fun e he => h2 e (List.mem_toFinset.2 he)⟩
    refine ⟨m :: s, ?_, fun e he => ?_⟩
    · rw [List.mem_sections] at hs ⊢; exact List.Forall₂.cons hm hs
    · rw [pfRep]
      split_ifs with hg
      · exact ⟨h2 e (List.elem_iff.1 hg), List.mem_cons_self⟩
      · obtain ⟨g', hg', he⟩ := he
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact absurd (List.elem_iff.2 he) hg
        · exact (h1 e ⟨g', hg', he⟩).imp_right (List.mem_cons_of_mem _)

section Sound

variable {X Y : Type} {F : PFam X Y} {tab : X → Option Y → List ℕ}
  {pats : List (List (PPiece X Y))}

theorem pfFit_sound {rep : Fin 8 → Fin 8} {o : List (Fin 8)} {rk : Fin 8 → ℕ} {z : PfReg}
    {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e) (hrk : ∀ e f, rep f = f → rk f ≤ rk e → α e ≤ α f)
    (hz : PfRegAt α z) {q : ℕ} (h : pfFit F tab pats rep o rk z q = true) :
    ∃ l ∈ pats, ∀ p ∈ l, ∃ c ∈ tab p.1 p.2, PfAt c α := by
  unfold pfFit at h
  split at h
  · exact absurd h (by simp)
  · rename_i l hl
    refine ⟨l, List.mem_of_getElem? hl, fun p hp => ?_⟩
    have h1 := List.all_eq_true.1 h p hp
    simp only [List.any_eq_true, Bool.and_eq_true] at h1
    obtain ⟨c, hc, -, h2⟩ := h1
    exact ⟨c, hc, pfUse_sound hα hrk hz h2⟩

theorem pfRun_mem {G : List (List (Fin 8))} {s : List (Fin 8)} : ∀ {l : List (List (Fin 8))}
    {h : ℕ}, pfRun F tab pats G s l h = true → ∀ o ∈ l, ∃ h, pfOrd F tab pats G s o h = true
  | [], _, _, o, ho => absurd ho (by simp)
  | o' :: l, h, hr, o, ho => by
    rw [pfRun, Bool.and_eq_true] at hr
    rcases List.mem_cons.1 ho with rfl | ho
    exacts [⟨_, hr.1⟩, pfRun_mem hr.2 o ho]

/-- **The case split.** `G` are the classes of lines. -/
theorem pfRun_sound {G : List (List (Fin 8))} (hG : ∀ g ∈ G, g ≠ [])
    (hG' : ∀ e, ∃ g ∈ G, e ∈ g)
    (h : ∀ s ∈ G.sections, ∃ h, pfRun F tab pats G s s.permutations' h = true)
    {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e) :
    ∃ l ∈ pats, ∀ p ∈ l, ∃ c ∈ tab p.1 p.2, PfAt c α := by
  obtain ⟨s, hs, hr⟩ := pf_exists_rep α G hG
  have hr := fun e => hr e (hG' e)
  let r : Fin 8 → Fin 8 → Prop := fun a b => α b ≤ α a
  have : Std.Total r := ⟨fun a b => le_total (α b) (α a)⟩
  have : IsTrans (Fin 8) r := ⟨fun a b c h1 h2 => le_trans h2 h1⟩
  have : DecidableRel r := fun _ _ => Classical.propDecidable _
  obtain ⟨o, ho, ho'⟩ : ∃ o : List (Fin 8), o.Perm s ∧ o.Pairwise fun a b => α b ≤ α a :=
    ⟨_, List.perm_insertionSort r _, List.pairwise_insertionSort r _⟩
  obtain ⟨h, hh⟩ := h s hs
  obtain ⟨h, hh⟩ := pfRun_mem hh o (List.mem_permutations'.2 ho)
  have hrk : ∀ e f, pfRep G s f = f → o.idxOf (pfRep G s f) ≤ o.idxOf (pfRep G s e) →
      α e ≤ α f := fun e f hf hle => by
    have := (hr e).1.trans (pf_le_of_idxOf ho' (ho.mem_iff.2 (hr f).2) (ho.mem_iff.2 (hr e).2) hle)
    rwa [hf] at this
  unfold pfOrd at hh
  simp only at hh
  split_ifs at hh with c
  · exact pfFit_sound hα hrk (z := none) trivial hh
  · rw [Bool.and_eq_true] at hh
    cases hn : decide (α (pfBe (h / 1024) 2) * α (pfBe (h / 1024) 0) ≤ α (pfBe (h / 1024) 1) ^ 2)
    · exact pfFit_sound hα hrk (z := some (false, h / 1024)) hn hh.2
    · exact pfFit_sound hα hrk (z := some (true, h / 1024)) hn hh.1

end Sound

end QED.ThreeLoopE.SetEPC
