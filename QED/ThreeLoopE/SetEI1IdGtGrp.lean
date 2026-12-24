/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedList
public import QED.Polylog.MovingWordRename
public import QED.ThreeLoopE.SetEI1IdGtGrp0
public import QED.ThreeLoopE.SetEI1IdGtTab

/-!
# The replaced group of the step in `s`, chart `gt`

`idGtN` is "replacement minus group". The group is
`[17, 12, 9] + [17, 23, 9] - [17, 0, 9] - [17, 9] ([5] + [15] + [24])`, and the pair `(9, 17)` is
not in the table `idGtS`. The letters `5`, `15`, `24` have the product `1`, so the last term is
zero. In the sum of the three words of length three the pair `(9, 17)` cancels (`familyGroup`).

`idGtN_eval_of`: the value of `idGtN` is zero, for every family with the table `idGtS`.
-/

public section

open Set Real QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordFamily
open QED.Polylog.MwordSum QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

/-- A product with the letter `17`. -/
private def grpBad (q : List ℤ × List (List ℕ) × List ℕ) : Bool :=
  q.2.1.any fun w => w.any fun i => Nat.beq i 17

/-- The number of a constant letter as a limit letter. -/
@[expose] def grpLim : ℕ → ℕ
  | 26 => 2
  | 27 => 3
  | 28 => 4
  | 29 => 5
  | n => n

/-- The constant letters. -/
@[expose] def grpConst (i : ℕ) : Bool :=
  Nat.beq i 0 || Nat.beq i 1 || Nat.beq i 26 || Nat.beq i 27 || Nat.beq i 28 || Nat.beq i 29

/-- A product of words in constant letters as a term of a formal sum. -/
private def grpTerm (q : List ℤ × List (List ℕ) × List ℕ) : MwordKey × List ℤ :=
  (q.2.2 :: q.2.1.foldr (fun a => insAtom (a.map grpLim)) [], q.1)

/-- The atom `[1]`, whose value is zero, does not occur. -/
private def grpNo1 (p : MwordKey × List ℤ) : Bool :=
  p.1.tail.all fun a => !Nat.beq (cmpWord a [1]) 0

/-- The words `[17, x, 9]` with their coefficients. -/
private def grpX : List (ℤ × ℕ) := [(1, 12), (1, 23), (-1, 0)]

/-- The expansion of the sum of the words `grpX`. -/
private def grpSum : MwordSum :=
  grpX.flatMap fun p => (fibSkip idGtS 17 9 [17, p.2, 9]).map fun t => (t.1, t.2.map (p.1 * ·))

private theorem grp_bad : (idGtN.toInput idGtA1).filter grpBad =
    [([-1], [[17, 12, 9]], []), ([-1], [[17, 23, 9]], []), ([1], [[17, 0, 9]], []),
     ([1], [[17, 9], [5]], []), ([1], [[17, 9], [24]], []), ([1], [[17, 9], [15]], [])] := by
  decide +kernel

private theorem grp_const : ((idGtN.toInput idGtA1).filter (fun q => !grpBad q)).all
    (fun q => q.2.1.all fun w => w.all grpConst) = true := by decide +kernel

private theorem grp_equal : MwordSum.equal
    ((((idGtN.toInput idGtA1).filter fun q => !grpBad q).map grpTerm).filter grpNo1)
      (grpSum.filter grpNo1) = true := by decide +kernel

private theorem grp_skip : MwordSum.equal (skipKer idGtS 17 9 grpX) [] = true := by decide +kernel

private theorem sum_filter {α : Type*} (p : α → Bool) (f : α → ℝ) (L : List α) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun a => !p a).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h, ih] <;> ring

private theorem value_no1 {Λ : ℕ → ℝ} (h : Λ 1 = 1) (Y : List ℕ → ℝ) (S : MwordSum) :
    value 0 Λ Y (S.filter grpNo1) = S.value 0 Λ Y := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    cases hp : grpNo1 p with
    | true => rw [List.filter_cons_of_pos hp, value_cons, value_cons, ih]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), value_cons, ih]
      obtain ⟨a, ha, h1⟩ : ∃ a ∈ p.1.tail, cmpWord a [1] = 0 := by
        simpa [grpNo1] using hp
      have h2 : (p.1.tail.map fun w => mwordInf (w.map Λ)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.2 ⟨a, ha, by
          rw [cmpWord_eq h1, List.map_cons, List.map_nil, h, mwordInf_c1]⟩)
      rw [keyValue, h2]; ring

/-- **Replacement minus group is zero.** The hypotheses on the letters: the family, the constant
letters, and the product of the letters `5`, `15`, `24`. -/
theorem idGtN_eval_of {B : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}
    (h : MwordFamily idGtS B 0 c c' K Λ) {s : ℝ} (hs : s ∈ Ioo 0 B)
    (h1 : Λ 1 = 1) (hc : ∀ i, grpConst i = true → c i s = Λ (grpLim i))
    (hp : c 5 s * c 15 s * c 24 s = 1) :
    idGtN.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) s) fun id =>
      mwordInf ((dec 5 (idGtA1.code id)).map (c · s))) = 0 := by
  have hB : 0 < B := hs.1.trans hs.2
  have hT : idGtS.ok = true := idGtS_ok
  have hpos (i : ℕ) (h0 : 0 < i) (hi : i < idGtS.lead.length) : 0 < c i s := h.pos i h0 hi s hs
  rw [Sum.eval_toInput (s := 0) (fun v => mwordK K 0 v s) (fun w => mwordInf (w.map (c · s)))
    (by simp) (by decide +kernel), sum_filter grpBad, grp_bad]
  have hlog : mwordInf [c 5 s] + mwordInf [c 24 s] + mwordInf [c 15 s] = 0 := by
    have p5 := hpos 5 (by norm_num) (by decide)
    have p15 := hpos 15 (by norm_num) (by decide)
    have p24 := hpos 24 (by norm_num) (by decide)
    rw [mwordInf_singleton p5, mwordInf_singleton p24, mwordInf_singleton p15]
    have := congrArg log hp
    rw [log_mul (by positivity) p24.ne', log_mul p5.ne' p15.ne', log_one] at this
    linarith
  have hG := familyGroup h hB hT (d := 17) (l := 9) (X := grpX) grp_skip (by decide +kernel) hs
  have hR : (((idGtN.toInput idGtA1).filter fun q => !grpBad q).map fun q => poly 0 q.1 *
      ((q.2.1.map fun w => mwordInf (w.map (c · s))).prod * mwordK K 0 q.2.2 s)).sum =
        grpSum.value 0 Λ fun v => mwordK K 0 v s := by
    rw [← value_no1 h1 _ grpSum, ← value_eq_of_equal grp_equal, value_no1 h1, value, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have hq' := List.all_eq_true.1 grp_const q hq
    simp only [Function.comp_apply, grpTerm, keyValue, List.headD_cons, List.tail_cons,
      foldr_insAtom_prod]
    rw [mul_comm (List.prod _)]
    congr 3
    refine List.map_congr_left fun w hw => ?_
    rw [List.map_map]
    exact congrArg mwordInf (List.map_congr_left fun i hi =>
      hc i (List.all_eq_true.1 (List.all_eq_true.1 hq' w hw) i hi))
  have hS : grpSum.value 0 Λ (fun v => mwordK K 0 v s) = (grpX.map fun p => (p.1 : ℝ) *
      (fibSkip idGtS 17 9 [17, p.2, 9]).value 0 Λ fun w => mwordK K 0 w s).sum := by
    have hm (m : ℤ) (S : MwordSum) (Y : List ℕ → ℝ) :
        value 0 Λ Y (S.map fun t => (t.1, t.2.map (m * ·))) = m * S.value 0 Λ Y := by
      induction S with
      | nil => simp
      | cons t S ih => rw [List.map_cons, value_cons, value_cons, ih, poly_map_mul]; ring
    simp only [grpSum, grpX, List.flatMap_cons, List.flatMap_nil, value_append, hm, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, value_nil]
  rw [hR, hS, ← hG]
  simp only [grpX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, poly_cons, poly_nil, mwordK_nil]
  push_cast
  linear_combination mwordInf [c 17 s, c 9 s] * hlog

end QED.ThreeLoopE
