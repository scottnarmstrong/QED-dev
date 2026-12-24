/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCPiece
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decidable conditions for a chart

This file is independent of the family. All conditions of `single_le` and `diff_le` which do not
involve the parameters are finite checks on the integer data of the lines:

* `pChartOk` and `pAt_of`: the chart, the smallest chord `pLev` and the decay `pKind` of each line;
* `pDiffOk` and `pDiff_of`: the comparison of two terms;
* `pEnt`, `pRays` and `pCond_of`: the six ray conditions, from the degree bounds of the numerator.
  A ray condition is a sum of at most three known bounds; the possible sums are listed in `pRec`.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open SetEGauss

/-! ### Data of a chart -/

/-- The lines in new loop momenta, written for evaluation. -/
@[expose] def pAct (L : Fin 9 → Fin 3 → ℤ) (B : Fin 3 → Fin 3 → ℤ) : Fin 9 → Fin 3 → ℤ :=
  fun i r => L i 0 * B 0 r + L i 1 * B 1 r + L i 2 * B 2 r

theorem gAct_eq (L : Fin 9 → Fin 3 → ℤ) (B : Fin 3 → Fin 3 → ℤ) : gAct L B = pAct L B := by
  funext i r; simp [gAct, gActV, pAct, Fin.sum_univ_three]

/-- The conditions for a chart that do not involve the parameters. -/
@[expose] def pChartOk (L : Fin 9 → Fin 3 → ℤ) (b : Fin 3 → Fin 9) (R : Fin 3 → Fin 3 → ℤ) : Bool :=
  decide (∀ i r, -3 ≤ L i r ∧ L i r ≤ 3) &&
  decide (∀ r s, R r 0 * L (b 0) s + R r 1 * L (b 1) s + R r 2 * L (b 2) s =
    if r = s then 1 else 0) &&
  decide (R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 1 2 = 0) && decide (∀ r t, -3 ≤ R r t ∧ R r t ≤ 3) &&
  decide (b 0 ≠ b 1 ∧ b 0 ≠ b 2 ∧ b 1 ≠ b 2)

theorem pChart_of {L : Fin 9 → Fin 3 → ℤ} {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ}
    (h : pChartOk L b R = true) {β : Fin 9 → ℝ} (nn : ∀ i, 0 ≤ β i) (pos : ∀ r, 0 < β (b r))
    (h01 : β (b 1) ≤ β (b 0)) (h12 : β (b 2) ≤ β (b 1))
    (ord : ∀ i r, L i r ≠ 0 → β i ≤ β (b r)) : PChart L β b R := by
  simp only [pChartOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6⟩, h7, h8, h9⟩ := h
  refine ⟨nn, pos, h01, h12, fun i r => abs_le.2 (h1 i r), ord, ?_, ?_, ?_,
    fun r t => abs_le.2 (h6 r t)⟩
  · intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [eq_comm]
  · intro r s; rw [Fin.sum_univ_three]; exact h2 r s
  · intro r t hrt
    fin_cases r <;> fin_cases t <;> simp at hrt ⊢ <;> assumption

/-- The smallest chord on the circuit of a line. -/
@[expose] def pLev (L : Fin 9 → Fin 3 → ℤ) (e : Fin 8) : Fin 3 :=
  if L e.castSucc 2 ≠ 0 then 2 else if L e.castSucc 1 ≠ 0 then 1 else 0

/-- The trial momenta. -/
@[expose] def pTrial : List (Fin 3 → ℤ) :=
  [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, 1, 0],
    ![1, 0, 1], ![0, 1, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1], ![-1, 1, 0], ![-1, 0, 1],
    ![0, -1, 1], ![-1, -1, 0], ![-1, 0, -1], ![0, -1, -1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1],
    ![-1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- Some trial momentum gives decay on the line `i`, with smallest chord `l`. -/
@[expose] def pWit (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (i : Fin 9) (l : Fin 3) : Bool :=
  pTrial.any fun v => decide ((0 < l → v 0 = 0) ∧ (1 < l → v 1 = 0)) &&
    decide (1 ≤ e i * (L i 0 * v 0 + L i 1 * v 1 + L i 2 * v 2)) &&
    decide (∀ j, 0 ≤ e j * (L j 0 * v 0 + L j 1 * v 1 + L j 2 * v 2))

/-- The decay of a line. -/
@[expose] def pKind (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (dm : Fin 9 → Bool)
    (b : Fin 3 → Fin 9) (i : Fin 8) : PKind :=
  if dm i.castSucc then (if b (pLev L i) = i.castSucc then .kill else .damped)
  else if e i.castSucc ≠ 0 ∧ pWit L e i.castSucc (pLev L i) = true then
    (if b (pLev L i) = i.castSucc then .kill else .electron)
  else .free

theorem trial_mem {v : Fin 3 → ℤ} (h : v ∈ pTrial) (r : Fin 3) : |v r| ≤ 1 := by
  have : ∀ v ∈ pTrial, ∀ r, |v r| ≤ 1 := by decide
  exact this v h r

private theorem wit_dec {t : PTerm} {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ} {β : Fin 9 → ℝ}
    (ch : PChart t.L β b R) {i : Fin 9} {l : Fin 3} (h : pWit t.L t.e i l = true) :
    β i ^ 2 / (729 * β (b l)) ≤ gF t.L t.e β / gU t.L β := by
  simp only [pWit, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨v, hv, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ch.trial_line (trial_mem hv) (fun r hr => ?_) (fun j => ?_) ?_
  · fin_cases l <;> fin_cases r <;> simp at hr h0 h1 ⊢ <;> assumption
  · rw [Fin.sum_univ_three]; exact h3 j
  · rw [Fin.sum_univ_three]; exact h2

/-- **The data of a term in a chart, from the finite checks.** -/
theorem pAt_of (t : PTerm) {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ}
    (h : pChartOk t.L b R = true) (he : ∀ i, |t.e i| ≤ 1)
    (hl : ∀ e : Fin 8, t.L e.castSucc (pLev t.L e) ≠ 0) {β : Fin 9 → ℝ}
    (pos : ∀ e : Fin 8, 0 < β e.castSucc) (h8 : β 8 = 0) (hb : ∀ r, b r ≠ 8)
    (h01 : β (b 1) ≤ β (b 0)) (h12 : β (b 2) ≤ β (b 1))
    (ord : ∀ i r, t.L i r ≠ 0 → β i ≤ β (b r)) :
    PAt t b R (pKind t.L t.e t.dm b) (pLev t.L) β (fun r => Real.log (β (b r)))
      fun e => Real.log (β e.castSucc) := by
  have nn : ∀ i, 0 ≤ β i := fun i => by
    refine Fin.lastCases ?_ (fun e => (pos e).le) i
    exact h8.symm.le
  have pb : ∀ r, 0 < β (b r) := fun r => by
    have := hb r
    revert this
    refine Fin.lastCases (fun h => absurd rfl h) (fun e _ => pos e) (b r)
  have ch := pChart_of h nn pb h01 h12 ord
  have ho : ∀ e, β e.castSucc ≤ β (b (pLev t.L e)) := fun e => ord _ _ (hl e)
  have F0 : 0 ≤ gF t.L t.e β / gU t.L β := by
    have h1 := ch.pMat.mean_sq (gVec t.L t.e β) 0
    rw [← gF_div] at h1
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (pb 0).le (sq_nonneg _)).trans h1) (by norm_num)
  have D0 : ∀ i, (if t.dm i then β i else 0) ≤ t.ex β := fun i => by
    refine (Finset.single_le_sum (f := fun i => if t.dm i then β i else 0)
      (fun i _ => ?_) (Finset.mem_univ i)).trans (le_add_of_nonneg_left F0)
    split_ifs; exacts [nn i, le_rfl]
  have F1 : gF t.L t.e β / gU t.L β ≤ t.ex β :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by split_ifs; exacts [nn i, le_rfl])
  refine ⟨ch, he, fun r => (Real.exp_log (pb r)).symm, fun e => Real.log_le_log (pos e) (ho e),
    fun e hk => ?_, fun e => ?_⟩
  · unfold pKind at hk
    split_ifs at hk with a1 a2 a3 a4
    · rw [a2]
    · rw [a4]
  · have a := pos e; have c := pb (pLev t.L e)
    have ex2 : Real.exp (2 * Real.log (β e.castSucc) - Real.log (β (b (pLev t.L e)))) =
        β e.castSucc ^ 2 / β (b (pLev t.L e)) := by
      rw [Real.exp_sub, Real.exp_log c, two_mul, Real.exp_add, Real.exp_log a, sq]
    unfold pKind
    split_ifs with a1 a2 a3 a4
    · have := D0 e.castSucc
      rw [ite_eq_left a1] at this
      simp only [PKind.dec]
      rw [a2, Real.exp_log a]; linarith
    · have := D0 e.castSucc
      rw [ite_eq_left a1] at this
      simp only [PKind.dec]
      rw [Real.exp_log a]; linarith
    · have := (wit_dec ch a3.2).trans F1
      simp only [PKind.dec]
      rw [a4] at this ⊢
      rw [Real.exp_log a]
      refine le_trans (le_of_eq ?_) this
      field_simp
    · have := (wit_dec ch a3.2).trans F1
      simp only [PKind.dec]
      rw [ex2]
      refine le_trans (le_of_eq ?_) this
      field_simp
    · simp only [PKind.dec, mul_zero]; exact F0.trans F1

/-! ### The comparison of two terms -/

/-- Some chord from `i` on lies on the circuit of the line `j`. -/
@[expose] def pIn (L L' : Fin 9 → Fin 3 → ℤ) (i : Fin 3) (j : Fin 9) : Prop :=
  ∃ r, i ≤ r ∧ (L j r ≠ 0 ∨ L' j r ≠ 0)

instance (L L' : Fin 9 → Fin 3 → ℤ) (i : Fin 3) (j : Fin 9) : Decidable (pIn L L' i j) := by
  unfold pIn; infer_instance

/-- The conditions for the comparison of two terms. -/
@[expose] def pDiffOk (L L' : Fin 9 → Fin 3 → ℤ) (e e' : Fin 9 → ℤ) (dm dm' : Fin 9 → Bool)
    (I O : Fin 3 → Bool) (o i : Fin 3) : Bool :=
  decide (o ≤ i) && decide (∀ r, O r = true → r ≤ o ∧ I r = false) &&
  decide (∀ j r s, I r ≠ I s → L' j r * L' j s = 0) &&
  decide (∀ j r s, L j r * L j s ≠ L' j r * L' j s → (O r = true ∨ O s = true) ∧
    (O r = true ∨ I r = true) ∧ (O s = true ∨ I s = true) ∧ pIn L L' i j) &&
  decide (∀ j q, e j * L j q ≠ e' j * L' j q → (O q = true ∨ I q = true) ∧ pIn L L' i j) &&
  decide (∀ j, dm j ≠ dm' j → pIn L L' i j)

theorem pDiff_of {t t' : PTerm} {b : Fin 3 → Fin 9} {R R' : Fin 3 → Fin 3 → ℤ}
    {k k' : Fin 8 → PKind} {lev lev' : Fin 8 → Fin 3} {β : Fin 9 → ℝ} {x : Fin 3 → ℝ}
    {y : Fin 8 → ℝ} {I O : Fin 3 → Bool} {o i : Fin 3} (h : PAt t b R k lev β x y)
    (h' : PAt t' b R' k' lev' β x y)
    (hd : pDiffOk t.L t'.L t.e t'.e t.dm t'.dm I O o i = true) : PDiff t t' b I O o i β := by
  simp only [pDiffOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hd
  have ai := h.ch.pos i
  have hin : ∀ j, pIn t.L t'.L i j → β j ≤ β (b i) := fun j ⟨r, hr, hL⟩ =>
    (hL.elim (h.ch.ord j r) (h'.ch.ord j r)).trans (h.ch.le_of_le hr)
  have s1 : ∀ j r, |(t.L j r : ℝ)| ≤ 3 := fun j r => by exact_mod_cast h.ch.size j r
  have s2 : ∀ j r, |(t'.L j r : ℝ)| ≤ 3 := fun j r => by exact_mod_cast h'.ch.size j r
  have sum9 : ∀ {f : Fin 9 → ℝ} {c : ℝ}, (∀ j, |f j| ≤ c) → |∑ j, f j| ≤ 9 * c := fun hf =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun j _ => hf j).trans (le_of_eq (by simp)))
  refine ⟨⟨h.mat, h'.mat, ai, h.ch.le_of_le h1, fun r hr => h.ch.le_of_le (h2 r hr).1,
    fun r hr => (h2 r hr).2, fun r s hrs => ?_, fun r s hrs => ?_, fun r s => ?_, h.vec, h'.vec,
    fun q hq => ?_, fun q => ?_⟩, ?_⟩
  · simp only [gMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (t'.L j r : ℝ) * t'.L j s = 0 := by exact_mod_cast h3 j r s hrs
    rw [this, mul_zero]
  · by_contra hc
    refine hrs ?_
    simp only [gMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : t.L j r * t.L j s = t'.L j r * t'.L j s := by
      by_contra hne
      obtain ⟨a, b, c, -⟩ := h4 j r s hne
      exact hc ⟨a, b, c⟩
    have : (t.L j r : ℝ) * t.L j s = t'.L j r * t'.L j s := by exact_mod_cast this
    rw [this]
  · simp only [gMat, Matrix.of_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (sum9 (c := 18 * β (b i)) fun j => ?_).trans (le_of_eq (by ring))
    by_cases hne : t.L j r * t.L j s = t'.L j r * t'.L j s
    · have : (t.L j r : ℝ) * t.L j s = t'.L j r * t'.L j s := by exact_mod_cast hne
      rw [this]; simp; exact ai.le
    · rw [abs_mul, abs_of_nonneg (h.ch.nn j)]
      have a1 : |(t.L j r : ℝ) * t.L j s - t'.L j r * t'.L j s| ≤ 18 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul (s1 j r) (s1 j s) (abs_nonneg _) (by norm_num)
        have := mul_le_mul (s2 j r) (s2 j s) (abs_nonneg _) (by norm_num)
        linarith
      rw [mul_comm (18 : ℝ)]
      exact mul_le_mul (hin j (h4 j r s hne).2.2.2) a1 (abs_nonneg _) ai.le
  · by_contra hc
    refine hq ?_
    simp only [gVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : t.e j * t.L j q = t'.e j * t'.L j q := by
      by_contra hne
      exact hc (h5 j q hne).1
    have : (t.e j : ℝ) * t.L j q = t'.e j * t'.L j q := by exact_mod_cast this
    rw [this]
  · simp only [gVec, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (sum9 (c := 18 * β (b i)) fun j => ?_).trans (le_of_eq (by ring))
    by_cases hne : t.e j * t.L j q = t'.e j * t'.L j q
    · have : (t.e j : ℝ) * t.L j q = t'.e j * t'.L j q := by exact_mod_cast hne
      rw [this]; simp; exact ai.le
    · rw [abs_mul, abs_of_nonneg (h.ch.nn j)]
      have e1 : |(t.e j : ℝ)| ≤ 1 := by exact_mod_cast h.he j
      have e2 : |(t'.e j : ℝ)| ≤ 1 := by exact_mod_cast h'.he j
      have a1 : |(t.e j : ℝ) * t.L j q - t'.e j * t'.L j q| ≤ 18 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul e1 (s1 j q) (abs_nonneg _) (by norm_num)
        have := mul_le_mul e2 (s2 j q) (abs_nonneg _) (by norm_num)
        linarith
      rw [mul_comm (18 : ℝ)]
      exact mul_le_mul (hin j (h5 j q hne).2) a1 (abs_nonneg _) ai.le
  · rw [← Finset.sum_sub_distrib]
    refine sum9 fun j => ?_
    have nn := h.ch.nn j
    by_cases hj : t.dm j = t'.dm j
    · rw [hj, sub_self, abs_zero]; exact ai.le
    · have := hin j (h6 j hj)
      split_ifs <;> simp [abs_of_nonneg nn, this, ai.le]

/-! ### The ray conditions -/

/-- A linear inequality `Σ c i * m i ≤ n` for the exponents of the nine variables. -/
abbrev PIneq := List ℤ × ℤ

/-- The value of a linear form on the exponents. -/
@[expose] def pLin (c : List ℤ) (m : List ℕ) : ℤ := 
  (List.zipWith (fun (a : ℤ) (b : ℕ) => a * (b : ℤ)) c m).sum

/-- The exponents of the nine variables. -/
@[expose] def pVec (m : Fin 10 →₀ ℕ) : List ℕ := [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

/-- `p` holds for the exponents `m`. -/
@[expose] def PIneq.Holds (p : PIneq) (m : List ℕ) : Prop := p.1.length = 9 ∧ pLin p.1 m ≤ p.2

/-- The sum of the inequalities in a list. -/
@[expose] def pSum : List PIneq → PIneq
  | [] => ([0, 0, 0, 0, 0, 0, 0, 0, 0], 0)
  | p :: l => (List.zipWith (· + ·) p.1 (pSum l).1, p.2 + (pSum l).2)

private theorem len9 {c : List ℤ} (h : c.length = 9) : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8,
    c = [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
  match c, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8], _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem pSum_holds {m : Fin 10 →₀ ℕ} : ∀ l : List PIneq, (∀ p ∈ l, p.Holds (pVec m)) →
    (pSum l).Holds (pVec m)
  | [], _ => by simp [pSum, PIneq.Holds, pLin, pVec]
  | p :: l, h => by
    have ih := pSum_holds l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    obtain ⟨c, n⟩ := p
    obtain ⟨hc, hc'⟩ := hp
    obtain ⟨hs, hs'⟩ := ih
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ := len9 hc
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hd⟩ := len9 hs
    rw [hd] at hs'
    refine ⟨by simp [pSum, hd], ?_⟩
    simp only [pSum, hd]
    simp [pLin, pVec] at hc' hs' ⊢
    linarith

/-- The list `l` of inequalities implies `g ≤ N`. -/
@[expose] def pImp (l : List PIneq) (g : List ℤ) (N : ℤ) : Bool :=
  decide ((pSum l).2 ≤ N) && (List.zipWith (fun a b => decide (a ≤ b)) g (pSum l).1).all id &&
    decide (g.length = 9)

theorem pImp_sound {l : List PIneq} {g : List ℤ} {N : ℤ} (h : pImp l g N = true)
    {m : Fin 10 →₀ ℕ} (hl : ∀ p ∈ l, p.Holds (pVec m)) : pLin g (pVec m) ≤ N := by
  simp only [pImp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hs, hs'⟩ := pSum_holds l hl
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ := len9 h3
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hd⟩ := len9 hs
  rw [hd] at hs' h2
  refine le_trans ?_ (hs'.trans h1)
  simp at h2
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2
  simp only [pLin, pVec, List.zipWith_cons_cons, List.sum_cons]
  have n : ∀ i, (0 : ℤ) ≤ m i := fun i => Int.natCast_nonneg _
  gcongr

/-- The degree along the momenta `S`; `s` says whether the means are counted. -/
@[expose] def pWtV (s : Bool) (S : Fin 3 → Bool) : List ℤ :=
  let z := fun r => if S r then (1 : ℤ) else 0
  let u := fun r => if s then z r else 0
  [u 0, u 1, u 2, 2 * z 0, z 0 + z 1, z 0 + z 2, 2 * z 1, z 1 + z 2, 2 * z 2]

/-- One of the inequalities in the list implies the claim. -/
@[expose] def pEnt (F : List (List PIneq)) (g : List ℤ) (N : ℤ) : Bool := F.any fun l => pImp l g N

/-- Twice the exponent of the ray `t` towards large momenta, without the numerator. -/
@[expose] def pTot (ν : Fin 8 → ℕ) (lev : Fin 8 → Fin 3) (t : Fin 3) : ℤ :=
  (([0, 1, 2] : List (Fin 3)).map fun r => if t ≤ r then
    2 * (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map fun e =>
      if lev e = r then (ν e : ℤ) else 0).sum - 4 else 0).sum

/-- Twice the exponent of the ray `t` towards small momenta, without the numerator. -/
@[expose] def pTotI (ν : Fin 8 → ℕ) (k : Fin 8 → PKind) (lev : Fin 8 → Fin 3) (t : Fin 3) : ℤ :=
  (([0, 1, 2] : List (Fin 3)).map fun r => if r ≤ t then
    (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map fun e =>
      if lev e = r then (k e).rate (ν e) else 0).sum - 4 else 0).sum

/-- **The check of the six rays.** -/
@[expose] def pRays (F : List (List PIneq)) (ν : Fin 8 → ℕ) (k : Fin 8 → PKind)
    (lev : Fin 8 → Fin 3) (cr : Fin 3 → Bool) (g : Bool) (o i : Fin 3) : Bool :=
  (([0, 1, 2] : List (Fin 3)).all fun t => pEnt F ((pWtV true fun r => decide (r ≤ t)).map Neg.neg)
    (-1 - pTotI ν k lev t)) &&
  ([0, 1, 2] : List (Fin 3)).all fun t => pEnt F (pWtV false fun r => decide (t ≤ r))
    (pTot ν lev t - if (decide (o < t ∧ t ≤ i) && g) || (!decide (o < t ∧ t ≤ i) && cr t)
      then 0 else 1)

private theorem all3 {p : Fin 3 → Bool} (h : ([0, 1, 2] : List (Fin 3)).all p = true) (t : Fin 3) :
    p t = true := by
  rw [List.all_eq_true] at h
  exact h t (by fin_cases t <;> simp)

/-- **The ray conditions from the check.** -/
theorem pCond_of {F : List (List PIneq)} {ν : Fin 8 → ℕ} {k : Fin 8 → PKind} {lev : Fin 8 → Fin 3}
    {cr : Fin 3 → Bool} {g : Bool} {o i : Fin 3} (h : pRays F ν k lev cr g o i = true)
    {m : Fin 10 →₀ ℕ} (hm : ∀ l ∈ F, ∀ p ∈ l, p.Holds (pVec m)) : PCond ν k lev cr g o i m := by
  simp only [pRays, Bool.and_eq_true] at h
  have ent : ∀ {g N}, pEnt F g N = true → pLin g (pVec m) ≤ N := fun hg => by
    simp only [pEnt, List.any_eq_true] at hg
    obtain ⟨l, hl, h⟩ := hg
    exact pImp_sound h (hm l hl)
  have s8 : ∀ f : Fin 8 → ℤ, (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map f).sum = ∑ e, f e :=
    fun f => by simp [Fin.sum_univ_succ]
  refine ⟨fun t => ?_, fun t => ⟨_, rfl, ?_⟩⟩
  · have h1 := ent (all3 h.1 t)
    simp only [pTotI, s8] at h1
    generalize (fun r => ∑ e, if lev e = r then (k e).rate (ν e) else 0) = A at *
    fin_cases t <;> simp [Fin.sum_univ_three, pLin, pVec, pWtV, pG, pS] at h1 ⊢ <;> linarith
  · have h1 := ent (all3 h.2 t)
    simp only [pTot, s8] at h1
    have h2 : pLin (pWtV false fun r => decide (t ≤ r)) (pVec m) =
        ∑ r, if t ≤ r then (pG m r : ℤ) else 0 := by
      fin_cases t <;> simp [Fin.sum_univ_three, pLin, pVec, pWtV, pG] <;> ring
    have h3 : (∑ r, if t ≤ r then 2 * (∑ e, if lev e = r then (ν e : ℤ) else 0) - 4 - pG m r
        else 0) = (([0, 1, 2] : List (Fin 3)).map fun r => if t ≤ r then
          2 * (∑ e, if lev e = r then (ν e : ℤ) else 0) - 4 else 0).sum -
            ∑ r, if t ≤ r then (pG m r : ℤ) else 0 := by
      simp only [Fin.sum_univ_three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split_ifs <;> ring
    rw [h2] at h1
    rw [h3]
    generalize (([0, 1, 2] : List (Fin 3)).map fun r => if t ≤ r then
      2 * (∑ e, if lev e = r then (ν e : ℤ) else 0) - 4 else 0).sum = S at h1 ⊢
    by_cases hD : o < t ∧ t ≤ i
    · left
      refine ⟨hD, ?_, ?_⟩
      · split_ifs at h1 <;> linarith
      · cases g
        · right; simp [hD] at h1; linarith
        · left; rfl
    · right
      by_cases hc : cr t = true
      · right
        refine ⟨hD, ?_, hc⟩
        split_ifs at h1 <;> linarith
      · left
        refine ⟨hD, ?_⟩
        simp [hD, hc] at h1; linarith

end QED.ThreeLoopE.SetEPC
