/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCCfgLe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One Boolean for one configuration, general form

This file is independent of the family. `pCfgG1` and `pCfgG2` are the checks `pCfg1` and `pCfg2` of
`SetEPCCfg.lean` with two changes, which f3a needs:

* the chords `o`, `i` between which a difference gains are arguments. In `pCfg2`, `i` is the first
  inner chord on a line whose momentum changes; but the lines whose damping or external momentum
  changes must also be bounded by the chord `i` (`pDiffOk`), and this can need an earlier chord;
* two more shapes of sums of known bounds are tried (`pCandG`).

`pCfgG1_le` and `pCfgG2_le` give the bounds by the majorant.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

/-! ### The checks -/

/-- The sums of known bounds that are tried: those of `pCand` and two more shapes. -/
@[expose] def pCandG (c : PIneq) (K O U : List PIneq) : List (List PIneq) :=
  pCand c K O U ++ U.flatMap (fun u => U.map fun v => [c, u, v]) ++
    K.flatMap fun k => K.flatMap fun l => U.map fun u => [k, l, u]

theorem pCandG_holds {c : PIneq} {K O U : List PIneq} {m : List ℕ} (hc : c.Holds m)
    (hK : ∀ p ∈ K, p.Holds m) (hO : ∀ p ∈ O, p.Holds m) (hU : ∀ p ∈ U, p.Holds m) :
    ∀ l ∈ pCandG c K O U, ∀ p ∈ l, p.Holds m := by
  intro l hl p hp
  simp only [pCandG, List.mem_append, List.mem_map, List.mem_flatMap] at hl
  rcases hl with (hl | hl) | hl
  · exact pCand_holds hc hK hO hU l hl p hp
  all_goals aesop

/-- **The check of a single term**, with the sums `pCandG`. -/
@[expose] def pCfgG1 (ν : Fin 8 → ℕ) (facts : List PFact) (n : ℕ) (X : PLine) (TX : List PBlk)
    (b : Fin 3 → Fin 9) : Bool :=
  pEval (pBas X.L b) fun B => pEval9 (pAct X.L B) fun M =>
  pEvalL (pLev M) fun lv => pEvalK (pKind M X.e X.dm b) fun k =>
  let l := pFacts facts B
  let K := pCons l true
  decide (pDet B ^ 2 = 1) && pEval (pBas M b) (fun R => pChk M X.e b R) &&
  (TX.all fun Y => pBlkOk Y B && pCap K (pInn Y.J B) Y.n) &&
  pRays (pCandG (pCd n) K (pCons l.reverse false) (TX.flatMap fun Y => pTops (pInn Y.J B) Y.n))
    ν k lv (fun _ => false) false 0 0

/-- **The check of a difference**: `X` is the term, `X'` the term with the block `Y` decoupled. The
difference gains between the chords `o` and `i`. -/
@[expose] def pCfgG2 (ν : Fin 8 → ℕ) (facts : List PFact) (n : ℕ) (X X' : PLine) (TX : List PBlk)
    (Y : PBlk) (cr : Fin 3 → Bool) (o i : Fin 3) (b : Fin 3 → Fin 9) : Bool :=
  pEval (pBas X'.L b) fun B => pEval9 (pAct X.L B) fun M =>
  pEval9 (pAct X'.L B) fun M' =>
  pEvalL (pLev M) fun lv => pEvalK (pKind M X.e X.dm b) fun k =>
  pEvalL (pLev M') fun lv' => pEvalK (pKind M' X'.e X'.dm b) fun k' =>
  let l := pFacts facts B
  let K := pCons l true
  let Lo := pCons l.reverse false
  let I := pInn Y.J B
  let U := TX.flatMap fun Y => pTops (pInn Y.J B) Y.n
  decide (pDet B ^ 2 = 1) && pEval (pBas M b) (fun R => pChk M X.e b R) &&
  pEval (pBas M' b) (fun R => pChk M' X'.e b R) &&
  (TX.all fun Y => pBlkOk Y B && pCap K (pInn Y.J B) Y.n) && pBlkOk Y B && pCap K I Y.n &&
  pDiffOk M M' X.e X'.e X.dm X'.dm I (pOut M M' I) o i &&
  pRays (pCandG (pCd n) K Lo U) ν k lv cr true o i &&
  pRays (pCandG (pCd n) K Lo (pTops I Y.n ++ U)) ν k' lv' cr true o i &&
  pRays (pCandG (pCd n) K Lo (pLows I Y.n ++ U)) ν k lv cr false o i &&
  pRays (pCandG (pCd n) K Lo (((pMnW I).map Neg.neg, -1) :: U)) ν k lv cr false o i

/-! ### Soundness -/

variable {ν : Fin 8 → ℕ} {facts : List PFact} {n : ℕ} {N : MvPolynomial (Fin 10) ℤ}
  {b : Fin 3 → Fin 9}

/-- **A checked term is bounded by the majorant.** -/
theorem pCfgG1_le (hν : ∀ e, 1 ≤ ν e) (hf : ∀ f ∈ facts, f.Holds N)
    (hN : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ n) {X : PLine} {TX : List PBlk}
    (h : pCfgG1 ν facts n X TX b = true) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β d, PReg (pAct X.L (pBas X.L b)) b β → ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * Real.log (β e.castSucc)) * ‖(X.term TX N).val d β‖ ≤
        C * Real.exp (-∑ e : Fin 8, 1 / 400 * |Real.log (β e.castSucc)|) := by
  simp only [pCfgG1, pEval_eq, pEval9_eq, pEvalL_eq, pEvalK_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hB, hR⟩, hT⟩, hr⟩ := h
  change pDet (pBas X.L b) ^ 2 = 1 at hB
  change pChk (pAct X.L (pBas X.L b)) X.e b _ = true at hR
  obtain ⟨C, hC, hb⟩ := single_le hν ((X.term TX N).act (pBas X.L b)) b _ _ _ (fun _ => false)
    fun m hm => by
      obtain ⟨h1, h2⟩ := gPhi_pTop N TX (fun Y hY => (hT Y hY).1) hm
      have hK := pCons_holds hf (fun _ => id) true h1
      exact pCond_of hr (pCandG_holds (pCd_holds hN h1) hK
        (pCons_holds hf (fun _ => List.mem_reverse.1) false h1) (pU_holds hK hT h2))
  refine ⟨C, hC, fun β d hβ hd => ?_⟩
  have ha := pAt_chk (TX := TX) (N := N) hR hβ
  have := hb β _ _ d ha (fun t ht => absurd ht (by simp)) hd
  rwa [val_chk hB ha] at this

/-- **A checked difference is bounded by the majorant.** -/
theorem pCfgG2_le (hν : ∀ e, 1 ≤ ν e) (hf : ∀ f ∈ facts, f.Holds N)
    (hN : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ n) {X X' : PLine} {TX : List PBlk} {Y : PBlk}
    {cr : Fin 3 → Bool} {o i : Fin 3} (h : pCfgG2 ν facts n X X' TX Y cr o i b = true) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β d, PReg (pAct X.L (pBas X'.L b)) b β →
        PReg (pAct X'.L (pBas X'.L b)) b β → PCrit cr o i (fun r => Real.log (β (b r))) →
        ‖d - 4‖ ≤ 1 / 50 →
        Real.exp (∑ e, (ν e : ℝ) * Real.log (β e.castSucc)) *
          ‖(X.term TX N).val d β - (X'.term (Y :: TX) N).val d β‖ ≤
        C * Real.exp (-∑ e : Fin 8, 1 / 400 * |Real.log (β e.castSucc)|) := by
  simp only [pCfgG2, pEval_eq, pEval9_eq, pEvalL_eq, pEvalK_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hR⟩, hR'⟩, hT⟩, hY⟩, hcap⟩, hD⟩, r1⟩, r2⟩, r3⟩, r4⟩ := h
  change pDet (pBas X'.L b) ^ 2 = 1 at hB
  change pChk (pAct X.L (pBas X'.L b)) X.e b _ = true at hR
  change pChk (pAct X'.L (pBas X'.L b)) X'.e b _ = true at hR'
  have hY' : ∀ a r, pBas X'.L b a r = 0 ∨ Y.J a = pInn Y.J (pBas X'.L b) r := by
    rw [pBlkOk, decide_eq_true_eq] at hY; exact hY
  have hoi := hD
  simp only [pDiffOk, Bool.and_eq_true, decide_eq_true_eq] at hoi
  have hoi := hoi.1.1.1.1.1
  have base : ∀ m ∈ (gPhi (pBas X'.L b) (pTop TX N)).support, _ := fun m hm => by
    obtain ⟨h1, h2⟩ := gPhi_pTop N TX (fun Y hY => (hT Y hY).1) hm
    have hK := pCons_holds hf (fun _ => id) true h1
    exact And.intro hK (And.intro (pCons_holds hf (fun _ => List.mem_reverse.1) false h1)
      (And.intro (pCd_holds hN h1) (pU_holds hK hT h2)))
  obtain ⟨C, hC, hb⟩ := diff_le hν ((X.term TX N).act (pBas X'.L b))
    ((X'.term (Y :: TX) N).act (pBas X'.L b)) b _ _ _ _ _ _ cr _ _ hoi
    (pBW (pInn Y.J (pBas X'.L b))) Y.n (component_gPhi hY' Y.n (pTop TX N)).symm
    (fun m hm hw => by
      obtain ⟨hK, hO, hc, hU⟩ := base m hm
      have h1 := pCap_sound hcap hK
      have h2 := pLin_in (pInn Y.J (pBas X'.L b)) m
      have h3 := pLin_split (pInn Y.J (pBas X'.L b)) m
      have h0 : 0 ≤ pLin (pCrW (pInn Y.J (pBas X'.L b))) (pVec m) := by
        have n : ∀ i, (0 : ℤ) ≤ m i := fun i => Int.natCast_nonneg _
        have := n 0; have := n 1; have := n 2; have := n 4; have := n 5; have := n 7
        simp only [pLin, pCrW, pVec, List.zipWith_cons_cons, List.zipWith_nil_left,
          List.sum_cons, List.sum_nil]
        split_ifs <;> simp <;> positivity
      rcases pCross_or (pInn Y.J (pBas X'.L b)) m with h4 | h4 | h4
      · exact Or.inr ⟨pCond_of r1 (pCandG_holds hc hK hO hU), h4⟩
      · refine Or.inl (pCond_of r4 (pCandG_holds hc hK hO (List.forall_mem_cons.2 ⟨⟨rfl, ?_⟩, hU⟩)))
        rw [pLin_neg _ rfl]; exact neg_le_neg h4
      · refine Or.inl (pCond_of r3 (pCandG_holds hc hK hO (List.forall_mem_append.2 ⟨?_, hU⟩)))
        intro p hp
        simp only [pLows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨rfl, by simp only; omega⟩
        · exact ⟨rfl, h4⟩)
    fun m hm hw => by
      obtain ⟨hK, hO, hc, hU⟩ := base m hm
      have hT' := pTops_holds hcap hK hw
      refine ⟨pCond_of r1 (pCandG_holds hc hK hO hU), pCond_of r2 (pCandG_holds hc hK hO
        (List.forall_mem_append.2 ⟨hT', hU⟩)), fun r hr => ?_⟩
      have h1 : pLin (pCrW (pInn Y.J (pBas X'.L b))) (pVec m) ≤ 0 :=
        (hT' (pCrW (pInn Y.J (pBas X'.L b)), 0)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
      have n : ∀ i, (0 : ℤ) ≤ m i := fun i => Int.natCast_nonneg _
      have a0 := n 0; have a1 := n 1; have a2 := n 2
      have a4 := n 4; have a5 := n 5; have a7 := n 7
      generalize pInn Y.J (pBas X'.L b) = I at h1 hr
      simp only [pLin, pCrW, pVec, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
        List.sum_nil] at h1
      have : (m (![0, 1, 2] r) : ℤ) ≤ 0 := by
        clear r2 r3 r4 r1 hD hR hR' hT hcap base hoi
        fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hr ⊢ <;>
          simp only [hr, ite_true] at h1 <;> split_ifs at h1 <;> simp at h1 ⊢ <;> omega
      omega
  refine ⟨C, hC, fun β d hβ hβ' hcr hd => ?_⟩
  have ha := pAt_chk (TX := TX) (N := N) hR hβ
  have ha' := pAt_chk (TX := Y :: TX) (N := N) hR' hβ'
  have := hb β _ _ d ha ha' hcr (pDiff_of ha ha' (by
    simpa only [PTerm.act, PLine.term, gAct_eq] using hD)) hd
  rwa [val_chk hB ha, val_chk hB ha'] at this

end QED.ThreeLoopE.SetEPC
