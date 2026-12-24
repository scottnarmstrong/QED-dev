/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCCfg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The bound of a checked configuration

This file is independent of the family. If the Boolean `pCfg1` (or `pCfg2`) of a configuration is
true, then the term (or the difference of the term and the term with a block decoupled), with the
powers of the line parameters, is at most a constant times `exp (-Σ |log β e| / 400)` where the
lines are ordered as the chart demands (`PReg`), uniformly for `|d - 4| ≤ 1 / 50`.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

/-- The region of the parameters where the lines `b` are the ordered chords of the lines `M`. -/
structure PReg (M : Fin 9 → Fin 3 → ℤ) (b : Fin 3 → Fin 9) (β : Fin 9 → ℝ) : Prop where
  pos : ∀ e : Fin 8, 0 < β e.castSucc
  last : β 8 = 0
  le₀₁ : β (b 1) ≤ β (b 0)
  le₁₂ : β (b 2) ≤ β (b 1)
  ord : ∀ i r, M i r ≠ 0 → β i ≤ β (b r)

/-- The term with the integer data `X` and the leading parts `TX` of the numerator `N`. -/
@[expose] noncomputable def PLine.term (X : PLine) (TX : List PBlk)
    (N : MvPolynomial (Fin 10) ℤ) : PTerm := ⟨X.L, X.e, X.dm, pTop TX N⟩

variable {ν : Fin 8 → ℕ} {facts : List PFact} {n : ℕ} {N : MvPolynomial (Fin 10) ℤ}
  {b : Fin 3 → Fin 9}

/-- The data of a term in a chart, from the check. -/
theorem pAt_chk {X : PLine} {TX : List PBlk} {B R : Fin 3 → Fin 3 → ℤ}
    (h : pChk (pAct X.L B) X.e b R = true) {β : Fin 9 → ℝ} (hr : PReg (pAct X.L B) b β) :
    PAt ((X.term TX N).act B) b R (pKind (pAct X.L B) X.e X.dm b) (pLev (pAct X.L B)) β
      (fun r => Real.log (β (b r))) fun e => Real.log (β e.castSucc) := by
  simp only [pChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : (X.term TX N).act B = ⟨pAct X.L B, X.e, X.dm, gPhi B (pTop TX N)⟩ := by
    rw [PTerm.act, gAct_eq]; rfl
  rw [e]
  exact pAt_of ⟨pAct X.L B, X.e, X.dm, gPhi B (pTop TX N)⟩ h1 (fun i => abs_le.2 (h2 i)) h4
    hr.pos hr.last h3 hr.le₀₁ hr.le₁₂ hr.ord

theorem val_chk {t : PTerm} {B R : Fin 3 → Fin 3 → ℤ} {k : Fin 8 → PKind} {lev : Fin 8 → Fin 3}
    {β : Fin 9 → ℝ} {x : Fin 3 → ℝ} {y : Fin 8 → ℝ} (hB : pDet B ^ 2 = 1)
    (h : PAt (t.act B) b R k lev β x y) (d : ℂ) : (t.act B).val d β = t.val d β := by
  refine PTerm.val_act t (pB_det hB) ?_ d
  have h1 : 0 < gU (gAct t.L B) β := lt_of_lt_of_le (by positivity) h.U_ge
  rw [gU_gAct (pB_det hB)] at h1
  exact h1.ne'

/-- The bounds of the leading parts, from the check. -/
theorem pU_holds {K : List PIneq} {B : Fin 3 → Fin 3 → ℤ} {m : Fin 10 →₀ ℕ} {TX : List PBlk}
    (hK : ∀ p ∈ K, p.Holds (pVec m))
    (h : ∀ Y ∈ TX, pBlkOk Y B = true ∧ pCap K (pInn Y.J B) Y.n = true)
    (hw : ∀ Y ∈ TX, Finsupp.weight (pBW (pInn Y.J B)) m = Y.n) :
    ∀ p ∈ TX.flatMap fun Y => pTops (pInn Y.J B) Y.n, p.Holds (pVec m) := fun p hp => by
  obtain ⟨Y, hY, hp⟩ := List.mem_flatMap.1 hp
  exact pTops_holds (h Y hY).2 hK (hw Y hY) p hp

/-- **A checked term is bounded by the majorant.** -/
theorem pCfg1_le (hν : ∀ e, 1 ≤ ν e) (hf : ∀ f ∈ facts, f.Holds N)
    (hN : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ n) {X : PLine} {TX : List PBlk}
    (h : pCfg1 ν facts n X TX b = true) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β d, PReg (pAct X.L (pBas X.L b)) b β → ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * Real.log (β e.castSucc)) * ‖(X.term TX N).val d β‖ ≤
        C * Real.exp (-∑ e : Fin 8, 1 / 400 * |Real.log (β e.castSucc)|) := by
  simp only [pCfg1, pEval_eq, pEval9_eq, pEvalL_eq, pEvalK_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hB, hR⟩, hT⟩, hr⟩ := h
  change pDet (pBas X.L b) ^ 2 = 1 at hB
  change pChk (pAct X.L (pBas X.L b)) X.e b _ = true at hR
  obtain ⟨C, hC, hb⟩ := single_le hν ((X.term TX N).act (pBas X.L b)) b _ _ _ (fun _ => false)
    fun m hm => by
      obtain ⟨h1, h2⟩ := gPhi_pTop N TX (fun Y hY => (hT Y hY).1) hm
      have hK := pCons_holds hf (fun _ => id) true h1
      exact pCond_of hr (pCand_holds (pCd_holds hN h1) hK
        (pCons_holds hf (fun _ => List.mem_reverse.1) false h1) (pU_holds hK hT h2))
  refine ⟨C, hC, fun β d hβ hd => ?_⟩
  have ha := pAt_chk (TX := TX) (N := N) hR hβ
  have := hb β _ _ d ha (fun t ht => absurd ht (by simp)) hd
  rwa [val_chk hB ha] at this

/-- A monomial with a covariance or a mean that the decoupled term does not have. -/
theorem pCross_or (I : Fin 3 → Bool) (m : Fin 10 →₀ ℕ) :
    PCross I m ∨ 1 ≤ pLin (pMnW I) (pVec m) ∨ pLin (pCrW I) (pVec m) ≤ 0 := by
  have n : ∀ i, (0 : ℤ) ≤ m i := fun i => Int.natCast_nonneg _
  by_cases hs : ∀ r, I r = true → m (![0, 1, 2] r) = 0
  · by_cases hc : ∃ r q, I r ≠ I q ∧
        m ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q) ≠ 0
    · exact Or.inl ⟨hs, hc⟩
    · push Not at hc
      have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
      have c0 := hc 0 1; have c1 := hc 0 2; have c2 := hc 1 2
      right; right
      simp [pLin, pCrW, pVec] at s0 s1 s2 c0 c1 c2 ⊢
      cases h0 : I 0 <;> cases h1 : I 1 <;> cases h2 : I 2 <;> simp_all
  · push Not at hs
    obtain ⟨r, hr, hm⟩ := hs
    right; left
    have h1 : (1 : ℤ) ≤ m (![0, 1, 2] r) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have a0 := n 0; have a1 := n 1; have a2 := n 2
    simp only [pLin, pMnW, pVec, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
      List.sum_nil, zero_mul, add_zero]
    fin_cases r <;> simp at h1 hr <;> simp only [hr, ite_true] <;> split_ifs <;> simp <;> linarith

/-- **A checked difference is bounded by the majorant.** -/
theorem pCfg2_le (hν : ∀ e, 1 ≤ ν e) (hf : ∀ f ∈ facts, f.Holds N)
    (hN : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ n) {X X' : PLine} {TX : List PBlk} {Y : PBlk}
    {cr : Fin 3 → Bool} (h : pCfg2 ν facts n X X' TX Y cr b = true) :
    ∃ o i : Fin 3, o = pLast (pOut (pAct X.L (pBas X'.L b)) (pAct X'.L (pBas X'.L b))
        (pInn Y.J (pBas X'.L b))) ∧
      i = pFst (pIns (pAct X.L (pBas X'.L b)) (pAct X'.L (pBas X'.L b))
        (pInn Y.J (pBas X'.L b))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ β d, PReg (pAct X.L (pBas X'.L b)) b β →
        PReg (pAct X'.L (pBas X'.L b)) b β → PCrit cr o i (fun r => Real.log (β (b r))) →
        ‖d - 4‖ ≤ 1 / 50 →
        Real.exp (∑ e, (ν e : ℝ) * Real.log (β e.castSucc)) *
          ‖(X.term TX N).val d β - (X'.term (Y :: TX) N).val d β‖ ≤
        C * Real.exp (-∑ e : Fin 8, 1 / 400 * |Real.log (β e.castSucc)|) := by
  simp only [pCfg2, pEval_eq, pEval9_eq, pEvalL_eq, pEvalK_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hR⟩, hR'⟩, hT⟩, hY⟩, hcap⟩, hD⟩, r1⟩, r2⟩, r3⟩, r4⟩ := h
  refine ⟨_, _, rfl, rfl, ?_⟩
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
      · exact Or.inr ⟨pCond_of r1 (pCand_holds hc hK hO hU), h4⟩
      · refine Or.inl (pCond_of r4 (pCand_holds hc hK hO (List.forall_mem_cons.2 ⟨⟨rfl, ?_⟩, hU⟩)))
        rw [pLin_neg _ rfl]; exact neg_le_neg h4
      · refine Or.inl (pCond_of r3 (pCand_holds hc hK hO (List.forall_mem_append.2 ⟨?_, hU⟩)))
        intro p hp
        simp only [pLows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨rfl, by simp only; omega⟩
        · exact ⟨rfl, h4⟩)
    fun m hm hw => by
      obtain ⟨hK, hO, hc, hU⟩ := base m hm
      have hT' := pTops_holds hcap hK hw
      refine ⟨pCond_of r1 (pCand_holds hc hK hO hU), pCond_of r2 (pCand_holds hc hK hO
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
