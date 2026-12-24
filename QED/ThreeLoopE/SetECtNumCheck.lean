/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumItems
public import QED.ThreeLoopE.SetETraceCheckKin
public import QED.ThreeLoopE.SetECtNumPoint
public import QED.ThreeLoopE.SetETraceLabels
public import QED.Algebra.IBPCertPoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The kernel check of a counterterm piece

A piece is a list of lines. Its items are grouped by their denominators, and for every group the
trace is a claimed polynomial in the denominators, checked by `Check.ctCheckT` of
`QED/ThreeLoopE/SetETraceCheckDefs.lean`. The resulting Laurent polynomial is compared with the
certificate target and the omitted scaleless terms, label by label (`ctFinal`).

The momenta are those of a three-loop family `fam` at `k₃ = 0`: the numbers `0, 1, 3, 4, 5` of the
first family are the denominators of `f2a`, and `0, 1, 3, 4, 6` of the eighth those of `f2b`.

## Main statement

* `ctItems_sound`, `ctFinal_sound`.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace Check QED.Algebra.IBPCert

/-! ### Items of a piece -/

/-- The momentum numbers of the propagators on a line. -/
@[expose] def ctKey (w : List (ℕ × ℤ)) : List ℕ :=
  (w.filter fun l => decide (l.2 ≠ 0)).map fun l => l.1 - 10

theorem ctKap_eq (D : ℕ → ℂ) : ∀ w, ctKap D w = ((ctKey w).map fun e => (D e)⁻¹).prod
  | [] => rfl
  | (l, s) :: w => by
    by_cases hs : s = 0
    · simp [ctKap, ctKey, hs, ctKap_eq D w]
    · simp [ctKap, ctKey, hs, ctKap_eq D w]

/-- The items of a list of lines, with all their denominators. -/
@[expose] def ctPiece (ph : List ℕ) (pd : List ℕ) (ls : List (List (ℕ × ℤ))) : List CtItem :=
  ls.flatMap fun w => (ctItems ph w).map fun x => (pd ++ ctKey w ++ x.1, x.2)

theorem ctPiece_sum (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (ph pd : List ℕ)
    (ls : List (List (ℕ × ℤ))) :
    ((ctPiece ph pd ls).map (ctVal v D)).sum = (pd.map fun e => (D e)⁻¹).prod *
      (ls.map fun w => ctKap D w * ((ctItems ph w).map (ctVal v D)).sum).sum := by
  have h : ∀ (w : List (ℕ × ℤ)) (l : List CtItem),
      ((l.map fun x => (pd ++ ctKey w ++ x.1, x.2)).map (ctVal v D)).sum =
        (pd.map fun e => (D e)⁻¹).prod * (ctKap D w * (l.map (ctVal v D)).sum) := by
    intro w l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [ctVal, List.map_append, List.prod_append, ctKap_eq]
      ring
  unfold ctPiece
  induction ls with
  | nil => simp
  | cons w ls ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, h, List.map_cons,
      List.sum_cons]
    ring

/-! ### Groups -/

/-- The exponents of the nine denominators. -/
@[expose] def ctExps (k : List ℕ) : List ℕ := [k.count 0, k.count 1, k.count 2, k.count 3,
  k.count 4, k.count 5, k.count 6, k.count 7, k.count 8]

/-- The contraction of all the words in a list of items. -/
@[expose] noncomputable def ctRun (l : List CtItem) : Trie :=
  List.rec (motive := fun _ => Trie) .nil (fun x _ ih => ih.strict (run x.2.1 x.2.2.1 x.2.2.2)) l

/-- The conditions on an item. -/
@[expose] def ctOk (x : CtItem) : Bool :=
  x.1.all (fun e => decide (e < 9)) && (decide x.2.1.Nodup &&
    (x.2.1.all (fun m => decide (20 ≤ m)) && x.2.1.all fun m => decide (x.2.2.2.count m = 2)))

theorem ctRun_trace (v : ℕ → Fin 4 → ℂ) : ∀ l : List CtItem, (∀ x ∈ l, ctOk x = true) →
    ((ctRun l).den (matL v fun _ => 0)).trace = (l.map fun x : CtItem =>
      (x.2.2.1 : ℂ) * sumI x.2.1 (fun σ => (prodL v σ x.2.2.2).trace) fun _ => 0).sum
  | [], _ => by simp [ctRun, Trie.den]
  | x :: l, h => by
    have hx := h x (by simp)
    simp only [ctOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    change (((ctRun l).strict (run x.2.1 x.2.2.1 x.2.2.2)).den _).trace = _
    rw [Trie.strict_eq]
    refine (trace_run v (fun _ => 0) x.2.1 hx.2.1 hx.2.2.1 x.2.2.1 x.2.2.2 _ hx.2.2.2).trans ?_
    beta_reduce
    rw [ctRun_trace v l fun y hy => h y (by simp [hy])]
    simp only [List.map_cons, List.sum_cons, trI]
    ring

/-- The items with given exponents. -/
@[expose] def ctSel (g : List ℕ) (l : List CtItem) : List CtItem :=
  l.filter fun x => decide (ctExps x.1 = g)

theorem ctSel_sum (f : CtItem → ℂ) : ∀ (gs : List (List ℕ)) (l : List CtItem), gs.Nodup →
    (∀ x ∈ l, ctExps x.1 ∈ gs) → (l.map f).sum = (gs.map fun g => ((ctSel g l).map f).sum).sum
  | gs, [], _, _ => by simp [ctSel]
  | gs, x :: l, hn, h => by
    have ih := ctSel_sum f gs l hn fun y hy => h y (by simp [hy])
    have e : ∀ g, ((ctSel g (x :: l)).map f).sum =
        (if ctExps x.1 = g then f x else 0) + ((ctSel g l).map f).sum := by
      intro g
      by_cases hg : ctExps x.1 = g <;> simp [ctSel, hg]
    have h1 : ∀ gs : List (List ℕ), gs.Nodup → ctExps x.1 ∈ gs →
        (gs.map fun g => if ctExps x.1 = g then f x else 0).sum = f x := by
      intro gs hn hx
      induction gs with
      | nil => simp at hx
      | cons g gs ihg =>
        rw [List.nodup_cons] at hn
        by_cases hg : ctExps x.1 = g
        · have : (gs.map fun g => if ctExps x.1 = g then f x else 0).sum = 0 := by
            refine List.sum_eq_zero fun y hy => ?_
            obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hy
            rw [ite_eq_right fun e => hn.1 (by rw [hg.symm.trans e]; exact hg')]
          simp only [hg, List.map_cons, List.sum_cons, ite_true] at this ⊢
          rw [this, add_zero]
        · have := ihg hn.2 ((List.mem_cons.1 hx).resolve_left hg)
          simp [hg, this]
    simp only [e, List.sum_map_add, h1 gs hn (h x (by simp)), List.map_cons, List.sum_cons, ih]

/-! ### Laurent monomials -/

/-- The nine denominators, indexed by natural numbers. -/
@[expose] noncomputable def ctD (D : Fin 9 → ℂ) (e : ℕ) : ℂ := if h : e < 9 then D ⟨e, h⟩ else 1

private theorem prod_count (f : ℕ → ℂ) (k : List ℕ) (hk : ∀ e ∈ k, e < 9) :
    (k.map f).prod = ∏ i : Fin 9, f i ^ k.count i.val := by
  rw [Finset.prod_list_map_count, Fin.prod_univ_eq_prod_range (fun i => f i ^ k.count i) 9]
  refine Finset.prod_subset (fun e he => ?_) fun e _ he => ?_
  · exact Finset.mem_range.2 (hk e (List.mem_toFinset.1 he))
  · rw [List.count_eq_zero_of_not_mem fun h => he (List.mem_toFinset.2 h), pow_zero]

/-- The label of the monomial `m` over the denominators with exponents `g`. -/
@[expose] def ctLab (g m : List ℕ) : List ℤ :=
  [Int.subNatNat (g.getD 0 0) (m.count 0), Int.subNatNat (g.getD 1 0) (m.count 1),
    Int.subNatNat (g.getD 2 0) (m.count 2), Int.subNatNat (g.getD 3 0) (m.count 3),
    Int.subNatNat (g.getD 4 0) (m.count 4), Int.subNatNat (g.getD 5 0) (m.count 5),
    Int.subNatNat (g.getD 6 0) (m.count 6), Int.subNatNat (g.getD 7 0) (m.count 7),
    Int.subNatNat (g.getD 8 0) (m.count 8)]

private theorem ctLab_getD (g m : List ℕ) (i : Fin 9) :
    (ctLab g m).getD i.val 0 = (g.getD i.val 0 : ℤ) - m.count i.val := by
  fin_cases i <;> exact Int.subNatNat_eq_coe

private theorem ctExps_getD (k : List ℕ) (i : Fin 9) :
    (ctExps k).getD i.val 0 = k.count i.val := by
  fin_cases i <;> rfl

/-- The inverse of the denominators with exponents `g`. -/
@[expose] noncomputable def ctE (D : Fin 9 → ℂ) (g : List ℕ) : ℂ :=
  ∏ i : Fin 9, (D i)⁻¹ ^ g.getD i.val 0

private theorem ctD_fin (D : Fin 9 → ℂ) (i : Fin 9) : ctD D i.val = D i := by simp [ctD, i.isLt]

private theorem ctE_eq (D : Fin 9 → ℂ) (k : List ℕ) (hk : ∀ e ∈ k, e < 9) :
    (k.map fun e => (ctD D e)⁻¹).prod = ctE D (ctExps k) := by
  rw [prod_count _ k hk, ctE]
  exact Finset.prod_congr rfl fun i _ => by rw [ctExps_getD, ctD_fin]

private theorem lab_eval (D : Fin 9 → ℂ) (g m : List ℕ)
    (hm : ∀ e ∈ m, e < 9) (hD : ∀ e (h : e < 9), e ∈ m → D ⟨e, h⟩ ≠ 0) :
    ctE D g * (m.map (ctD D)).prod = seTraceEvalLabel D (ctLab g m) := by
  rw [prod_count _ m hm, ctE, ← Finset.prod_mul_distrib, seTraceEvalLabel, sdTraceEvalLabel]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ctLab_getD, ctD_fin]
  by_cases h : i.val ∈ m
  · have h0 := hD i.val i.isLt h
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ h0, zpow_neg, zpow_natCast, zpow_natCast, inv_pow,
      mul_comm]
  · rw [List.count_eq_zero_of_not_mem h]
    simp [zpow_neg]

private theorem monV_eq (D : Fin 9 → ℂ) (m : List ℕ) (hm : ∀ e ∈ m, e < 9) :
    monV (ringOps ℂ) (list9 D) m = (m.map (ctD D)).prod := by
  induction m with
  | nil => simp [monV, ringOps]
  | cons e m ih =>
    have he := hm e (by simp)
    have h1 : getDA ((ringOps ℂ).ofInt 0) (list9 D) e = ctD D e := by
      rw [ctD, dite_eq_left he]
      interval_cases e <;> rfl
    rw [List.map_cons, List.prod_cons, ← ih fun x hx => hm x (by simp [hx]), ← h1]
    rfl

/-! ### The check -/

/-- A claim: exponents of the denominators, and polynomial. -/
abbrev CtClaim := List ℕ × List (List ℕ × ℤ)

/-- The Laurent polynomial of the claims. -/
@[expose] def ctTerms (cs : List CtClaim) : LinComb :=
  cs.flatMap fun c => c.2.map fun t => (ctLab c.1 t.1, [t.2])

/-- The conditions on the items and on the claims. The list `u` holds the denominators in use. -/
@[expose] def ctPre (u : List ℕ) (l : List CtItem) (cs : List CtClaim) : Bool :=
  l.all ctOk && (decide (cs.map (·.1)).Nodup &&
    (l.all (fun x => decide (ctExps x.1 ∈ cs.map (·.1))) &&
      cs.all fun c => c.2.all fun t => t.1.all fun e => decide (e < 9) && decide (e ∈ u)))

/-- The claims give the sum of the items. -/
theorem ctItems_sound {fam : Fin 10} {K : Kin} (hK : K.ok fam = true) (k₁ k₂ : Fin 4 → ℂ)
    (u : List ℕ) (hu : ∀ e (h : e < 9), e ∈ u → seTraceDen fam k₁ k₂ 0 ⟨e, h⟩ ≠ 0)
    (l : List CtItem) (cs : List CtClaim) (hpre : ctPre u l cs = true)
    (hc : ∀ c ∈ cs, ctCheckT K (ctRun (ctSel c.1 l)) c.2 = true) :
    (l.map (ctVal (letterV fam k₁ k₂ 0) (ctD (seTraceDen fam k₁ k₂ 0)))).sum =
      LinComb.eval (seTraceEvalLabel (seTraceDen fam k₁ k₂ 0)) 4 (ctTerms cs) := by
  set D := seTraceDen fam k₁ k₂ 0
  set v := letterV fam k₁ k₂ 0
  simp only [ctPre, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨hok, hn, hmem, hQ⟩ := hpre
  rw [ctSel_sum _ (cs.map (·.1)) l hn hmem, List.map_map]
  have key : ∀ c ∈ cs, ((ctSel c.1 l).map (ctVal v (ctD D))).sum =
      LinComb.eval (seTraceEvalLabel D) 4 (c.2.map fun t => (ctLab c.1 t.1, [t.2])) := by
    intro c hcs
    obtain ⟨hcl, hs⟩ := ctCheckT_sound K _ _ (hc c hcs)
    have h1 := hs D
    have hl : ∀ x ∈ ctSel c.1 l, ctOk x = true := fun x hx => hok x (List.mem_of_mem_filter hx)
    rw [Kin.trace_den fam k₁ k₂ 0 hK (fun _ => 0) _ hcl, ctRun_trace _ _ hl] at h1
    have h2 : ∀ L : List CtItem, (∀ x ∈ L, ctOk x = true ∧ ctExps x.1 = c.1) →
        (L.map (ctVal v (ctD D))).sum = ctE D c.1 * (L.map fun x : CtItem =>
          (x.2.2.1 : ℂ) * sumI x.2.1 (fun σ => (prodL v σ x.2.2.2).trace) fun _ => 0).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons x L ih =>
        obtain ⟨h3, h4⟩ := hL x (by simp)
        simp only [ctOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h3
        simp only [List.map_cons, List.sum_cons, ih fun y hy => hL y (by simp [hy])]
        rw [ctVal, ctE_eq D x.1 h3.1, h4, mul_add]
    rw [h2 _ fun x hx => ⟨hl x hx, by
      simpa using List.of_mem_filter hx⟩, h1]
    have h5 := hQ c hcs
    generalize c.2 = Q at h5
    induction Q with
    | nil => simp [polV, ringOps]
    | cons t Q ih =>
      have ih := ih fun y hy => h5 y (by simp [hy])
      have ht := h5 t (by simp)
      have h6 : polV (ringOps ℂ) (list9 D) (t :: Q) =
          (t.2 : ℂ) * monV (ringOps ℂ) (list9 D) t.1 + polV (ringOps ℂ) (list9 D) Q := rfl
      rw [h6, mul_add, ih, List.map_cons, LinComb.eval_cons, monV_eq D t.1 fun e he => (ht e he).1,
        mul_left_comm, lab_eval D c.1 t.1 (fun e he => (ht e he).1)
          fun e h he => hu e h (ht e he).2]
      simp
  unfold ctTerms
  clear hc hn hmem hQ
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h7 : ∀ a b : LinComb, LinComb.eval (seTraceEvalLabel D) (4 : ℂ) (a ++ b) =
        LinComb.eval (seTraceEvalLabel D) 4 a + LinComb.eval (seTraceEvalLabel D) 4 b := by
      intro a b
      simp [LinComb.eval_eq_sum]
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, h7, Function.comp_def]
    rw [key c (by simp)]
    congr 1
    exact ih fun c hc => key c (by simp [hc])

/-! ### Comparison with a target -/

/-- The sign `(-1) ^ z`. -/
@[expose] def ctSgn (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

/-- The value of a Kira label in `n` mostly-plus denominators. -/
@[expose] noncomputable def seCtEvalKira {n : ℕ} (D : Fin n → ℂ) (l : List ℤ) : ℂ :=
  ∏ i : Fin n, (-D i) ^ (-(l.getD i.val 0))

theorem ctSgn_eq (x : ℂ) (z : ℤ) : (-x) ^ (-z) = (ctSgn z : ℂ) * x ^ (-z) := by
  rw [neg_eq_neg_one_mul, mul_zpow]
  congr 1
  unfold ctSgn
  split_ifs with h
  · rw [Even.neg_one_zpow (even_neg.2 (Int.even_iff.2 h))]; simp
  · rw [Odd.neg_one_zpow (odd_neg.2 (Int.not_even_iff_odd.1 fun e => h (Int.even_iff.1 e)))]; simp

/-- The terms of a combination at `d = 4`, with labels moved by `E`, times `c`. -/
@[expose] def ctTgt (E : List ℤ → ℤ × List ℤ) (c : ℤ) (T : LinComb) : LinComb :=
  T.map fun t => ((E t.1).2, [c * ((E t.1).1 * Poly.eval 4 t.2)])

theorem ctTgt_eval {n : ℕ} (D : Fin 9 → ℂ) (D' : Fin n → ℂ) (E : List ℤ → ℤ × List ℤ)
    (hE : ∀ l, seCtEvalKira D' l = (E l).1 * seTraceEvalLabel D (E l).2) (c : ℤ) (T : LinComb) :
    LinComb.eval (seTraceEvalLabel D) 4 (ctTgt E c T) =
      c * LinComb.eval (seCtEvalKira D') 4 T := by
  have h4 : ∀ p : Poly, ((Poly.eval (4 : ℤ) p : ℤ) : ℂ) = Poly.eval 4 p := by
    intro p
    induction p with
    | nil => simp
    | cons a p ih => simp only [Poly.eval_cons]; push_cast; rw [ih]
  induction T with
  | nil => simp [ctTgt]
  | cons t T ih =>
    simp only [ctTgt, List.map_cons, LinComb.eval_cons] at ih ⊢
    rw [ih, hE, ← h4 t.2]
    simp only [Poly.eval_cons, Poly.eval_nil]
    push_cast
    ring

/-- The comparison of the claims with a target and omitted terms. -/
@[expose] def ctFinal (E : List ℤ → ℤ × List ℤ) (c : ℤ) (cs : List CtClaim) (T R : LinComb) :
    Bool :=
  LinComb.vanishes (fun _ => false)
    (LinComb.sumTree 12 ((ctTerms cs ++ (ctTgt E c T ++ ctTgt E c R)).map fun t => [t]))

theorem ctFinal_sound {n : ℕ} (D : Fin 9 → ℂ) (D' : Fin n → ℂ) (E : List ℤ → ℤ × List ℤ)
    (hE : ∀ l, seCtEvalKira D' l = (E l).1 * seTraceEvalLabel D (E l).2) (c : ℤ)
    (cs : List CtClaim) (T R : LinComb) (h : ctFinal E c cs T R = true) :
    LinComb.eval (seTraceEvalLabel D) 4 (ctTerms cs) =
      -c * (LinComb.eval (seCtEvalKira D') 4 T + LinComb.eval (seCtEvalKira D') 4 R) := by
  have h1 := LinComb.eval_eq_zero_of_vanishes (J := seTraceEvalLabel D) (d := (4 : ℂ))
    (fun ν hν => by simp at hν) h
  rw [LinComb.eval_sumTree] at h1
  have h2 : ∀ L : LinComb, ((L.map fun t => [t]).map
      (LinComb.eval (seTraceEvalLabel D) (4 : ℂ))).sum = LinComb.eval (seTraceEvalLabel D) 4 L := by
    intro L
    simp [LinComb.eval_eq_sum, Function.comp_def]
  have h3 : ∀ a b : LinComb, LinComb.eval (seTraceEvalLabel D) (4 : ℂ) (a ++ b) =
      LinComb.eval (seTraceEvalLabel D) 4 a + LinComb.eval (seTraceEvalLabel D) 4 b := by
    intro a b
    simp [LinComb.eval_eq_sum]
  rw [h2, h3, h3, ctTgt_eval D D' E hE, ctTgt_eval D D' E hE] at h1
  linear_combination h1

end QED.ThreeLoopE.SetETrace

end
