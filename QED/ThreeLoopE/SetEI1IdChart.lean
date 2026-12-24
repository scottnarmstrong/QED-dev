/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdUSum

/-!
# Assembly of the three steps in one chart

`idAsm`: the sum of the rows of the 29 terms is the sum of the rows of the table, for a chart with
steps in `s` and `g` whose checks are accepted. `idRow_value` brings a row to the form of the table.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- **The three steps.** The hypotheses on tables and checks are decided in the kernel. -/
theorem idAsm (P : I1IdDom h D k m) (hE : I1IdGen h D k) (hu : 0 < u) (hZ : u ∉ i1IdL h D k m)
    {W V At C : Table} {ag ag' : Sum → Bool} {c c' c'' : ℕ → ℝ} {S G : List ℕ → ℝ}
    (hAt : idUW1.Rows fun w d l => rowOk i1IdT idUG220 idUW1 At w d l = true)
    (hc : ∀ i < 26, i1IdLim h D k i = c i) (hlow : ((List.range 32).all fun b =>
      (idList (idUM b) (idUF b)).all fun x => idLowS At 26 x.2) = true)
    (hs : IdStep W ag (idVal At c) (idVal V c') S) (hg : IdStep V ag' (idVal V c') (idVal C c'') G)
    (hS : S [] = 1) (hG : G [] = 1) {R : Sum} (hR : R.eval (keyVal S (idVal At c)) = 0)
    {T : List (ℤ × ℕ)} (hT : ∀ i, i < T.length → idVal C c'' i =
      ((T.getD i (1, 7)).1 : ℝ) * i1WB2Const (T.getD i (1, 7)).2)
    {r : ℕ → List IdCert} {row : ℕ → List I1B1Term} {ex : ℕ → List (ℤ × ℕ)} {ru rs rg : List ℕ}
    (h1 : ∀ b < 32, idOk W V ag ag' R (idList (idUM b) (idUF b)) (r b) = true)
    (h2 : ∀ b < 32, idSame (idTerms T (idFin (idList (idUM b) (idUF b)) (r b)))
      (idTab row ex ru rs rg b) = true)
    (hex : ∀ n < 21, ∀ e ∈ ex (n + 1), e.2 < 32) :
    i1IdSum (i1IdL h D k m) h D k m u idUAll =
      ((List.range 21).map fun n =>
        ((ex (n + 1)).map fun e => (e.1 : ℝ) * idP h D k m u e.2).sum *
          ((row (n + 1)).map (idTerm (fun w => idY h D k m u ((w.map (ru.getD · 0)).map Nat.pred))
            (fun w => S (w.map (rs.getD · 0))) fun w => G (w.map (rg.getD · 0)))).sum).sum := by
  rw [idU_sum P hE hu hZ hAt hc hlow, ← idTab_value (N := 32) hex (idP h D k m u)
    (fun v => idY h D k m u (v.map Nat.pred)) S G]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  rw [idChain (U := fun v => idY h D k m u (v.map Nat.pred)) hs hg hS hG hR (idVal_zero C c'') hT
    (h1 b hb') (h2 b hb')]

/-- Words over the kernels are words over the letters of the table. -/
theorem idWord {K : ℕ → ℝ → ℝ} {σ : List ℕ} {S : ℕ → ℝ} {N : ℕ}
    (h0 : ∀ x < N, (σ.getD x 0).pred = 0 ↔ S x = 0)
    (hK : ∀ x < N, ∀ t, K (σ.getD x 0).pred t = (t + S x)⁻¹) {w : List ℕ} (hw : ∀ x ∈ w, x < N)
    (y : ℝ) : mwordK K 0 ((w.map (σ.getD · 0)).map Nat.pred) y = mword (w.map S) y := by
  unfold mword
  induction w generalizing y with
  | nil => simp
  | cons a w ih =>
    have hz : MwordZeros 0 (((a :: w).map (σ.getD · 0)).map Nat.pred) ↔
        MwordZeros 0 ((a :: w).map S) := by
      simp only [MwordZeros, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun b hb => h0 b (hw b hb)
    by_cases h : MwordZeros 0 ((a :: w).map S)
    · rw [mwordK_of_zeros h, mwordK_of_zeros (hz.2 h)]; simp
    · have h' := mt hz.1 h
      simp only [List.map_cons] at h h' ⊢
      rw [mwordK_cons h, mwordK_cons h']
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hK a (hw a List.mem_cons_self), mwordKernel,
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

/-- The letters of the terms are below the given bounds. -/
def idLet (a b c : ℕ) (l : List I1B1Term) : Bool :=
  l.all fun t => (t.2.2.1.all fun x => Nat.blt x a) && (t.2.2.2.1.all fun x => Nat.blt x b) &&
    t.2.2.2.2.all fun x => Nat.blt x c

/-- **A row in the form of the table.** `p` is the number of the pole in the letters `U`. -/
theorem idRow_value {ex : List (ℤ × ℕ)} {B : ℕ → ℝ} {N : ℝ} {j o p : ℕ} {Z : Finset ℝ}
    {U S G : ℕ → ℝ} {l : List I1B1Term} {s g : ℝ} {U' S' G' : List ℕ → ℝ} {a b c : ℕ}
    (hN : N = (ex.map fun e => (e.1 : ℝ) * B e.2).sum)
    (hB : ∀ i, B i = i1IdBas h D k i)
    (hp : ∀ e ∈ ex, i1IdPole e.2 = (p, o)) (hj : U j = i1IdKer h D k m p)
    (hl : idLet a b c l = true)
    (hU : ∀ w : List ℕ, (∀ x ∈ w, x < a) → U' w = mwordGlues 0 (Z.sort (· ≤ ·)) (w.map U) u)
    (hS : ∀ w : List ℕ, (∀ x ∈ w, x < b) → S' w = mword (w.map S) s)
    (hG : ∀ w : List ℕ, (∀ x ∈ w, x < c) → G' w = mword (w.map G) g) :
    (ex.map fun e => (e.1 : ℝ) * idP h D k m u e.2).sum * (l.map (idTerm U' S' G')).sum =
      N / (u + U j) ^ o * i1B1Sum Z U S G l u s g := by
  congr 1
  · rw [hN, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    rw [idP, hp e he, hj, hB]
    ring
  · rw [i1B1Sum]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have h1 := List.all_eq_true.1 hl t ht
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    rw [idTerm, hU _ fun x hx => Nat.le_of_ble_eq_true (h1.1.1 x hx),
      hS _ fun x hx => Nat.le_of_ble_eq_true (h1.1.2 x hx),
      hG _ fun x hx => Nat.le_of_ble_eq_true (h1.2 x hx)]
    ring

/-- The words in `0` and `1` that occur. -/
theorem idConst_values : mwordInf [1, 1, 1] = 0 ∧ mwordInf [1, 0, 1] = -2 * zeta3 ∧
    mwordInf [1, 1, 0] = zeta3 ∧ mwordInf [1, 0, 0] = 0 := by
  have a1 := mwordInf_mul [0] [1, 0] (by simp) (by simp)
  have a2 := mwordInf_mul [1] [0, 1] (by simp) (by simp)
  have a3 := mwordInf_mul [1] [1, 0] (by simp) (by simp)
  have a4 := mwordInf_mul [1] [1, 1] (by simp) (by simp)
  simp [HPL.shuffle, HPL.shuffleAux, mwordInf_c0, mwordInf_c1, mwordInf_c010, mwordInf_c011]
    at a1 a2 a3 a4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end QED.ThreeLoopE

end
