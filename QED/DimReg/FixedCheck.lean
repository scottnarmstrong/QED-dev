/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BareSum
public import QED.DimReg.F3cJetPoly

/-!
# Convergence at fixed photon parameters, by a check of coefficients

`fixOk N p c U Φ` checks that `U` contains the product of the first `p` variables (the photon
parameters) and that `c (Φ + (Σ photons) U) - (Σ electrons) U` has no negative coefficient.
`Split.fixed_of_fixOk` gives the hypotheses of `Split.hasVal_rho`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal

namespace QED.DimReg.LineCont

/-- The sum of the variables with numbers in `l`. -/
def sumVars (l : List ℕ) : ZPoly := l.map fun k => (List.replicate k 0 ++ [1], 1)

/-- The polynomial `c (Φ + (Σ photons) U) - (Σ electrons) U`, not collected. -/
def fixPoly (N p c : ℕ) (U Φ : NPoly) : ZPoly :=
  ZPoly.smul c (ZPoly.ofN Φ ++ ZPoly.mul (sumVars (List.range p)) (ZPoly.ofN U)) ++
    ZPoly.smul (-1) (ZPoly.mul (sumVars ((List.range (N - p)).map (p + ·))) (ZPoly.ofN U))

/-- The positive coefficients of a polynomial after collecting. Its correctness is not used. -/
def posPart (P : ZPoly) : NPoly := (P.map Prod.fst).dedup.map fun a =>
  (a, ((P.filter fun t => t.1 == a).map Prod.snd).sum.toNat)

/-- **The check** for the convergence at fixed values of the first `p` variables. -/
def fixOk (N p c : ℕ) (U Φ : NPoly) : Bool :=
  (U.any fun t => (List.range N).all fun k => t.1.getD k 0 == bif k < p then 1 else 0) &&
    ZPoly.isZeroB (fixPoly N p c U Φ ++
      ZPoly.smul (-1) (ZPoly.ofN (posPart (fixPoly N p c U Φ))))

theorem eval_sumVars {N : ℕ} (l : List ℕ) (hl : ∀ k ∈ l, k < N) (f : ℕ → ℝ) :
    ZPoly.eval (sumVars l) (fun i : Fin N => f i) = (l.map f).sum := by
  have h (k : ℕ) (hk : k < N) : mono (List.replicate k 0 ++ [1]) (fun i : Fin N => f i) = f k := by
    rw [mono, Finset.prod_eq_single ⟨k, hk⟩ (fun b _ hb => ?_) (by simp)]
    · simp [List.getD_eq_getElem?_getD]
    · have hb' : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
      rcases lt_or_gt_of_ne hb' with h1 | h1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h1]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, h1.le,
          Nat.sub_ne_zero_of_lt h1]
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun k hk => hl k (List.mem_cons_of_mem _ hk),
      ← h k (hl k List.mem_cons_self)]
    simp [sumVars]

namespace FacetFamily.Split

/-- The hypotheses of `Split.hasVal_rho` from the check. -/
theorem fixed_of_fixOk {p q c : ℕ} {F : FacetFamily (p + q)} (S : F.Split) (hc : 0 < c)
    (h : fixOk (p + q) p c S.U S.Φ = true) :
    (∀ a ∈ orth (Fin p), ∃ m > 0, ∀ y ∈ orth (Fin q),
      m ≤ S.U.eval (Sum.elim a y ∘ finSumFinEquiv.symm)) ∧
    ∃ c > 0, ∀ a ∈ orth (Fin p), ∀ y ∈ orth (Fin q), ∑ j, y j ≤
      c * (S.Φ.eval (Sum.elim a y ∘ finSumFinEquiv.symm) /
        S.U.eval (Sum.elim a y ∘ finSumFinEquiv.symm) + ∑ i, a i) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have hx : ∀ a ∈ orth (Fin p), ∀ y ∈ orth (Fin q), _ := fun a ha y hy =>
    elim_mem finSumFinEquiv.symm ha hy
  refine ⟨fun a ha => ⟨∏ i, a i, Finset.prod_pos fun i _ => mem_orth.1 ha i, fun y hy => ?_⟩,
    c, by exact_mod_cast hc, fun a ha y hy => ?_⟩
  · obtain ⟨t, ht, h3⟩ := List.any_eq_true.1 h1
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h3
    have h4 : mono t.1 (Sum.elim a y ∘ finSumFinEquiv.symm) = ∏ i, a i := by
      rw [mono, Fin.prod_univ_add]
      refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
        (Finset.prod_eq_one fun i _ => ?_)).trans (mul_one _) <;>
      · rw [h3 _ (Fin.is_lt _)]
        simp
    have h5 : (1 : ℝ) ≤ t.2 := by exact_mod_cast F.coeff_pos t (S.mem_G_of_U ht)
    have h6 : (t.2 : ℝ) * mono t.1 (Sum.elim a y ∘ finSumFinEquiv.symm) ≤
        S.U.eval (Sum.elim a y ∘ finSumFinEquiv.symm) :=
      List.single_le_sum (fun z hz => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 hz
        exact mul_nonneg (Nat.cast_nonneg _) (mono_pos u.1 (hx a ha y hy)).le) _
        (List.mem_map_of_mem ht)
    rw [h4] at h6
    exact (le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => (mem_orth.1 ha i).le) h5).trans h6
  · set x := Sum.elim a y ∘ finSumFinEquiv.symm with hxd
    let f : ℕ → ℝ := fun k => if h : k < p + q then x ⟨k, h⟩ else 0
    have hf : (fun i : Fin (p + q) => f i) = x := funext fun i => by simp [f]
    have h3 : 0 ≤ ZPoly.eval (fixPoly (p + q) p c S.U S.Φ) x := by
      rw [ZPoly.eval_eq_of_isZeroB h2 x, ZPoly.eval_ofN]
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (Nat.cast_nonneg _) (mono_pos u.1 (hx a ha y hy)).le
    have h4 : ZPoly.eval (sumVars (List.range p)) x = ∑ i, a i := by
      rw [← hf, eval_sumVars _ (fun k hk => by rw [List.mem_range] at hk; omega),
        F3cJet.sum_map_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (⟨i, by omega⟩ : Fin (p + q)) = Fin.castAdd q i := rfl
      simp [f, x, show (i : ℕ) < p + q by omega, this]
    have h5 : ZPoly.eval (sumVars ((List.range (p + q - p)).map (p + ·))) x = ∑ j, y j := by
      rw [← hf, eval_sumVars _ (fun k hk => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        rw [List.mem_range] at hj; omega), List.map_map, Nat.add_sub_cancel_left,
        F3cJet.sum_map_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (⟨p + i, by omega⟩ : Fin (p + q)) = Fin.natAdd p i := rfl
      simp [f, x, this]
    have hU := S.U_pos (hx a ha y hy)
    simp only [fixPoly, ZPoly.eval_append, ZPoly.eval_smul, ZPoly.eval_mul, ZPoly.eval_ofN, h4,
      h5] at h3
    push_cast at h3
    rw [div_add' _ _ _ hU.ne', ← mul_div_assoc, le_div_iff₀ hU]
    linarith

end FacetFamily.Split

end QED.DimReg.LineCont
