/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilValOne
public import QED.DimReg.FixedCheck
public import QED.DimReg.SchwingerJetVal
public import QED.ThreeLoopE.SetECtBridge
public import QED.ThreeLoopE.SetECtDens
import Mathlib.Tactic.FieldSimp

/-!
# The value of the counterterm density

* `insPow_padK`: the insertions into the lines of a lower family are those of the nine lines.
* `hasVal_padRho`: a density of lifted labels of a lower family, written with nine lines and
  integrated over the electron parameters, has as value the sum of the values of the labels.
* `hasVal_ctOne`, `hasVal_ctTwoA`, `hasVal_ctTwoB`: the values of the factors of `ctDens`.
* `hasVal_ctDens`: **the value of `ctDens d` is `setECtDR d`**, for irrational `d > 4`.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3c
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE.CtVal

/-! ### Insertions into some of the nine lines -/

section Pad

variable {K : ℕ} {j : Fin K → Fin 9} {pad : (Fin K → ℝ) → Fin 9 → ℝ}

theorem ins_padK (hp : ∀ β i, pad β (j i) = β i)
    (hu : ∀ β i t, pad (Function.update β i t) = Function.update (pad β) (j i) t) (i : Fin K)
    (m : ℕ) (G : (Fin 9 → ℝ) → ℂ) :
    (F3cJet.ins i)^[m] (fun β => G (pad β)) = fun β => (gIns (j i))^[m] G (pad β) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext β
    simp only [F3cJet.ins, gIns, hu, hp]

/-- **The insertions of the lines of a lower family** are those of the nine lines. -/
theorem insPow_padK (hp : ∀ β i, pad β (j i) = β i)
    (hu : ∀ β i t, pad (Function.update β i t) = Function.update (pad β) (j i) t)
    (hj : (List.finRange 9).filter (fun b => decide (∃ i, j i = b)) = (List.finRange K).map j)
    {k : Fin K → ℕ} {k' : Fin 9 → ℕ} (h : ∀ i, k' (j i) = k i)
    (h0 : ∀ b, (∀ i, j i ≠ b) → k' b = 0) (G : (Fin 9 → ℝ) → ℂ) (β : Fin K → ℝ) :
    insPow k (fun β => G (pad β)) β = gInsPow k' G (pad β) := by
  have h1 : ∀ l : List (Fin 9), l.foldr (fun i g => (gIns i)^[k' i] g) G =
      (l.filter fun b => decide (∃ i, j i = b)).foldr (fun i g => (gIns i)^[k' i] g) G := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases hb : ∃ i, j i = b
      · rw [List.filter_cons_of_pos (by simpa using hb), List.foldr_cons, List.foldr_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using hb), List.foldr_cons, ih,
          h0 b fun i hi => hb ⟨i, hi⟩]
        rfl
  rw [insPow, gInsPow, h1, hj, List.foldr_map]
  suffices H : ∀ l : List (Fin K), l.foldr (fun i => (F3cJet.ins i)^[k i]) (fun β => G (pad β)) =
      fun β => l.foldr (fun i g => (gIns (j i))^[k' (j i)] g) G (pad β) from congrFun (H _) β
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, ins_padK hp hu, ← h]; rfl

end Pad

/-! ### The value of a density of lifted labels -/

/-- The checks of the labels: `n ≤ ν`, `Σ n ≤ 2 L_p`, and the padded label has the same sum, the
same orders of the insertions, and none off the lines `j`. -/
@[expose] def padOk {K : ℕ} (j : Fin K → Fin 9) (Lp : ℕ) (νK νL : List ℤ) (pl : List ℤ → List ℤ)
    (T : LinComb) : Bool := T.all fun t =>
  decide ((∀ b : Fin K, t.1.getD b 0 ≤ νK.getD b 0) ∧
    ∑ b : Fin K, t.1.getD b 0 ≤ 2 * Lp ∧ ∑ b : Fin K, t.1.getD b 0 = (pl t.1).sum ∧
    (∀ b : Fin K, gPow νL (pl t.1) (j b) = (νK.getD b 0 - t.1.getD b 0).toNat) ∧
    ∀ b : Fin 9, (∀ i, j i ≠ b) → gPow νL (pl t.1) b = 0)

theorem sgT_eq (l : List ℤ) : (sgT l : ℂ) = (-1) ^ l.sum := by
  rw [sgT]
  split_ifs with h
  · rw [(Int.even_iff.2 h).neg_one_zpow, Int.cast_one]
  · rw [(Int.not_even_iff_odd.1 (mt Int.even_iff.1 h)).neg_one_zpow, Int.cast_neg, Int.cast_one]

/-- **The value of a density of lifted labels** of a lower family. -/
theorem hasVal_padRho {p q K : ℕ} {F : FacetFamily (p + q)} {S : F.Split} (T : S.Jet K)
    {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {j : Fin K → Fin 9} {pad : (Fin K → ℝ) → Fin 9 → ℝ}
    (hp : ∀ β i, pad β (j i) = β i)
    (hu : ∀ β i t, pad (Function.update β i t) = Function.update (pad β) (j i) t)
    (hj : (List.finRange 9).filter (fun b => decide (∃ i, j i = b)) = (List.finRange K).map j)
    (hU : ∀ β, gU L (pad β) = ZPoly.eval T.U β) (hF : ∀ β, gF L e (pad β) = ZPoly.eval T.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (p + q) p c S.U S.Φ = true)
    {ν : Fin (p + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νK νL : List ℤ}
    (hνK : ∀ b : Fin K, T.pow (fun i => ν i) b = νK.getD b 0) {pl : List ℤ → List ℤ}
    {labels : LinComb} (hl : padOk j F.Lp νK νL pl labels = true) {d : ℝ}
    {f : (Fin (p + q) → ℝ) → ℂ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (pad (mellinZeroExtend T.g α)) *
        MvPolynomial.aeval (gPt L e d (pad (mellinZeroExtend T.g α)))
          (ctNum L e νL (labels.map fun t => (pl t.1, t.2)))) (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin p → ℝ => ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        T.jet.certVal (toVec K t.1) d).sum) := by
  have h0 : 0 < d := by linarith
  have hG : T.gauss d = fun β => gGauss L e d (pad β) := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, hU, hF]
  have hlab {t : List ℤ × Poly} (ht : t ∈ labels) :
      T.Lift (toVec K t.1) (fun i => ν i) ∧ 0 < T.s (toVec K t.1) d ∧
        T.jet.certVal (toVec K t.1) d =
          (sgT (pl t.1) : ℂ) * T.jet.jetVal (toVec K t.1) d ∧ ∀ x,
        insPow (T.ord (toVec K t.1) fun i => ν i) (T.gauss d) x =
          gInsPow (gPow νL (pl t.1)) (gGauss L e d) (pad x) := by
    obtain ⟨h1, h2, h3, h5, h6⟩ := of_decide_eq_true (List.all_eq_true.1 hl t ht)
    have h7 : ((∑ b, toVec K t.1 b : ℤ) : ℝ) ≤ 2 * F.Lp := by exact_mod_cast h2
    have hLp : (1 : ℝ) ≤ F.Lp := by
      rw [S.Lp_eq]; push_cast; linarith [(Nat.cast_nonneg S.l : (0 : ℝ) ≤ S.l)]
    refine ⟨⟨fun i => by exact_mod_cast hν i, fun b => (h1 b).trans (hνK b).ge⟩, ?_, ?_, ?_⟩
    · rw [FacetFamily.Split.Jet.s]
      push_cast at h7
      nlinarith
    · rw [JetFamily.certVal, sgT_eq, ← h3]
      rfl
    · intro x
      rw [hG]
      refine insPow_padK hp hu hj (fun i => ?_) h6 _ x
      rw [h5, FacetFamily.Split.Jet.ord, hνK]
      rfl
  have hsum : ∀ α : Fin (p + q) → ℝ, (∀ i, 0 < α i) → f α = (labels.map fun t =>
      (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) *
        T.dens (toVec K t.1) (fun i => ν i) d α).sum := fun α h => by
    have h1' : 0 < gU L (pad (mellinZeroExtend T.g α)) := by
      rw [hU]; exact (T.face_mem_dom (mem_orth.2 h)).1
    have h1 : gGauss L e d (pad (mellinZeroExtend T.g α)) ≠ 0 := gGauss_ne_zero d h1'
    have h2 : ∏ i, Complex.Gamma (ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hν i))
    have h3 (i : Fin (p + q)) : (α i : ℂ) ^ ((ν i : ℤ) - 1) = (α i : ℂ) ^ (ν i - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (hν i), Nat.cast_one]
    rw [hf α h, ctNum, ← gLift_eq _ h1' sgT (gPow νL), List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, FacetFamily.Split.Jet.dens, (hlab ht).2.2.2,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, h3, Int.cast_natCast]
    field_simp
  obtain ⟨hU', c', hc', hΦ'⟩ := S.fixed_of_fixOk hc hfix
  have h1 := HasVal.list_sum labels fun t ht =>
    (FacetFamily.Split.Jet.hasVal_dens (hlab ht).1 hd h0 (hlab ht).2.1).const_mul
      ((∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)))
  have h2 (M : LinComb) (hM : ∀ t ∈ M, t ∈ labels) {a : Fin p → ℝ} (ha : a ∈ orth (Fin p)) :
      IntegrableOn (fun y : Fin q → ℝ => (M.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) * T.dens (toVec K t.1) (fun i => ν i) d
          (Sum.elim a y ∘ finSumFinEquiv.symm)).sum) (orth (Fin q)) := by
    induction M with
    | nil => exact integrableOn_zero
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (hlab (hM t List.mem_cons_self)).1 h0 ha (hU' a ha) ⟨c', hc', hΦ' a ha⟩).const_mul
          _).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
  have h3 := (h1.comp_equiv finSumFinEquiv.symm).proj fun a ha => h2 labels (fun _ h => h) ha
  have happ (a : Fin p → ℝ) (y : Fin q → ℝ) :
      Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h5 : (∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
      T.jet.certVal (toVec K t.1) d).sum = (labels.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) * T.jet.jetVal (toVec K t.1) d).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [(hlab ht).2.2.1]
    ring
  rw [h5]
  refine h3.congr fun a ha => setIntegral_congr_fun measurableSet_orth fun y hy => ?_
  simp only [happ, hsum _ (mem_orth.1 (FacetFamily.Split.elim_mem finSumFinEquiv.symm ha hy))]

/-! ### One loop -/

/-- The nine parameters of `f1a`. -/
@[expose] def pad1 (β : Fin 2 → ℝ) : Fin 9 → ℝ := ![β 0, 1, 1, β 1, 0, 0, 0, 0, 0]

/-- The nine parameters of `f2a` and `f2b`. -/
@[expose] def pad2 (β : Fin 5 → ℝ) : Fin 9 → ℝ := ![β 0, β 1, 1, β 2, β 3, β 4, 0, 0, 0]

private theorem gU1 (β : Fin 2 → ℝ) : gU ctLine1 (pad1 β) = ZPoly.eval f1aJet.U β := by
  simp [gU, gMat, ctLine1, pad1, Matrix.det_fin_three, Fin.sum_univ_succ, f1aJet, f1Split,
    ZPoly.ofN, mono, Fin.prod_univ_succ]
  try ring

private theorem gF1 (β : Fin 2 → ℝ) : gF ctLine1 ctExt1 (pad1 β) = ZPoly.eval f1aJet.Φ β := by
  simp [gF, gVec, gMat, ctLine1, ctExt1, pad1, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f1aJet,
    f1Split, ZPoly.ofN, mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  try ring

private theorem gU2a (β : Fin 5 → ℝ) : gU ctLine2a (pad2 β) = ZPoly.eval f2aJet.U β := by
  simp [gU, gMat, ctLine2a, pad2, Matrix.det_fin_three, Fin.sum_univ_succ, f2aJet, f2aU,
    ZPoly.ofN, mono, Fin.prod_univ_succ]
  ring

private theorem gF2a (β : Fin 5 → ℝ) : gF ctLine2a ctExt2a (pad2 β) = ZPoly.eval f2aJet.Φ β := by
  simp [gF, gVec, gMat, ctLine2a, ctExt2a, pad2, Matrix.adjugate_fin_three, Fin.sum_univ_succ,
    f2aJet, f2aΦ, ZPoly.ofN, mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

private theorem gU2b (β : Fin 5 → ℝ) : gU ctLine2b (pad2 β) = ZPoly.eval f2bJet.U β := by
  simp [gU, gMat, ctLine2b, pad2, Matrix.det_fin_three, Fin.sum_univ_succ, f2bJet, f2bUK,
    mono, Fin.prod_univ_succ]
  ring

private theorem gF2b (β : Fin 5 → ℝ) : gF ctLine2b ctExt2b (pad2 β) = ZPoly.eval f2bJet.Φ β := by
  simp [gF, gVec, gMat, ctLine2b, ctExt2b, pad2, Matrix.adjugate_fin_three, Fin.sum_univ_succ,
    f2bJet, f2bΦK, mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

private theorem j1 : (List.finRange 9).filter (fun b => decide (∃ i, (![0, 3] : Fin 2 → Fin 9) i =
    b)) = (List.finRange 2).map ![0, 3] := by decide

private theorem j2 : (List.finRange 9).filter (fun b => decide (∃ i,
    (![0, 1, 3, 4, 5] : Fin 5 → Fin 9) i = b)) = (List.finRange 5).map ![0, 1, 3, 4, 5] := by
  decide

private theorem pad1_at (β : Fin 2 → ℝ) (i : Fin 2) : pad1 β (![0, 3] i) = β i := by
  fin_cases i <;> rfl

private theorem pad2_at (β : Fin 5 → ℝ) (i : Fin 5) : pad2 β (![0, 1, 3, 4, 5] i) = β i := by
  fin_cases i <;> rfl

private theorem pad1_update (β : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    pad1 (Function.update β i t) = Function.update (pad1 β) (![0, 3] i) t := by
  fin_cases i <;> funext j <;> fin_cases j <;> simp [pad1]

private theorem pad2_update (β : Fin 5 → ℝ) (i : Fin 5) (t : ℝ) :
    pad2 (Function.update β i t) = Function.update (pad2 β) (![0, 1, 3, 4, 5] i) t := by
  fin_cases i <;> funext j <;> fin_cases j <;> simp [pad2]

/-- The label of `f1a` on the nine lines. -/
@[expose] def pl1 (t : List ℤ) : List ℤ := [t.getD 0 0, 0, 0, t.getD 1 0, 0, 0, 0, 0, 0]

/-- The label of `f2a`, `f2b` on the nine lines. -/
@[expose] def pl2 (t : List ℤ) : List ℤ :=
  [t.getD 0 0, t.getD 1 0, 0, t.getD 2 0, t.getD 3 0, t.getD 4 0, 0, 0, 0]

private theorem extend_refl {K : ℕ} (α : Fin K → ℝ) :
    mellinZeroExtend (Function.Embedding.refl _) α = α := funext fun i =>
  mellinZeroExtend_apply (Function.Embedding.refl _) α i

variable {d : ℝ}

/-- **The value of a one-loop factor.** -/
theorem hasVal_ctOne (hd : Irr d) (h4 : 4 < d) {m : ℕ} {T : LinComb}
    (hl : padOk ![0, 3] 2 [1, (m + 1 : ℕ)] [1, 0, 0, (m + 1 : ℕ)] pl1 T = true) :
    HasVal (fun a : Fin 1 → ℝ => ctOne (m + 1 : ℕ) T d (a 0)) (setETargetValue f1a T f1aVal d) := by
  have h := (hasVal_padRho (p := 1) (q := 1) f1aJet pad1_at pad1_update j1 gU1 gF1 (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, m + 1]) (by simp [Fin.forall_fin_two])
    (νK := [1, (m + 1 : ℕ)]) (fun b => ?_) hl
    (f := fun α => ctInt ctLine1 ctExt1 [1, 0, 0, (m + 1 : ℕ)] (ctPad1 T) d
      (Fin.append ![α 0, 1, 1] ![α 1])) (fun α _ => ?_) hd h4).const_mul (ctFac [(m + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ)] *
          ∏ i, Complex.Gamma ((![1, m + 1] : Fin 2 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, this]
      rw [h1, one_mul]
      rfl
    · rw [ctOne, eInt]
      congr 2
  · refine (f1aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, 1, 1] ![α 1]) = pad1 (mellinZeroExtend f1aJet.g α) := by
      rw [show f1aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

/-- **The value of the part of `f2a`** of a two-loop factor. -/
theorem hasVal_ctTwoA (hd : Irr d) (h4 : 4 < d) {m : ℕ} {T : LinComb}
    (hl : padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
      [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)] pl2 T = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoA (m + 1 : ℕ) T d (a 0) (a 1))
      (setETargetValue f2a T f2aVal d) := by
  have h := (hasVal_padRho (p := 2) (q := 3) f2aJet pad2_at pad2_update j2 gU2a gF2a (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m + 1, m + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2a ctExt2a [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
      (ctPad2 T) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4])) (fun α _ => ?_) hd h4).const_mul
        (ctFac [(m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m + 1, m + 1] : Fin 5 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoA, eInt]
      congr 2
  · refine (f2aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4]) =
        pad2 (mellinZeroExtend f2aJet.g α) := by
      rw [show f2aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

/-- The extension by zero to the numerator line of `f2b`. -/
private theorem extend_f2b {M : Type*} [Zero M] (f : Fin 4 → M) :
    Function.extend f2bJet.g f 0 = ![f 0, f 1, f 2, f 3, 0] := by
  have h (i : Fin 4) : Function.extend f2bJet.g f 0 (Fin.castLE (by decide) i) = f i :=
    f2bJet.g.injective.extend_apply f 0 i
  have h4 : Function.extend f2bJet.g f 0 4 = 0 := Function.extend_apply' _ _ _ (by
    rintro ⟨i, hi⟩; revert i; decide)
  funext i
  fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h4

/-- **The value of the part of `f2b`** of a two-loop factor. -/
theorem hasVal_ctTwoB (hd : Irr d) (h4 : 4 < d) {m m' : ℕ} {T : LinComb}
    (hl : padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0]
      [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)] pl2 T = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) T d (a 0) (a 1))
      (setETargetValue f2b T f2bVal d) := by
  have h := (hasVal_padRho (p := 2) (q := 2) f2bJet pad2_at pad2_update j2 gU2b gF2b (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m' + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2b ctExt2b [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)]
      (ctPad2 T) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3])) (fun α _ => ?_) hd h4).const_mul
        (ctFac [(m + 1 : ℕ), (m' + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m' + 1] : Fin 4 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m')
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoB, eInt]
      congr 2
  · rw [FacetFamily.Split.Jet.pow, extend_f2b]
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3]) =
        pad2 (mellinZeroExtend f2bJet.g α) := by
      rw [show mellinZeroExtend f2bJet.g α = _ from extend_f2b α]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

/-! ### The products -/

/-- Scaleless labels do not change the value. -/
private theorem target_append {F : Family} {I : (Fin F.nProp → ℤ) → ℂ → ℂ} {d : ℂ}
    (hz : F.ZeroSectors I d) (T : LinComb) {R : LinComb}
    (hR : (R.all fun t => F.zeroPred t.1) = true) :
    setETargetValue F (T ++ R) I d = setETargetValue F T I d := by
  rw [setETargetValue, List.map_append, List.sum_append, setETargetValue, add_eq_left]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [hz.at (List.all_eq_true.1 hR t ht), mul_zero]

private theorem f2bVal_zeroSectors {d : ℂ} (hd : Irr d) : f2b.ZeroSectors f2bVal d :=
  fun _ hS _ hν => f2bVal_eq_zero hS hν hd

private theorem val_one_two {A : ℝ → ℂ} {B : ℝ → ℝ → ℂ} {u v : ℂ}
    (hA : HasVal (fun a : Fin 1 → ℝ => A (a 0)) u)
    (hB : HasVal (fun a : Fin 2 → ℝ => B (a 0) (a 1)) v) :
    HasVal (fun a : Fin 3 → ℝ => A (a 0) * B (a 1) (a 2)) (u * v) :=
  hA.mul_split (finSumFinEquiv (m := 1) (n := 2)) hB

private theorem val_two_one {A : ℝ → ℂ} {B : ℝ → ℝ → ℂ} {u v : ℂ}
    (hB : HasVal (fun a : Fin 2 → ℝ => B (a 0) (a 1)) v)
    (hA : HasVal (fun a : Fin 1 → ℝ => A (a 0)) u) :
    HasVal (fun a : Fin 3 → ℝ => B (a 0) (a 1) * A (a 2)) (v * u) :=
  hB.mul_split (finSumFinEquiv (m := 2) (n := 1)) hA

/-- **The value of the counterterm density is `setECtDR`.** -/
theorem hasVal_ctDens (hd : Irr d) (h4 : 4 < d) : HasVal (ctDens d) (setECtDR d) := by
  have z1 := f1aVal_zeroSectors hd
  have z2 := f2aVal_zeroSectors hd
  have z3 := f2bVal_zeroSectors hd
  have f₁ := (hasVal_ctOne hd h4 (m := 1) (T := f1aV0tTarget ++ ctF1aV0tRem)
    (by decide +kernel)).const_mul 8⁻¹
  have s := (hasVal_ctOne hd h4 (m := 0) (T := f1aS0Target ++ ctF1aS0Rem)
    (by decide +kernel)).const_mul 2⁻¹
  have f₁' := (hasVal_ctOne hd h4 (m := 2) (T := f1aV1tTarget) (by decide +kernel)).const_mul 8⁻¹
  have s' := (hasVal_ctOne hd h4 (m := 1) (T := f1aS1Target) (by decide +kernel)).const_mul 2⁻¹
  have v0 := hasVal_ctOne hd h4 (m := 1) (T := f1aV0pTarget ++ ctF1aV0pRem) (by decide +kernel)
  have v1 := hasVal_ctOne hd h4 (m := 2) (T := f1aV1pTarget) (by decide +kernel)
  have v2 := hasVal_ctOne hd h4 (m := 3) (T := f1aV2pTarget) (by decide +kernel)
  have f₂ := ((hasVal_ctTwoA hd h4 (m := 1) (T := f2aV0tTarget ++ ctF2aV0tRem)
    (by decide +kernel)).add (hasVal_ctTwoB hd h4 (m := 2) (m' := 1)
      (T := f2bV0tTarget ++ F2bBare.v0tCompletion) (by decide +kernel))).const_mul 8⁻¹
  have s₂ := ((hasVal_ctTwoA hd h4 (m := 0) (T := f2aS0Target ++ ctF2aS0Rem)
    (by decide +kernel)).add (hasVal_ctTwoB hd h4 (m := 1) (m' := 0)
      (T := f2bS0Target ++ F2bBare.s0Completion) (by decide +kernel))).const_mul 2⁻¹
  have w0 := (hasVal_ctTwoA hd h4 (m := 1) (T := f2aV0pTarget ++ ctF2aV0pRem)
    (by decide +kernel)).add (hasVal_ctTwoB hd h4 (m := 2) (m' := 1)
      (T := f2bV0pTarget ++ ctF2bV0pRem) (by decide +kernel))
  have w1 := (hasVal_ctTwoA hd h4 (m := 2) (T := f2aV1pTarget ++ ctF2aV1pRem)
    (by decide +kernel)).add (hasVal_ctTwoB hd h4 (m := 3) (m' := 2)
      (T := f2bV1pTarget ++ ctF2bV1pRem) (by decide +kernel))
  rw [target_append z1 _ (by decide +kernel)] at f₁ s v0
  rw [target_append z2 _ (by decide +kernel), target_append z3 _ (by decide +kernel)] at f₂ s₂ w0 w1
  have f₁ := f₁.congr (g' := fun a => ctF₁ d (a 0)) fun a _ => by rw [ctF₁, div_eq_inv_mul]; rfl
  have s := s.congr (g' := fun a => ctS₁ d (a 0)) fun a _ => by rw [ctS₁, div_eq_inv_mul]; rfl
  have f₁' := f₁'.congr (g' := fun a => ctF₁' d (a 0)) fun a _ => by rw [ctF₁', div_eq_inv_mul]; rfl
  have s' := s'.congr (g' := fun a => ctS₁' d (a 0)) fun a _ => by rw [ctS₁', div_eq_inv_mul]; rfl
  have v0 := v0.congr (g' := fun a => ctV0One d (a 0)) fun a _ => by rfl
  have v1 := v1.congr (g' := fun a => ctV1One d (a 0)) fun a _ => by rfl
  have v2 := v2.congr (g' := fun a => ctV2One d (a 0)) fun a _ => by rfl
  have f₂ := f₂.congr (g' := fun a => ctF₂ d (a 0) (a 1)) fun a _ => by
    rw [ctF₂, div_eq_inv_mul]; rfl
  have s₂ := s₂.congr (g' := fun a => ctS₂ d (a 0) (a 1)) fun a _ => by
    rw [ctS₂, div_eq_inv_mul]; rfl
  have w0 := w0.congr (g' := fun a => ctV0Two d (a 0) (a 1)) fun a _ => by rfl
  have w1 := w1.congr (g' := fun a => ctV1Two d (a 0) (a 1)) fun a _ => by rfl
  have h := ((((((((((val_one_two s w1).const_mul (-1)).add
    ((val_one_two f₁ w0).const_mul (-1))).add ((val_two_one f₂ v0).const_mul (-1))).add
    ((val_two_one s₂ v1).const_mul (-1))).add (hasVal_three s s' v1)).add
    (hasVal_three s s v2)).add (hasVal_three f₁ s v1)).add (hasVal_three f₁ f₁ v0)).add
    (hasVal_three s f₁' v0))
  convert h.congr fun a _ => ?_ using 1
  · simp only [setECtDR]
    ring
  · simp only [ctDens]
    ring

end QED.ThreeLoopE.CtVal
