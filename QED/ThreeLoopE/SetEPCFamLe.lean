/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCFam
public import QED.ThreeLoopE.SetESep
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination of a whole family from the checks

This file is independent of the family.

* `pfTerm` is the term of a forest element with the powers of the parameters. It is measurable in
  the parameters, continuous in the dimension where the determinant is not zero, and real at
  `d = 4`.
* `PfOk` collects the checks: the facts about the numerator, the configurations and the orders.
* `PfOk.sum_le`: a density which is the signed sum of the pieces of every pattern is bounded by a
  constant times the majorant `pMaj (1 / 400)`, uniformly for `|d - 4| ≤ 1 / 50`.
* `sepDom_of_le`, `integrableOn_of_sepDom`, `continuousOn_integral_of_sepDom`: domination, integrability,
  and continuity of the integral.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss MeasureTheory

/-! ### The ninth line -/

/-- The eight parameters, with a zero on the numerator-only denominator. -/
@[expose] def pPad (α : Fin 8 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, 0]

theorem pPad_last (α : Fin 8 → ℝ) : pPad α 8 = 0 := rfl

theorem pPad_castSucc (α : Fin 8 → ℝ) (e : Fin 8) : pPad α e.castSucc = α e := by
  fin_cases e <;> rfl

section Row

variable {β : Fin 9 → ℝ} (h : β 8 = 0) (L : Fin 9 → Fin 3 → ℤ)
include h

theorem gMat_pRow : gMat (pRow L) β = gMat L β := by
  ext a b
  simp only [gMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 8
  · rw [hi, h, zero_mul, zero_mul]
  · rw [pRow, ite_eq_right hi]

theorem gVec_pRow (e : Fin 9 → ℤ) : gVec (pRow L) e β = gVec L e β := by
  ext a
  simp only [gVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 8
  · rw [hi, h, zero_mul, zero_mul]
  · rw [pRow, ite_eq_right hi]

theorem gU_pRow : gU (pRow L) β = gU L β := by rw [gU, gMat_pRow h]; rfl

/-- **The value of a term does not see the line without a parameter.** -/
theorem val_pRow (e : Fin 9 → ℤ) (dm : Fin 9 → Bool) (P : MvPolynomial (Fin 10) ℤ) (d : ℂ) :
    (⟨pRow L, e, dm, P⟩ : PTerm).val d β = (⟨L, e, dm, P⟩ : PTerm).val d β := by
  simp only [PTerm.val, PTerm.ex, gF, gPt, gS, gC, gU, gMat_pRow h, gVec_pRow h]

end Row

/-! ### Leading parts -/

theorem pComponent_comm (w w' : Fin 10 → ℕ) (n n' : ℕ) (P : MvPolynomial (Fin 10) ℤ) :
    weightedHomogeneousComponent w n (weightedHomogeneousComponent w' n' P) =
      weightedHomogeneousComponent w' n' (weightedHomogeneousComponent w n P) := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent]
  split_ifs <;> rfl

/-- The order of the blocks does not matter for the leading part. -/
theorem pTop_perm {T T' : List PBlk} (h : T.Perm T') (N : MvPolynomial (Fin 10) ℤ) :
    pTop T N = pTop T' N := by
  induction h with
  | nil => rfl
  | cons Y _ ih => simp only [pTop, List.foldr_cons] at ih ⊢; rw [ih]
  | swap Y Z T => exact pComponent_comm _ _ _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

/-! ### Regularity of a term -/

section Meas

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

theorem measurable_pPad (i : Fin 9) : Measurable fun α : Fin 8 → ℝ => pPad α i := by
  refine Fin.lastCases ?_ (fun e => ?_) i
  · exact measurable_const
  · simp only [pPad_castSucc]; exact measurable_pi_apply e

private theorem meas_gMat (a b : Fin 3) :
    Measurable fun α : Fin 8 → ℝ => gMat L (pPad α) a b := by
  simp only [gMat, Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_pPad i).mul_const _

private theorem meas_gVec (a : Fin 3) : Measurable fun α : Fin 8 → ℝ => gVec L e (pPad α) a := by
  simp only [gVec]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_pPad i).mul_const _

private theorem meas_gU : Measurable fun α : Fin 8 → ℝ => gU L (pPad α) := by
  have := meas_gMat L
  simp only [gU, Matrix.det_fin_three]; fun_prop

private theorem meas_adj (a b : Fin 3) :
    Measurable fun α : Fin 8 → ℝ => (gMat L (pPad α)).adjugate a b := by
  have := meas_gMat L
  fin_cases a <;> fin_cases b <;> simp only [Matrix.adjugate_fin_three] <;> simp <;> fun_prop

private theorem meas_gPt (d : ℂ) (i : Fin 10) :
    Measurable fun α : Fin 8 → ℝ => gPt L e d (pPad α) i := by
  have hU := meas_gU L; have hV := meas_gVec L e; have hA := meas_adj L
  have hS : ∀ j, Measurable fun α : Fin 8 → ℝ => (gS L e (pPad α) j : ℂ) := fun j => by
    simp only [gS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
  have hC : ∀ j k, Measurable fun α : Fin 8 → ℝ => (gC L (pPad α) j k : ℂ) := fun j k => by
    simp only [gC]; fun_prop
  fin_cases i
  exacts [hS 0, hS 1, hS 2, hC 0 0, hC 0 1, hC 0 2, hC 1 1, hC 1 2, hC 2 2, measurable_const]

end Meas

/-- A term with the powers of the parameters. -/
@[expose] noncomputable def PTerm.full (t : PTerm) (ν : Fin 8 → ℕ) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (ν i - 1)) * t.val d (pPad α)

/-- A term is measurable in the parameters. -/
theorem PTerm.measurable_full (t : PTerm) (ν : Fin 8 → ℕ) (d : ℂ) : Measurable (t.full ν d) := by
  have hU := meas_gU t.L
  have hV := meas_gVec t.L t.e; have hA := meas_adj t.L
  have hE : Measurable fun α => t.ex (pPad α) := by
    unfold PTerm.ex
    refine Measurable.add ?_ (Finset.measurable_fun_sum _ fun i _ => ?_)
    · simp only [gF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
    · split_ifs; exacts [measurable_pPad i, measurable_const]
  have hP : Measurable fun α => aeval (gPt t.L t.e d (pPad α)) t.P := by
    simp only [aeval_sum]
    exact Finset.measurable_fun_sum _ fun m _ => (Finset.measurable_fun_prod _ fun i _ =>
      (meas_gPt t.L t.e d i).pow_const _).const_mul _
  have hN : Measurable fun α : Fin 8 → ℝ => ∏ i, (α i : ℂ) ^ (ν i - 1) :=
    Finset.measurable_fun_prod _ fun i _ => by fun_prop
  unfold PTerm.full PTerm.val; fun_prop

/-- A term is continuous in the dimension where the determinant is not zero. -/
theorem PTerm.continuous_full (t : PTerm) (ν : Fin 8 → ℕ) {α : Fin 8 → ℝ}
    (h : gU t.L (pPad α) ≠ 0) : Continuous fun d => t.full ν d α := by
  have h1 : Continuous fun d : ℂ => (gU t.L (pPad α) : ℂ) ^ (-d / 2) :=
    (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow (Or.inl (by exact_mod_cast h))
  have h2 : ∀ i, Continuous fun d : ℂ => gPt t.L t.e d (pPad α) i := fun i => by
    fin_cases i <;> first | exact continuous_id | exact continuous_const
  have h3 : Continuous fun d => aeval (gPt t.L t.e d (pPad α)) t.P := by
    simp only [aeval_sum]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (h2 i).pow _)
  unfold PTerm.full PTerm.val; fun_prop

/-- A term is real at `d = 4` where the determinant is positive. -/
theorem PTerm.full_four (t : PTerm) (ν : Fin 8 → ℕ) {α : Fin 8 → ℝ} (h : 0 < gU t.L (pPad α)) :
    t.full ν 4 α ∈ Complex.ofRealHom.range := by
  have o : ∀ x : ℝ, (x : ℂ) ∈ Complex.ofRealHom.range := fun x => ⟨x, rfl⟩
  have hU : (gU t.L (pPad α) : ℂ) ^ (-(4 : ℂ) / 2) ∈ Complex.ofRealHom.range :=
    ⟨gU t.L (pPad α) ^ (-4 / 2 : ℝ), by
      change ((gU t.L (pPad α) ^ (-4 / 2 : ℝ) : ℝ) : ℂ) = _
      rw [Complex.ofReal_cpow h.le]; norm_num⟩
  refine mul_mem (prod_mem fun _ _ => pow_mem (o _) _) (mul_mem (mul_mem hU (o _)) ?_)
  rw [aeval_sum]
  refine sum_mem fun m _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem ?_ _)
  fin_cases i <;> exact o _

/-! ### The checks of a family -/

section Family

variable {X Y : Type} (F : PFam X Y) (N : MvPolynomial (Fin 10) ℤ)

/-- The term of the forest element `x`, without the powers of the parameters. -/
@[expose] noncomputable def pfVal (x : X) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  ((F.line x).term (F.tops x) N).val d (pPad α)

/-- The value of a piece, without the powers of the parameters. -/
@[expose] noncomputable def pfPc (d : ℂ) (α : Fin 8 → ℝ) : PPiece X Y → ℂ
  | (x, none) => pfVal F N x d α
  | (x, some y) => pfVal F N x d α - pfVal F N (F.join x y) d α

/-- **The finite checks of a family**: the bounds of the numerator, the table of configurations
and the orders. -/
structure PfOk (tab : X → Option Y → List ℕ) (pats : List (List (PPiece X Y)))
    (G : List (List (Fin 8))) : Prop where
  ν_pos : ∀ e, 1 ≤ F.ν e
  facts : ∀ f ∈ F.facts, f.Holds N
  cDeg : ∀ m ∈ N.support, Finsupp.weight pCW m ≤ F.n
  tops : ∀ x y, tab x (some y) = [] ∨ (F.tops (F.join x y)).Perm (F.blk y :: F.tops x)
  cfg : ∀ x y, (tab x y).all (pfCfg F x y) = true
  ne : ∀ g ∈ G, g ≠ []
  cov : ∀ e, ∃ g ∈ G, e ∈ g
  run : ∀ s ∈ G.sections, ∃ h, pfRun F tab pats G s s.permutations' h = true

variable {F N} {tab : X → Option Y → List ℕ} {pats : List (List (PPiece X Y))}
  {G : List (List (Fin 8))}

private theorem reg_of_at {c : ℕ} {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e) (h : PfAt c α)
    {M : Fin 9 → Fin 3 → ℤ} (hM : pfMsk c M = true) : PReg M (pfB c) (pPad α) := by
  have hb : ∀ r, pPad α (pfB c r) = α (pfBe c r) := fun r => pPad_castSucc α _
  refine ⟨fun e => by rw [pPad_castSucc]; exact hα e, pPad_last α, ?_, ?_, fun i r hi => ?_⟩
  · rw [hb, hb]; exact h.le₀₁
  · rw [hb, hb]; exact h.le₁₂
  · rw [hb]
    revert hi
    refine Fin.lastCases (fun _ => ?_) (fun e he => ?_) i
    · exact (hα _).le
    · rw [pPad_castSucc]
      simp only [pfMsk, pAll8_iff, pAll_iff, Bool.or_eq_true, decide_eq_true_eq] at hM
      exact h.bit e r ((hM e r).resolve_right he)

variable (F N) in
/-- The bound of a piece in the region of a configuration. -/
@[expose] def PfBd (p : PPiece X Y) (c : ℕ) (C : ℝ) : Prop := ∀ (α : Fin 8 → ℝ) (d : ℂ),
  (∀ e, 0 < α e) → ‖d - 4‖ ≤ 1 / 50 → PfAt c α →
    Real.exp (∑ e, (F.ν e : ℝ) * Real.log (α e)) * ‖pfPc F N d α p‖ ≤
      C * Real.exp (-∑ e, 1 / 400 * |Real.log (α e)|)

theorem PfBd.mono {p : PPiece X Y} {c : ℕ} {C C' : ℝ} (h : C ≤ C') (hb : PfBd F N p c C) :
    PfBd F N p c C' := fun α d hα hd ha => (hb α d hα hd ha).trans
  (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- **A checked configuration gives the bound of its piece.** -/
theorem PfOk.bd (H : PfOk F N tab pats G) (p : PPiece X Y) (c : ℕ) (hc : c ∈ tab p.1 p.2) :
    ∃ C, 0 ≤ C ∧ PfBd F N p c C := by
  have h := List.all_eq_true.1 (H.cfg p.1 p.2) c hc
  obtain ⟨x, _ | y⟩ := p
  · simp only [pfCfg, Bool.and_eq_true, pEval_eq] at h
    obtain ⟨C, hC, hb⟩ := pCfg1_le H.ν_pos H.facts H.cDeg h.1
    refine ⟨C, hC, fun α d hα hd ha => ?_⟩
    have := hb (pPad α) d (reg_of_at hα ha h.2) hd
    simp only [pPad_castSucc] at this
    exact this
  · simp only [pfCfg, Bool.and_eq_true, pEval_eq, pEval9_eq, decide_eq_true_eq] at h
    obtain ⟨h1, ⟨⟨m1, m2⟩, ho⟩, hi⟩ := h
    obtain ⟨o, i, eo, ei, C, hC, hb⟩ := pCfg2_le H.ν_pos H.facts H.cDeg h1
    have eo' : o = pfO c := eo.trans ho.symm
    have ei' : i = pfI c := ei.trans hi.symm
    refine ⟨C, hC, fun α d hα hd ha => ?_⟩
    have := hb (pPad α) d (reg_of_at hα ha m1) (reg_of_at hα ha m2) (by
      rw [eo', ei']
      have := ha.crit
      simpa only [pfB, pPad_castSucc] using this) hd
    simp only [pPad_castSucc] at this
    have e : pfVal F N (F.join x y) d α =
        ((F.line (F.join x y)).term (F.blk y :: F.tops x) N).val d (pPad α) := by
      rw [pfVal, PLine.term, PLine.term, pTop_perm ((H.tops x y).resolve_left
        (List.ne_nil_of_mem hc))]
    rw [pfPc, e]
    exact this

private theorem exists_bound {ι : Type*} {P : ι → ℝ → Prop}
    (mono : ∀ i C C', C ≤ C' → P i C → P i C') :
    ∀ l : List ι, (∀ i ∈ l, ∃ C, 0 ≤ C ∧ P i C) → ∃ C, 0 ≤ C ∧ ∀ i ∈ l, P i C
  | [], _ => ⟨0, le_rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨C, hC, h1⟩ := exists_bound mono l fun i hi => h i (List.mem_cons_of_mem _ hi)
    obtain ⟨C', -, h2⟩ := h a List.mem_cons_self
    refine ⟨max C C', hC.trans (le_max_left _ _), List.forall_mem_cons.2
      ⟨mono _ _ _ (le_max_right _ _) h2, fun i hi => mono _ _ _ (le_max_left _ _) (h1 i hi)⟩⟩

/-- One constant for all pieces and all configurations. -/
theorem PfOk.exists_bd (H : PfOk F N tab pats G) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ pats.flatten, ∀ c ∈ tab p.1 p.2, PfBd F N p c C :=
  exists_bound (P := fun p C => ∀ c ∈ tab p.1 p.2, PfBd F N p c C)
    (fun p _ _ h (hb : ∀ c ∈ tab p.1 p.2, PfBd F N p c _) c hc => (hb c hc).mono h) _ fun p _ =>
      exists_bound (P := PfBd F N p) (fun _ _ _ h hb => hb.mono h) _ (H.bd p)

private theorem norm_sum_le' {ι : Type*} {f : ι → ℂ} {B : ℝ} : ∀ l : List ι,
    (∀ i ∈ l, ‖f i‖ ≤ B) → ‖(l.map f).sum‖ ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have h1 := norm_sum_le' l fun i hi => h i (List.mem_cons_of_mem _ hi)
    have h2 := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (f a) (l.map f).sum]

/-- **The pointwise bound of a subtracted density.** `f` is the signed sum of the pieces of every
pattern, with signs `σ`. -/
theorem PfOk.sum_le (H : PfOk F N tab pats G) {σ : X → ℂ} (hσ : ∀ x, ‖σ x‖ = 1)
    {f : ℂ → (Fin 8 → ℝ) → ℂ} (hf : ∀ l ∈ pats, ∀ d α, f d α =
      (∏ i, (α i : ℂ) ^ (F.ν i - 1)) * (l.map fun p => σ p.1 * pfPc F N d α p).sum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin 8 → ℝ) (d : ℂ), (∀ e, 0 < α e) →
      ‖d - 4‖ ≤ 1 / 50 → ‖f d α‖ ≤ C * pMaj (1 / 400) α := by
  obtain ⟨C, hC, hb⟩ := H.exists_bd
  refine ⟨pats.flatten.length * C, by positivity, fun α d hα hd => ?_⟩
  obtain ⟨l, hl, h⟩ := pfRun_sound H.ne H.cov H.run hα
  have hp : 0 < ∏ e, α e := Finset.prod_pos fun e _ => hα e
  have e1 : ‖∏ i, (α i : ℂ) ^ (F.ν i - 1)‖ =
      Real.exp (∑ e, (F.ν e : ℝ) * Real.log (α e)) / ∏ e, α e := by
    rw [norm_prod, eq_div_iff hp.ne', Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hα e).le, ← pow_succ,
      Nat.sub_add_cancel (H.ν_pos e), mul_comm, Real.exp_mul, Real.exp_log (hα e),
      Real.rpow_natCast]
  have e2 : pMaj (1 / 400) α =
      Real.exp (-∑ e, 1 / 400 * |Real.log (α e)|) / ∏ e, α e := by
    simp only [pMaj, pMaj₁, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have key : ∀ p ∈ l, ‖(∏ i, (α i : ℂ) ^ (F.ν i - 1)) * (σ p.1 * pfPc F N d α p)‖ ≤
      C * pMaj (1 / 400) α := fun p hp' => by
    obtain ⟨c, hc, ha⟩ := h p hp'
    have := hb p (List.mem_flatten.2 ⟨l, hl, hp'⟩) c hc α d hα hd ha
    rw [norm_mul, norm_mul, hσ, one_mul, e1, e2, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hp.le
  have M0 : 0 ≤ C * pMaj (1 / 400) α := by rw [e2]; positivity
  have hle : (l.length : ℝ) ≤ pats.flatten.length := by
    exact_mod_cast (List.sublist_flatten_of_mem hl).length_le
  rw [hf l hl, ← List.sum_map_mul_left]
  calc _ ≤ l.length * (C * pMaj (1 / 400) α) := norm_sum_le' l key
    _ ≤ pats.flatten.length * (C * pMaj (1 / 400) α) := mul_le_mul_of_nonneg_right hle M0
    _ = _ := by ring

end Family

/-! ### From the bound to the integral -/

theorem measurableSet_pPos : MeasurableSet {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

section Integral

variable {f : ℂ → (Fin 8 → ℝ) → ℂ}

/-- **Domination by one integrable function**, uniformly in the dimension. -/
theorem sepDom_of_le (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin 8 → ℝ) (d : ℂ), (∀ e, 0 < α e) →
    ‖d - 4‖ ≤ 1 / 50 → ‖f d α‖ ≤ C * pMaj (1 / 400) α) :
    SetESep.SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i} (Metric.closedBall 4 (1 / 50)) f := by
  obtain ⟨C, -, h⟩ := h
  refine ⟨fun α => C * pMaj (1 / 400) α, (integrableOn_pMaj (by norm_num)).const_mul C,
    fun d hd α hα => h α d hα ?_⟩
  rwa [mem_closedBall_iff_norm] at hd

variable (h : SetESep.SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i} (Metric.closedBall 4 (1 / 50)) f)
  (hm : ∀ d, Measurable (f d))
include h hm

/-- A dominated density is integrable for `|d - 4| ≤ 1 / 50`. -/
theorem integrableOn_of_sepDom {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    IntegrableOn (f d) {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  obtain ⟨g, hg, h⟩ := h
  exact Integrable.mono' hg (hm d).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_pPos).mono fun α hα => h d (mem_closedBall_iff_norm.2 hd) α hα)

/-- **The integral of a dominated density is continuous in the dimension** near `4`. -/
theorem continuousOn_integral_of_sepDom
    (hc : ∀ {α : Fin 8 → ℝ}, (∀ i, 0 < α i) → Continuous fun d => f d α) : ContinuousOn
    (fun d => ∫ α in {α : Fin 8 → ℝ | ∀ i, 0 < α i}, f d α) (Metric.closedBall 4 (1 / 50)) := by
  obtain ⟨g, hg, h⟩ := h
  have hS := measurableSet_pPos
  exact continuousOn_of_dominated (fun d _ => (hm d).aestronglyMeasurable)
    (fun d hd => (ae_restrict_mem hS).mono fun α hα => h d hd α hα) hg
    ((ae_restrict_mem hS).mono fun α hα => (hc hα).continuousOn)

end Integral

end QED.ThreeLoopE.SetEPC
