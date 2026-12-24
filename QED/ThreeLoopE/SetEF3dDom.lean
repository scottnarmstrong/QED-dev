/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dOrder
public import QED.ThreeLoopE.SetEF3dTab
public import QED.ThreeLoopE.SetESep
import QED.ThreeLoopE.SetEF3dCfg1
import QED.ThreeLoopE.SetEF3dCfg2
import QED.ThreeLoopE.SetEF3dCfg3
import QED.ThreeLoopE.SetEF3dCfg4
import QED.ThreeLoopE.SetEF3dCfg5
import QED.ThreeLoopE.SetEF3dCfg6
import QED.ThreeLoopE.SetEF3dOrd1
import QED.ThreeLoopE.SetEF3dOrd2
import QED.ThreeLoopE.SetEF3dOrd3
import QED.ThreeLoopE.SetEF3dOrd4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination of the subtracted density of f3d

`dSharp_dominated`: on the positive parameters the density `dSharp d` is bounded by one integrable
function for all complex `d` with `|d - 4| ≤ 1 / 50`. The majorant is a constant times
`∏ exp (-|log α e| / 400) / α e`.
-/

public section

namespace QED.ThreeLoopE.SetEF3d

open SetEPC MeasureTheory

/-! ### The tables -/

/-- Every configuration of the table passes the check. -/
theorem dTab_ok (X : DForest) (Y : Option DBlk) : (dTab X Y).all (dCfg X Y) = true := by
  rcases X with _ | _ | _ | _ | _ | _ <;> rcases Y with _ | _ | _ | _ <;>
    simp only [dTab, List.all_append, List.all_nil, Bool.and_self,
      dT0_ok, dT1_ok, dT2_ok, dT3_ok, dT4_ok, dT5_ok, dT6_ok, dT7_ok, dT8_ok,
      dT9_ok, dT10_ok, dT11_ok, dT12_ok, dT13_ok, dT14_ok, dT15_ok, dT16_ok, dT17_ok,
      dT18_ok, dT19_ok, dT20_ok, dT21_ok, dT22_ok, dT23_ok, dT24_ok, dT25_ok, dT26_ok,
      dT27_ok, dT28_ok, dT29_ok, dT30_ok, dT31_ok, dT32_ok, dT33_ok]

private theorem all_of_slices {β : Type*} {p : β → Bool} {l : List β} (hl : l.length = 720)
    (h0 : ((l.drop 0).take 180).all p = true) (h1 : ((l.drop 180).take 180).all p = true)
    (h2 : ((l.drop 360).take 180).all p = true) (h3 : ((l.drop 540).take 180).all p = true) :
    ∀ x ∈ l, p x = true := by
  have e : l = (l.drop 0).take 180 ++ ((l.drop 180).take 180 ++ ((l.drop 360).take 180 ++
      (l.drop 540).take 180)) := by
    have e3 : (l.drop 540).take 180 = l.drop 540 := List.take_of_length_le (by simp [hl])
    have s : ∀ n, (l.drop n).take 180 ++ l.drop (n + 180) = l.drop n := fun n => by
      rw [← List.drop_drop, List.take_append_drop]
    rw [e3, s 360, s 180, s 0, List.drop_zero]
  rw [e]
  simp only [List.mem_append]
  rintro x (h | h | h | h)
  exacts [List.all_eq_true.1 h0 x h, List.all_eq_true.1 h1 x h, List.all_eq_true.1 h2 x h,
    List.all_eq_true.1 h3 x h]

theorem length_dOrd (s₁ s₂ : Fin 8) : (dOrd s₁ s₂).length = 720 := by
  rw [dOrd, ← (List.permutations_perm_permutations' _).length_eq, List.length_permutations]
  simp [Nat.factorial]

/-- Every order passes the check. -/
theorem dZone_ok : ∀ s₁ ∈ [(0 : Fin 8), 3], ∀ s₂ ∈ [(1 : Fin 8), 7], ∀ o ∈ dOrd s₁ s₂,
    dZone dTab s₁ s₂ o = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨all_of_slices (length_dOrd 0 1) dZone01_0 dZone01_1 dZone01_2 dZone01_3,
    all_of_slices (length_dOrd 0 7) dZone07_0 dZone07_1 dZone07_2 dZone07_3⟩,
    all_of_slices (length_dOrd 3 1) dZone31_0 dZone31_1 dZone31_2 dZone31_3,
    all_of_slices (length_dOrd 3 7) dZone37_0 dZone37_1 dZone37_2 dZone37_3⟩

/-! ### The bound of one piece -/

theorem dPair_of_mem {X : DForest} {Y : DBlk} {c : ℕ} (h : c ∈ dTab X (some Y)) : DPair X Y := by
  unfold DPair
  cases X <;> cases Y <;> first | (simp; done) | simp [dTab] at h

private theorem reg_of_at {c : ℕ} {α : Fin 8 → ℝ} (hα : ∀ e, 0 < α e) (h : DAt c α)
    {M : Fin 9 → Fin 3 → ℤ} (hM : dMsk c M = true) : PReg M (dB c) (dPad α) := by
  have hb : ∀ r, dPad α (dB c r) = α (dBe c r) := fun r => dPad_castSucc α _
  refine ⟨fun e => by rw [dPad_castSucc]; exact hα e, dPad_last α, ?_, ?_, fun i r hi => ?_⟩
  · rw [hb, hb]; exact h.le₀₁
  · rw [hb, hb]; exact h.le₁₂
  · rw [hb]
    revert hi
    refine Fin.lastCases (fun _ => ?_) (fun e he => ?_) i
    · exact (hα _).le
    · rw [dPad_castSucc]
      simp only [dMsk, dAll_iff, pAll_iff, Bool.or_eq_true, decide_eq_true_eq] at hM
      exact h.bit e r ((hM e r).resolve_right he)

/-- The bound of a piece in the region of a configuration. -/
@[expose] def DBd (p : DPiece) (c : ℕ) (C : ℝ) : Prop := ∀ (α : Fin 8 → ℝ) (d : ℂ),
  (∀ e, 0 < α e) → ‖d - 4‖ ≤ 1 / 50 → DAt c α →
    Real.exp (∑ e, (dNu e : ℝ) * Real.log (α e)) * ‖dPc d α p‖ ≤
      C * Real.exp (-∑ e, 1 / 400 * |Real.log (α e)|)

theorem dBd_of_cfg (p : DPiece) (c : ℕ) (hc : c ∈ dTab p.1 p.2) : ∃ C, 0 ≤ C ∧ DBd p c C := by
  have hν : ∀ e, 1 ≤ dNu e := by decide
  have h := List.all_eq_true.1 (dTab_ok p.1 p.2) c hc
  obtain ⟨X, _ | Y⟩ := p
  · simp only [dCfg, Bool.and_eq_true, pEval_eq] at h
    obtain ⟨C, hC, hb⟩ := pCfg1_le hν dNum_facts dNum_cDeg h.1
    refine ⟨C, hC, fun α d hα hd ha => ?_⟩
    have := hb (dPad α) d (reg_of_at hα ha h.2) hd
    simp only [dPad_castSucc] at this
    exact this
  · simp only [dCfg, Bool.and_eq_true, pEval_eq, pEval9_eq, decide_eq_true_eq] at h
    obtain ⟨h1, ⟨⟨m1, m2⟩, ho⟩, hi⟩ := h
    obtain ⟨o, i, eo, ei, C, hC, hb⟩ := pCfg2_le hν dNum_facts dNum_cDeg h1
    have eo' : o = dO c := eo.trans ho.symm
    have ei' : i = dI c := ei.trans hi.symm
    refine ⟨C, hC, fun α d hα hd ha => ?_⟩
    have := hb (dPad α) d (reg_of_at hα ha m1) (reg_of_at hα ha m2) (by
      rw [eo', ei']
      have := ha.crit
      simpa only [dB, dPad_castSucc] using this) hd
    simp only [dPad_castSucc] at this
    rw [dPc, dVal_join (dPair_of_mem hc)]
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

theorem DBd.mono {p : DPiece} {c : ℕ} {C C' : ℝ} (h : C ≤ C') (hb : DBd p c C) : DBd p c C' :=
  fun α d hα hd ha => (hb α d hα hd ha).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- One constant for all pieces and all configurations. -/
theorem exists_dBd : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ dPats.flatten, ∀ c ∈ dTab p.1 p.2, DBd p c C :=
  exists_bound (P := fun p C => ∀ c ∈ dTab p.1 p.2, DBd p c C)
    (fun p _ _ h (hb : ∀ c ∈ dTab p.1 p.2, DBd p c _) c hc => (hb c hc).mono h) _ fun p _ =>
      exists_bound (P := DBd p) (fun _ _ _ h hb => hb.mono h) _ (dBd_of_cfg p)

/-! ### Domination -/

private theorem norm_sum_le' {ι : Type*} {f : ι → ℂ} {B : ℝ} : ∀ l : List ι, (∀ i ∈ l, ‖f i‖ ≤ B) →
    ‖(l.map f).sum‖ ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have h1 := norm_sum_le' l fun i hi => h i (List.mem_cons_of_mem _ hi)
    have h2 := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (f a) (l.map f).sum]

theorem norm_dSgn (X : DForest) : ‖dSgn X‖ = 1 := by cases X <;> simp [dSgn]

/-- **The pointwise bound of the subtracted density**, uniform in the dimension. -/
theorem dSharp_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin 8 → ℝ) (d : ℂ), (∀ e, 0 < α e) →
    ‖d - 4‖ ≤ 1 / 50 → ‖dSharp d α‖ ≤ C * pMaj (1 / 400) α := by
  obtain ⟨C, hC, hb⟩ := exists_dBd
  refine ⟨6 * C, by positivity, fun α d hα hd => ?_⟩
  obtain ⟨l, hl, h⟩ := dZone_sound dZone_ok hα
  have hp : 0 < ∏ e, α e := Finset.prod_pos fun e _ => hα e
  have e1 : ‖∏ i, (α i : ℂ) ^ (dNu i - 1)‖ =
      Real.exp (∑ e, (dNu e : ℝ) * Real.log (α e)) / ∏ e, α e := by
    rw [norm_prod, eq_div_iff hp.ne', Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hν : 1 ≤ dNu e := by revert e; decide
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hα e).le, ← pow_succ,
      Nat.sub_add_cancel hν, mul_comm, Real.exp_mul, Real.exp_log (hα e), Real.rpow_natCast]
  have e2 : pMaj (1 / 400) α =
      Real.exp (-∑ e, 1 / 400 * |Real.log (α e)|) / ∏ e, α e := by
    simp only [pMaj, pMaj₁, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have h6 : (l.length : ℝ) ≤ 6 := by
    have : ∀ l ∈ dPats, l.length ≤ 6 := by decide
    exact_mod_cast this l hl
  have key : ∀ p ∈ l, ‖(∏ i, (α i : ℂ) ^ (dNu i - 1)) * (dSgn p.1 * dPc d α p)‖ ≤
      C * pMaj (1 / 400) α := fun p hp' => by
    obtain ⟨c, hc, ha⟩ := h p hp'
    have := hb p (List.mem_flatten.2 ⟨l, hl, hp'⟩) c hc α d hα hd ha
    rw [norm_mul, norm_mul, norm_dSgn, one_mul, e1, e2, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hp.le
  have M0 : 0 ≤ C * pMaj (1 / 400) α := by rw [e2]; positivity
  rw [dSharp_eq_sum hl, ← List.sum_map_mul_left]
  calc _ ≤ l.length * (C * pMaj (1 / 400) α) := norm_sum_le' l key
    _ ≤ 6 * (C * pMaj (1 / 400) α) := mul_le_mul_of_nonneg_right h6 M0
    _ = _ := by ring

/-- **Domination of the subtracted density of f3d with sharp damping.** One integrable function on
the positive parameters bounds `dSharp d` for all complex `d` with `|d - 4| ≤ 1 / 50`. -/
theorem dSharp_dominated : SetESep.SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i}
    (Metric.closedBall 4 (1 / 50)) dSharp := by
  obtain ⟨C, -, h⟩ := dSharp_le
  refine ⟨fun α => C * pMaj (1 / 400) α, (integrableOn_pMaj (by norm_num)).const_mul C,
    fun d hd α hα => h α d hα ?_⟩
  rwa [mem_closedBall_iff_norm] at hd

theorem measurableSet_dPos : MeasurableSet {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The subtracted density of f3d is integrable for `|d - 4| ≤ 1 / 50`. -/
theorem integrableOn_dSharp {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    IntegrableOn (dSharp d) {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  obtain ⟨g, hg, h⟩ := dSharp_dominated
  have hS := measurableSet_dPos
  exact Integrable.mono' hg (measurable_dSharp d).aestronglyMeasurable
    ((ae_restrict_mem hS).mono fun α hα => h d (mem_closedBall_iff_norm.2 hd) α hα)

/-- **The integral of the subtracted density is continuous in the dimension** near `4`. -/
theorem continuousOn_integral_dSharp : ContinuousOn
    (fun d => ∫ α in {α : Fin 8 → ℝ | ∀ i, 0 < α i}, dSharp d α)
    (Metric.closedBall 4 (1 / 50)) := by
  obtain ⟨g, hg, h⟩ := dSharp_dominated
  have hS := measurableSet_dPos
  refine continuousOn_of_dominated (fun d _ => (measurable_dSharp d).aestronglyMeasurable)
    (fun d hd => (ae_restrict_mem hS).mono fun α hα => h d hd α hα) hg
    ((ae_restrict_mem hS).mono fun α hα => (continuous_dSharp hα).continuousOn)

end QED.ThreeLoopE.SetEF3d
