/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCFamLe
public import QED.ThreeLoopE.SetEF3aTab
import QED.ThreeLoopE.SetEF3aFacts
import QED.ThreeLoopE.SetEF3aCfg1
import QED.ThreeLoopE.SetEF3aCfg2
import QED.ThreeLoopE.SetEF3aCfg3
import QED.ThreeLoopE.SetEF3aCfg4
import QED.ThreeLoopE.SetEF3aCfg5
import QED.ThreeLoopE.SetEF3aCfg6
import QED.ThreeLoopE.SetEF3aCfg7
import QED.ThreeLoopE.SetEF3aCfg8
import QED.ThreeLoopE.SetEF3aOrd1
import QED.ThreeLoopE.SetEF3aOrd2
import QED.ThreeLoopE.SetEF3aOrd3
import QED.ThreeLoopE.SetEF3aOrd4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination of the subtracted density of f3a

`aSharp_dominated`: on the positive parameters the density `aSharp d` is bounded by one integrable
function for all complex `d` with `|d - 4| ≤ 1 / 50`. The majorant is a constant times
`∏ exp (-|log α e| / 400) / α e` (`aSharp_le`). The proof is in `SetEPCFamLe.lean`; this file
links `aSharp` to the integer data `aFam` and collects the kernel checks (`aOk`).
-/

public section

namespace QED.ThreeLoopE.SetEF3a

open MvPolynomial SetEGauss SetEPC MeasureTheory

/-! ### The terms in integer data -/

theorem aWt_eq : aWtA = pBW (aBlk .a).J ∧ aWtB = pBW (aBlk .b).J ∧ aWtP = pBW (aBlk .p).J ∧
    aWtQ = pBW (aBlk .q).J := by
  decide

theorem aTop_eq (X : AForest) : aTop X = pTop (aTX X) aNum := by
  obtain ⟨h1, h2, h3, h4⟩ := aWt_eq
  cases X <;> simp only [aTop, aTX, pTop, List.foldr_cons, List.foldr_nil, h1, h2, h3, h4] <;> rfl

/-- The term of `X` as a term of `SetEPCPiece.lean`. -/
@[expose] noncomputable def aPT (X : AForest) : PTerm :=
  ⟨aLineX X, aExtX X, aDm X, pTop (aTX X) aNum⟩

/-- **The terms of `aSharp`.** -/
theorem aTerm_eq (X : AForest) (d : ℂ) (α : Fin 8 → ℝ) : aTerm X d α = (aPT X).full aNu d α := by
  have hd : (∑ i, if aDm X i then pPad α i else 0) = aDamp X α := by
    cases X <;> simp [Fin.sum_univ_succ, aDm, pPad, aDamp]
  have hE : (aPT X).ex (pPad α) = aEX X α := by
    change gF (aLineX X) (aExtX X) (pPad α) / gU (aLineX X) (pPad α) +
      (∑ i, if aDm X i then pPad α i else 0) = _
    rw [hd]; rfl
  rw [PTerm.full, PTerm.val, hE, aTerm, aTop_eq, mul_assoc, mul_assoc, mul_assoc]
  rfl

theorem aTerm_val (X : AForest) (d : ℂ) (α : Fin 8 → ℝ) :
    aTerm X d α = (∏ i, (α i : ℂ) ^ (aNu i - 1)) * pfVal aFam aNum X d α := by
  rw [aTerm_eq, PTerm.full, pfVal]
  exact congrArg _ (val_pRow (pPad_last α) (aLineX X) _ _ _ d).symm

/-- The sign of a term. -/
@[expose] def aSgn : AForest → ℂ
  | .one | .ab | .pa | .qb => 1
  | .a | .b | .p | .q => -1

/-- **Every pattern is a decomposition of the subtracted density.** -/
theorem aSharp_eq_sum {l : List (PPiece AForest ABlk)} (hl : l ∈ aPats) (d : ℂ) (α : Fin 8 → ℝ) :
    aSharp d α = (∏ i, (α i : ℂ) ^ (aNu i - 1)) *
      (l.map fun p => aSgn p.1 * pfPc aFam aNum d α p).sum := by
  simp only [aSharp, aTerm_val]
  generalize ∏ i, (α i : ℂ) ^ (aNu i - 1) = q
  revert l
  simp only [aPats, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pfPc, aSgn, aFam,
      aJoin] <;> ring

/-! ### Regularity -/

theorem aUX_pos (X : AForest) {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : 0 < aUX X α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  have e : aUX X α = match X with
    | .one => (α 0 + α 3) * (α 1 + α 5) * (α 2 + α 7) + (α 0 + α 3) * (α 2 + α 7) * (α 4 + α 6) +
        (α 0 + α 3) * (α 1 + α 5) * α 6 + (α 1 + α 5) * (α 2 + α 7) * α 4 +
        ((α 0 + α 3) + (α 1 + α 5) + (α 2 + α 7)) * α 4 * α 6
    | .a => ((α 0 + α 3) * (α 1 + α 5) + α 4 * (α 0 + α 3 + α 1 + α 5)) * (α 2 + α 6 + α 7)
    | .b => ((α 2 + α 7) * (α 1 + α 5) + α 6 * (α 2 + α 7 + α 1 + α 5)) * (α 0 + α 3 + α 4)
    | .p => (α 0 + α 3) * ((α 1 + α 4 + α 5) * (α 2 + α 6 + α 7) + α 6 * (α 2 + α 7))
    | .q => (α 2 + α 7) * ((α 1 + α 5 + α 6) * (α 0 + α 3 + α 4) + α 4 * (α 0 + α 3))
    | .ab => (α 0 + α 3 + α 4) * (α 1 + α 5) * (α 2 + α 6 + α 7)
    | .pa => (α 0 + α 3) * (α 1 + α 4 + α 5) * (α 2 + α 6 + α 7)
    | .qb => (α 2 + α 7) * (α 1 + α 5 + α 6) * (α 0 + α 3 + α 4) := by
    cases X <;> simp [aUX, gU, gMat, aLineX, aLine, aPad, Matrix.det_fin_three,
      Fin.sum_univ_succ] <;> ring
  rw [e]; cases X <;> positivity

theorem measurable_aTerm (X : AForest) (d : ℂ) : Measurable (aTerm X d) := by
  rw [funext (aTerm_eq X d)]; exact (aPT X).measurable_full aNu d

/-- **The subtracted density is measurable in the parameters.** -/
theorem measurable_aSharp (d : ℂ) : Measurable (aSharp d) := by
  have := fun X => measurable_aTerm X d
  unfold aSharp; fun_prop

theorem continuous_aTerm (X : AForest) {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    Continuous fun d => aTerm X d α := by
  simp only [aTerm_eq]; exact (aPT X).continuous_full aNu (aUX_pos X h).ne'

/-- **The subtracted density is continuous in the dimension at positive parameters.** -/
theorem continuous_aSharp {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    Continuous fun d => aSharp d α := by
  have := fun X => continuous_aTerm X h
  unfold aSharp; fun_prop

/-- **The subtracted density is real in dimension four.** -/
theorem aSharp_four_im {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : (aSharp 4 α).im = 0 := by
  have t : ∀ X, aTerm X 4 α ∈ Complex.ofRealHom.range := fun X => by
    rw [aTerm_eq]; exact (aPT X).full_four aNu (aUX_pos X h)
  obtain ⟨x, hx⟩ : aSharp 4 α ∈ Complex.ofRealHom.range :=
    add_mem (add_mem (add_mem (sub_mem (sub_mem (sub_mem (sub_mem (t .one) (t .a)) (t .b))
      (t .p)) (t .q)) (t .ab)) (t .pa)) (t .qb)
  rw [← hx]; exact Complex.ofReal_im x

/-! ### The checks -/

/-- Every configuration of the table passes the check. -/
theorem aTab_ok (X : AForest) (Y : Option ABlk) : (aTab X Y).all (pfCfg aFam X Y) = true := by
  rcases X with _ | _ | _ | _ | _ | _ | _ | _ <;> rcases Y with _ | _ | _ | _ | _ <;>
    simp only [aTab, List.all_append, List.all_nil, Bool.and_self,
      aT0_ok, aT1_ok, aT2_ok, aT3_ok, aT4_ok, aT5_ok, aT6_ok, aT7_ok, aT8_ok, aT9_ok, aT10_ok,
      aT11_ok, aT12_ok, aT13_ok, aT14_ok, aT15_ok, aT16_ok, aT17_ok, aT18_ok, aT19_ok,
      aT20_ok, aT21_ok, aT22_ok, aT23_ok, aT24_ok, aT25_ok, aT26_ok, aT27_ok, aT28_ok,
      aT29_ok, aT30_ok, aT31_ok, aT32_ok, aT33_ok, aT34_ok, aT35_ok]

/-- **All checks of f3a.** -/
theorem aOk : PfOk aFam aNum aTab aPats aCls where
  ν_pos := by decide
  facts := aNum_facts
  cDeg := aNum_cDeg
  tops x y := by
    cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr (List.Perm.refl _) |
      exact Or.inr (List.Perm.swap _ _ _)
  cfg := aTab_ok
  ne := by decide
  cov := by decide
  run := by
    have : aCls.sections = [[0, 1, 2, 4, 6], [3, 1, 2, 4, 6], [0, 5, 2, 4, 6],
        [3, 5, 2, 4, 6], [0, 1, 7, 4, 6], [3, 1, 7, 4, 6], [0, 5, 7, 4, 6], [3, 5, 7, 4, 6]] := by
      decide
    rw [this]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨_, aRun012⟩, ⟨_, aRun312⟩, ⟨_, aRun052⟩, ⟨_, aRun352⟩, ⟨_, aRun017⟩,
      ⟨_, aRun317⟩, ⟨_, aRun057⟩, ⟨_, aRun357⟩⟩

/-! ### Domination -/

/-- **The pointwise bound of the subtracted density**, uniform in the dimension. -/
theorem aSharp_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin 8 → ℝ) (d : ℂ), (∀ e, 0 < α e) →
    ‖d - 4‖ ≤ 1 / 50 → ‖aSharp d α‖ ≤ C * pMaj (1 / 400) α :=
  aOk.sum_le (σ := aSgn) (fun X => by cases X <;> simp [aSgn]) fun _ hl => aSharp_eq_sum hl

/-- **Domination of the subtracted density of f3a with sharp damping.** One integrable function on
the positive parameters bounds `aSharp d` for all complex `d` with `|d - 4| ≤ 1 / 50`. -/
theorem aSharp_dominated : SetESep.SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i}
    (Metric.closedBall 4 (1 / 50)) aSharp := sepDom_of_le aSharp_le

/-- The subtracted density of f3a is integrable for `|d - 4| ≤ 1 / 50`. -/
theorem integrableOn_aSharp {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    IntegrableOn (aSharp d) {α : Fin 8 → ℝ | ∀ i, 0 < α i} :=
  integrableOn_of_sepDom aSharp_dominated measurable_aSharp hd

/-- **The integral of the subtracted density is continuous in the dimension** near `4`. -/
theorem continuousOn_integral_aSharp : ContinuousOn
    (fun d => ∫ α in {α : Fin 8 → ℝ | ∀ i, 0 < α i}, aSharp d α)
    (Metric.closedBall 4 (1 / 50)) :=
  continuousOn_integral_of_sepDom aSharp_dominated measurable_aSharp continuous_aSharp

end QED.ThreeLoopE.SetEF3a
