/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenBounds
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent photon routing and sparse lower bounds for U

There are L photon components followed by E electron segments. B i j says
that segment i carries the momentum of chord j.
-/

@[expose] public section

open Matrix MvPolynomial QED.DimReg

namespace QED.OpenPilot

variable {L E : ℕ}

/-- The determinant update for one extra Schwinger parameter. -/
theorem rank_update {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    (v : Fin L → ℝ) (x : ℝ) :
    (A + x • vecMulVec v v).det = A.det * (1 + x * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have he : A + x • vecMulVec v v = A * (1 + vecMulVec (x • (A⁻¹ *ᵥ v)) v) := by
    rw [mul_add, mul_one, mul_vecMulVec, mulVec_smul, solve hA, smul_vecMulVec]
  rw [he,det_mul,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul]

theorem gram_mono {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    (u : Fin E → Fin L → ℝ) (w : Fin E → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset (Fin E)) :
    A.det ≤ (A + ∑ i ∈ s, w i • vecMulVec (u i) (u i)).det ∧
      (A + ∑ i ∈ s, w i • vecMulVec (u i) (u i)).PosDef := by
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (w i • _),← add_assoc]
    have h : (vecMulVec (u i) (u i)).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star (u i)
    refine ⟨ih.1.trans ?_, ih.2.add_posSemidef (h.smul (hw i))⟩
    have hpos := ih.2.posSemidef.inv.dotProduct_mulVec_nonneg (u i)
    simp only [star_trivial] at hpos
    rw [rank_update ih.2]
    exact le_mul_of_one_le_right ih.2.det_pos.le (le_add_of_nonneg_right (mul_nonneg (hw i) hpos))

abbrev Incidence (E L : ℕ) := Fin E → Fin L → Bool

def graph (B : Incidence E L) : OnShellGraph (L+E) L where
  v := Fin.addCases (fun j => Pi.single j 1) (fun i j => if B i j then 1 else 0)
  massive := Fin.addCases (fun _ => false) (fun _ => true)

theorem routing (B : Incidence E L) : OpenRouting (graph B) := by
  constructor
  · exact fun j => ⟨Fin.castAdd E j, by simp [graph]⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simp [graph]
    | right i => intro _ j; cases h : B i j <;> simp [graph,h]
  · intro i
    cases i using Fin.addCases with
    | left j => exact fun _ => ⟨j,by simp [graph]⟩
    | right i => simp [graph]

def p (E : ℕ) (j : Fin L) := Fin.castAdd E j
def e (L : ℕ) (i : Fin E) := Fin.natAdd L i
noncomputable def photonProduct (x : Fin (L+E) → ℝ) : ℝ := ∏ j : Fin L, x (p E j)
def row (B : Incidence E L) (i : Fin E) (j : Fin L) : ℝ := if B i j then 1 else 0

theorem matrix_eq (B : Incidence E L) (x : Fin (L+E) → ℝ) :
    (graph B).evalA x = diagonal (fun j : Fin L => x (p E j)) +
      ∑ i : Fin E, x (e L i) • vecMulVec (row B i) (row B i) := by
  ext j k
  rw [OnShellGraph.evalA, Fin.sum_univ_add, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · by_cases he : j = k <;> simp [graph,p,Pi.single_apply,he]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [graph,e,row,vecMulVec_apply]

theorem beta_eq (B : Incidence E L) (x : Fin (L+E) → ℝ) (j : Fin L) :
    (graph B).evalβ x j = ∑ i : Fin E, if B i j then x (e L i) else 0 := by
  rw [OnShellGraph.evalβ, Fin.sum_univ_add]
  simp [graph,e]

theorem diag_eq (B : Incidence E L) (x : Fin (L+E) → ℝ) (j : Fin L) :
    (graph B).evalA x j j = x (p E j) + (graph B).evalβ x j := by
  rw [matrix_eq, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.sum_apply, beta_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : B i j <;> simp [row,h,vecMulVec_apply]

/-- Fix a single electron row containing j before adding the rest. -/
theorem lower_U (B : Incidence E L) {x : Fin (L+E) → ℝ} (hx : x ∈ posOrthant (L+E))
    (i : Fin E) (j : Fin L) (hij : B i j = true) :
    photonProduct (L := L) (E := E) x * (1 + x (e L i) / x (p E j)) ≤ eval x (graph B).symU := by
  rw [mem_posOrthant] at hx
  let D := diagonal (fun k : Fin L => x (p E k))
  have hD : D.PosDef := PosDef.diagonal (fun k => hx (p E k))
  have hv : (vecMulVec (row B i) (row B i)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (row B i)
  have h := (gram_mono (hD.add_posSemidef (hv.smul (hx (e L i)).le)) (row B)
    (fun k => x (e L k)) (fun k => (hx _).le) (Finset.univ.erase i)).1
  rw [OnShellGraph.eval_symU,matrix_eq,← Finset.add_sum_erase _ _ (Finset.mem_univ i),← add_assoc]
  refine le_trans ?_ h
  rw [rank_update hD]
  have hd : D.det = photonProduct (L := L) (E := E) x := det_diagonal
  rw [← hd]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hD.det_pos.le
  have hh := coordinate hD (row B i) j
  have hj : row B i j = 1 := by simp [row,hij]
  rw [hj,one_pow,show D j j = x (p E j) from Matrix.diagonal_apply_eq _ _] at hh
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hh (hx _).le

end QED.OpenPilot

end
