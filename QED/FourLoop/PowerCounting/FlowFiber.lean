/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth powers of spanning line families on either contour
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section

variable {L : ℕ} {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def family (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ι → Row L) : (Fin L → E) →ₗ[ℝ] (ι → E) where
  toFun x i := reading (r i) x
  map_add' x y := by
    funext i
    simp [reading,smul_add,Finset.sum_add_distrib]
  map_smul' u x := by
    funext i
    simp [reading,Finset.smul_sum,smul_comm u]

omit [Fintype ι] in
theorem inject_real {r : ι → Row L} (h : Spans r) :
    Function.Injective (fun x : Fin L → ℝ => fun i => reading (r i) x) := by
  intro x y e
  suffices x-y = 0 from sub_eq_zero.mp this
  refine h _ fun i => ?_
  simp only [reading,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun e i)

omit [Fintype ι] in
theorem inject_four {r : ι → Row L} (h : Spans r) :
    Function.Injective (fun x : Fin L → Fin 4 → ℝ => fun i => reading (r i) x) := by
  intro x y e
  funext j u
  apply congrFun (f:=fun j => x j u) (g:=fun j => y j u) _ j
  apply inject_real h
  funext i
  simpa only [reading,Finset.sum_apply,Pi.smul_apply] using congrFun (congrFun e i) u

def product (r : ι → Row L) (x : Fin L → E) := ∏ i, nu (reading (r i) x)

theorem product_pos (r : ι → Row L) (x : Fin L → E) : 0 < product r x :=
  Finset.prod_pos fun _ _ => nu_pos _

def major (r : ι → Row L) (x : Fin L → E) := (product r x ^ 5)⁻¹

theorem major_pos (r : ι → Row L) (x : Fin L → E) : 0 < major r x :=
  inv_pos.mpr (pow_pos (product_pos r x) _)

theorem major_eq (r : ι → Row L) :
    major (E:=E) r = fun x => fifthProduct (family E r x) := by
  funext x
  rw [major,product,fifthProduct,Finset.prod_inv_distrib,Finset.prod_pow]
  rfl

theorem energy {r : ι → Row L} (h : Spans r) : Integrable (major r (E:=ℝ)) := by
  rw [major_eq]
  apply restrict_integrable _ (inject_real h)
  simpa only [nu,Real.norm_eq_abs] using
    QED.ChainProof.RepsIntBB.integrable_inv_one_add_abs_pow (k:=5) (by decide)

theorem euclidean {r : ι → Row L} (h : Spans r) : Integrable (major r (E:=Fin 4 → ℝ)) := by
  rw [major_eq]
  exact restrict_integrable (family _ _) (inject_four h) (QED.ChainProof.RepsIntBB.integrable_jb le_rfl)

end
end QED.PowerCounting
end
