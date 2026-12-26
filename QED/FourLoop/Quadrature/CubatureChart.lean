/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightExplicit
public import QED.FourLoop.Quadrature.AdaptiveBisect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive orthant as a projective chart for the full simplex
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def orthant (n : ℕ) := {x : Point n | ∀ i, 0 < x i}

def aug (x : Point n) : Weights n := Fin.snoc x 1

theorem aug_first (x : Point n) (i : Fin n) : aug x i.castSucc = x i := by simp [aug]
theorem aug_last (x : Point n) : aug x (Fin.last n) = 1 := by simp [aug]

theorem aug_pos (hx : x ∈ orthant n) : Pos (aug x) := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [aug_last]; exact one_pos
  | cast i => rw [aug_first];exact hx i

theorem orthant_open : IsOpen (orthant n) := by
  simp only [orthant,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

def scaleP (x : Point n) := mass (aug x)
def chart (x : Point n) := point (aug x)
def ratio (x : Point n) := fun i => x i / simplexPoint x (Fin.last n)

theorem expand (x : Point n) : scaleP x = ∑ i, x i + 1 := by
  simp only [scaleP,mass,Fin.sum_univ_castSucc,aug_first,aug_last]

theorem positive (hx : x ∈ orthant n) : 0 < scaleP x := (aug_pos hx).total
theorem simplex (hx : x ∈ orthant n) : chart x ∈ inside n := (aug_pos hx).inside
theorem chart_apply (x : Point n) (i : Fin n) : chart x i = x i / scaleP x := by
  rw [chart,point,aug_first,scaleP]
theorem chart_ratio (hx : x ∈ inside n) : chart (ratio x) = x := by
  have hl := hx (Fin.last n)
  have hs : scaleP (ratio x) = 1 / simplexPoint x (Fin.last n) := by
    simp only [expand,ratio,← Finset.sum_div]
    field_simp
    rw [simplexPoint_last]; ring
  funext i
  rw [chart_apply,hs,ratio]
  field_simp

theorem ratio_chart (hx : x ∈ orthant n) : ratio (chart x) = x := by
  have hs := positive hx
  funext i
  rw [ratio,chart_apply,chart,(aug_pos hx).coord,aug_last,← scaleP]
  field_simp

theorem range_chart : chart '' orthant n = inside n := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ hx => simplex hx) (fun x hx => ?_)
  exact ⟨ratio x,fun i => div_pos ((shape x).mp hx |>.1 i) (hx _),chart_ratio hx⟩

theorem one_to_one : Set.InjOn chart (orthant n) := fun _ hx _ hy h =>
  (ratio_chart hx).symm.trans ((congrArg ratio h).trans (ratio_chart hy))

end
end QFT.Cubature
end
