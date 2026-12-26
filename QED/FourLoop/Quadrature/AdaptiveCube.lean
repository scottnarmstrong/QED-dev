/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerLinear

/-!
# Divide an arbitrary cube along a chosen coordinate
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
namespace Adaptive
open Matrix
variable (i : Fin n) (b : Bool) (x : Point n)

def piece : Point n := fun j => if j = i then (x j + if b then 1 else 0)/2 else x j
def side := piece i b '' cube n

theorem piece_apply (j : Fin n) :
    piece i b x j = if j = i then (x j + if b then 1 else 0)/2 else x j := rfl

theorem piece_continuous : Continuous (piece i b) := by
  refine continuous_pi fun j => ?_
  simp only [piece]
  split_ifs <;> fun_prop

theorem piece_inj : Function.Injective (piece i b) := by
  intro x y h
  funext j
  have hj := congrFun h j
  simp only [piece] at hj
  split_ifs at hj <;> linarith

theorem piece_maps {x : Point n} (hx : x ∈ cube n) : piece i b x ∈ cube n := by
  have hl (j) : 0 ≤ x j := hx.1 j
  have hu (j) : x j ≤ 1 := hx.2 j
  constructor <;> intro j <;> simp only [piece,Pi.zero_apply,Pi.one_apply] <;>
    split_ifs <;> linarith [hl j,hu j]

theorem shape_side :
    x ∈ side i b ↔ x ∈ cube n ∧ (if b then 1/2 ≤ x i else x i ≤ 1/2) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨piece_maps _ _ hy,?_⟩
    have hl : 0 ≤ y i := hy.1 i
    have hu : y i ≤ 1 := hy.2 i
    simp only [piece,↓reduceIte]
    split <;> linarith
  · rintro ⟨hx,hi⟩
    refine ⟨fun j => if j = i then 2 * x i - (if b then 1 else 0) else x j,?_,?_⟩
    · have hl : 0 ≤ x i := hx.1 i
      have hu : x i ≤ 1 := hx.2 i
      constructor
      · intro j
        change 0 ≤ if j = i then _ else _
        split_ifs with he hb
        · simp [hb] at hi; linarith
        · simp [hb] at hi; linarith
        · exact hx.1 j
      · intro j
        change (if j = i then _ else _) ≤ 1
        split_ifs with he hb
        · simp [hb] at hi; linarith
        · simp [hb] at hi; linarith
        · exact hx.2 j
    · funext j
      by_cases hj : j = i
      · subst j; simp [piece]
      · simp [piece,hj]

theorem cover : side i false ∪ side i true = cube n := by
  ext x
  simp only [Set.mem_union,shape_side,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨fun h => h.elim And.left And.left,fun h => (le_total (x i) (1/2)).imp
    (And.intro h) (And.intro h)⟩

theorem split_null : AEDisjoint volume (side i false) (side i true) := by
  have hn : volume (Function.eval i ⁻¹' {(1/2:ℝ)} : Set (Point n)) = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℝ)) (measure_singleton _)
  refine measure_mono_null (fun x hx => ?_) hn
  have ha := (shape_side _ _ _).1 hx.1
  have hb := (shape_side _ _ _).1 hx.2
  exact le_antisymm ha.2 hb.2

theorem compact : IsCompact (cube n) := isCompact_Icc
theorem compact_side : IsCompact (side i b) := compact.image (piece_continuous _ _)

end Adaptive

end
end QFT.PowerSimplex
end
