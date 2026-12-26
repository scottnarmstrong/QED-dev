/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenInterval
public import Mathlib.Data.ZMod.Basic

/-!
# Every full minor of interval columns with unit rows is zero or a unit
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
namespace Intervals
variable {J : Type} [Fintype J] [DecidableEq J]

variable (l u : J → Fin (n+1))
open Matrix

theorem minor_unit (hu : ∀ c, l c ≤ u c) (σ : J → Label n J)
    (A : Matrix J J ℤ) (hA : ∀ i c, A i c = rows l u (σ i) c) (h : A.det ≠ 0) :
    IsUnit A.det := by
  have hinj : Function.Injective σ := by
    intro i j he
    by_contra hij
    exact h (det_zero_of_row_eq hij (funext fun c => by rw [hA,he,hA]))
  have hB (j : J) : ∃ z : J → ℤ, ∀ c, ∑ i, z i * A i c = (1 : Matrix J J ℤ) j c := by
    let w := fun k : Label n J => ∑ i, if σ i = k then A.adjugate j i else 0
    let x := (1 : Matrix J J ℤ) j
    have he (c : J) : ∑ k, w k * rows l u k c = A.det * x c := by
      calc
        _ = ∑ i, A.adjugate j i * A i c := by
          simp only [w,Finset.sum_mul,ite_mul,zero_mul,hA]
          rw [Finset.sum_comm]
          simp
        _ = _ := by rw [← Matrix.mul_apply,Matrix.adjugate_mul]; rfl
    obtain ⟨hzero,hval⟩ := lift l u hu w h x he
    refine ⟨fun i => rounded l u w A.det x (σ i), fun c => ?_⟩
    refine Eq.trans (Fintype.sum_of_injective σ hinj _ _ ?_ ?_) (hval c)
    · intro k hk
      have hw : w k = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => hk ⟨i,e⟩)
      rw [hzero k hw,zero_mul]
    · exact fun i => by rw [hA]
  choose z hz using hB
  let B : Matrix J J ℤ := Matrix.of z
  have he : B * A = 1 := Matrix.ext fun i c => hz i c
  have hd : B.det * A.det = 1 := by rw [← Matrix.det_mul,he,Matrix.det_one]
  exact ⟨⟨_,B.det,(mul_comm ..).trans hd,hd⟩,rfl⟩

theorem parity (hu : ∀ c, l c ≤ u c) (σ : J → Label n J) (A B : Matrix J J ℤ)
    (hA : ∀ i c, A i c = rows l u (σ i) c)
    (hpar : ∀ i c, (A i c : ZMod 2) = (B i c : ZMod 2)) :
    A.det ^ 2 ≤ B.det ^ 2 := by
  by_cases ha : A.det = 0
  · simpa [ha] using sq_nonneg B.det
  have hunit := minor_unit l u hu σ A hA ha
  have he : (Int.castRingHom (ZMod 2)).mapMatrix A = (Int.castRingHom (ZMod 2)).mapMatrix B :=
    Matrix.ext hpar
  have hh := hunit.map (Int.castRingHom (ZMod 2))
  rw [RingHom.map_det,he,← RingHom.map_det] at hh
  have hb : B.det ≠ 0 := fun h => by rw [h,map_zero] at hh; exact not_isUnit_zero hh
  rcases Int.isUnit_iff.mp hunit with e|e <;> rw [e] <;>
    rcases lt_or_gt_of_ne hb with hn|hn <;> nlinarith

theorem cast_det (A : Matrix J J ℤ) (B : Matrix J J ℝ) (h : ∀ i c, B i c = A i c) :
    B.det = (A.det:ℝ) := by
  have he : B = (Int.castRingHom ℝ).mapMatrix A := Matrix.ext h
  rw [he,← RingHom.map_det]
  rfl

end Intervals

end
end QED.OpenCatalogue.Routing
end
