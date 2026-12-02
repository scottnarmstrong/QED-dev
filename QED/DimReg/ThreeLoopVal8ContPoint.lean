/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinTransfer

/-!
# Pointwise comparison of sector continuations

For a fixed subtraction order, each sector integral depends pointwise
only on the exponents and the dimension. This allows comparison of a
convergence contour and a varying physical dimension at their common value.
-/

public section

open Complex

namespace QED.DimReg

variable {N : ℕ}

private theorem cubeCont_congr_value {D D' : List (Fin N) → ℂ → (Fin N → ℝ) → ℂ}
    {s s' : ℂ → Fin N → ℂ} {z : ℂ} (hD : ∀ w, D w z = D' w z) (hs : s z = s' z) :
    ∀ L w E, cubeCont D s L w E z = cubeCont D' s' L w E z
  | [], w, E => by
    rw [cubeCont, cubeCont, hD w]
    congr 1
    funext j
    simp only [contExp, hs]
  | i :: L, w, E => by
    simp only [cubeCont, cubeCont_congr_value hD hs L, hs]

/-- At the same exponents and dimension, two parametrizations give the same value. -/
theorem LPSectorData.lpCont_congr_value (S : LPSectorData N) (K : ℕ)
    {ν ν' : ℂ → Fin N → ℂ} {d d' : ℂ → ℂ} {z z' : ℂ}
    (hν : ν z = ν' z') (hd : d z = d' z') :
    S.lpCont K ν d z = S.lpCont K ν' d' z' := by
  unfold LPSectorData.lpCont
  refine Finset.sum_congr rfl fun T _ => congrArg List.sum ?_
  refine List.map_congr_left fun ps _ => ?_
  unfold LPSectorData.leafCont cubeMellinCont
  have H (D : List (Fin N) → ℂ → (Fin N → ℝ) → ℂ) (s : ℂ → Fin N → ℂ) :
      ∀ L w E, cubeCont D s L w E z' =
        cubeCont (fun w _ => D w z') (fun _ => s z') L w E z :=
    fun L w E => by
      induction L generalizing w E with
      | nil => rfl
      | cons i L ih => simp only [cubeCont, ih]
  rw [H]
  refine cubeCont_congr_value (fun w => ?_) ?_ _ _ _
  · funext y
    calc
      _ = powFamily (S.leafMv T ps) id w (d z / 2) y :=
        LineCont.powFamily_comp_param _ (fun l => d l / 2) _ _ _
      _ = powFamily (S.leafMv T ps) id w (d' z' / 2) y := by rw [hd]
      _ = _ := (LineCont.powFamily_comp_param _ (fun l => d' l / 2) _ _ _).symm
  · funext i
    simp only [LPSectorData.leafS, hν, hd]

end QED.DimReg
