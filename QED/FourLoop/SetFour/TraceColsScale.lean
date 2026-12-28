/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShareData

/-!
# A run is linear in its start

* `lineC_scale`, `runC_scale`: a factor of the four families stays a factor after a line and after
  a list of steps; `startC_scale`: a factor of the start is a factor of the coefficients.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceModel

variable {C : Type*} [CommRing C]

/-- The four families, times `c`. -/
noncomputable def Quad.scale (c : C) (s : Quad C) : Quad C :=
  ⟨c • s.s0, c • s.s1, c • s.s2, c • s.s3⟩

theorem smul_sub_cols (c : C) (X Y : Cols C) : c • (X - Y) = c • X - c • Y := by
  ext r b
  simp [mul_sub]

theorem map_smul_sub (f : Cols C →ₗ[C] Cols C) (c : C) (X Y : Cols C) :
    f (c • X - c • Y) = c • f (X - Y) := by
  rw [← smul_sub_cols, map_smul]

theorem map_scale (h : ℕ → Cols C →ₗ[C] Cols C) (c : C) (s : Quad C) :
    (s.scale c).map h = (s.map h).scale c := by
  simp only [Quad.map, Quad.scale, map_smul]

theorem lineC_scale (D : Data C) (e : ℕ → ℕ → C) (i g : ℕ) (c : C) (s : Quad C) :
    D.lineC e i g (s.scale c) = (D.lineC e i g s).scale c := by
  rw [Data.lineC, Data.lineC]
  by_cases hg : g = 0
  · simp only [ite_eq_left hg, Quad.scale, map_smul, map_smul_sub, smul_add,
      smul_sub_cols, smul_comm c, smul_zero]
  · simp only [ite_eq_right hg, Quad.scale, map_smul, map_smul_sub, smul_add,
      smul_sub_cols, smul_comm c]

/-- **A run is linear in its start.** -/
theorem runC_scale (D : Data C) (e : ℕ → ℕ → C) (l : TraceKernel.Steps) (c : C) (s : Quad C) :
    D.runC e l (s.scale c) = (D.runC e l s).scale c := by
  induction l generalizing s with
  | done => rfl
  | line i t ih => exact (congrArg _ (lineC_scale D e i _ c s)).trans (ih _)
  | prop i t ih => exact (congrArg _ (map_scale _ c s)).trans (ih _)
  | site q t ih => exact (congrArg _ (map_scale _ c s)).trans (ih _)
  | photon t ih => exact (congrArg _ (map_scale _ c s)).trans (ih _)
  | flip t ih => exact (congrArg _ (map_scale _ c s)).trans (ih _)
  | square i t ih => exact (congrArg _ (map_scale _ c s)).trans (ih _)

theorem startC_scale (S : Finset (Fin 27)) (r : Fin 27 → ℕ) (c' : Fin 27 → C) (u : C) :
    (startC S r c').scale u = startC S r fun w => u * c' w := by
  simp only [Quad.scale, startC, smul_zero, smul_sum, Finsupp.smul_single, smul_eq_mul,
    mul_left_comm u]

end QED.FourLoop.TraceModel

end
