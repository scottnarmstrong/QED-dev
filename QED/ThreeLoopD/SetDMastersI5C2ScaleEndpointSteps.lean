/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleEdges
public import QED.ThreeLoopD.SetDMastersI5C2MPLBoundary

/-!
# Radial deletion steps for convergent outer endpoint words

The edge expansion factors the endpoint derivative into radial
logarithmic derivatives and shorter convergent outer words.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Pole

/-- A signed radial letter multiplying a shorter outer endpoint word. -/
abbrev ScaleStep := ℤ × I5C2ScaleLetter × List I5C2Pole

/-- Expand a signed edge multiplying an outer word. -/
@[expose] def attachScaleEdge (sign : ℤ) (a b : I5C2Pole) (w : List I5C2Pole) :
    List ScaleStep :=
  (scaleEdgeTerms a b).map (fun p => (sign * p.2, p.1, w))

/-- The deletion terms in the interior, prior to the endpoint correction. -/
@[expose] def scaleInteriorSteps : List I5C2Pole → List ScaleStep
  | [] => []
  | [a] => attachScaleEdge (-1) a .zero []
  | a :: b :: w =>
    attachScaleEdge 1 a b (a :: w) ++ attachScaleEdge (-1) a b (b :: w) ++
      (scaleInteriorSteps (b :: w)).map (fun p => (p.1, p.2.1, a :: p.2.2))

/-- The deletion terms at the upper endpoint, omitting the canceled divergent suffix. -/
@[expose] def scaleEndpointSteps : List I5C2Pole → List ScaleStep
  | [] => []
  | [a] => attachScaleEdge 1 a .one [] ++ attachScaleEdge (-1) a .zero []
  | a :: b :: w =>
    (if b = .one then [] else
      attachScaleEdge 1 a .one (b :: w) ++ attachScaleEdge (-1) a b (b :: w)) ++
      attachScaleEdge 1 a b (a :: w) ++
      (scaleInteriorSteps (b :: w)).map (fun p => (p.1, p.2.1, a :: p.2.2))

/-- Specialize a sum of radial deletion steps. -/
@[expose] noncomputable def evalScaleSteps (s : ℝ) (L : List ScaleStep)
    (F : List I5C2Pole → ℂ) : ℂ :=
  (L.map fun p => (p.1 : ℂ) * p.2.1.kernel s * F p.2.2).sum

private theorem evalScaleSteps_append (s : ℝ) (L M : List ScaleStep)
    (F : List I5C2Pole → ℂ) :
    evalScaleSteps s (L ++ M) F = evalScaleSteps s L F + evalScaleSteps s M F := by
  simp only [evalScaleSteps, List.map_append, List.sum_append]

private theorem evalScaleSteps_consWord (s : ℝ) (L : List ScaleStep) (a : I5C2Pole)
    (F : List I5C2Pole → ℂ) :
    evalScaleSteps s (L.map (fun p => (p.1, p.2.1, a :: p.2.2))) F =
      evalScaleSteps s L (fun w => F (a :: w)) := by
  simp only [evalScaleSteps, List.map_map, Function.comp_def]

private theorem eval_attachScaleEdge {s : ℝ} (hs : s ∈ Ioo 0 1) (n : ℤ)
    (a b : I5C2Pole) (w : List I5C2Pole) (F : List I5C2Pole → ℂ) :
    evalScaleSteps s (attachScaleEdge n a b w) F = (n : ℂ) * edge s a b * F w := by
  simp only [attachScaleEdge, evalScaleSteps, edge_eq_scaleKernelSum hs,
    scaleKernelSum, List.map_map, Function.comp_def, Int.cast_mul]
  generalize scaleEdgeTerms a b = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem eval_scaleInteriorSteps {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) (F : List I5C2Pole → ℂ) :
    evalScaleSteps s (scaleInteriorSteps w) F =
      ((edgeDeletions s w).map fun p => p.1 * F p.2).sum := by
  match w with
  | [] => rfl
  | [a] =>
    rw [scaleInteriorSteps, eval_attachScaleEdge hs]
    simp [edgeDeletions]
  | a :: b :: w =>
    simp only [scaleInteriorSteps, edgeDeletions, evalScaleSteps_append,
      eval_attachScaleEdge hs, evalScaleSteps_consWord, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, eval_scaleInteriorSteps hs (b :: w)]
    norm_num
    ring

private theorem scale_boundary_at_one (s : ℝ) (a : I5C2Pole) :
    boundary s a 1 = edge s a .one := by
  simp only [boundary, kernel, edge, show speed s .one = 0 from rfl,
    show position s .one = 1 from rfl, Complex.ofReal_one, sub_zero, div_eq_mul_inv]
  rw [show position s a - 1 = -(1 - position s a) by ring, inv_neg, neg_mul, mul_neg]

theorem iteratedOneDerivative_eq_scaleEndpointSteps {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) (hw : ∀ u, w ≠ .one :: u) :
    iteratedOneDerivative s w = evalScaleSteps s (scaleEndpointSteps w)
      (fun u => iterated s u 1) := by
  match w with
  | [] => rfl
  | [a] =>
    have ha : a ≠ .one := fun h => hw [] (by rw [h])
    rw [iteratedOneDerivative_singleton hs ha, scale_boundary_at_one, scaleEndpointSteps,
      evalScaleSteps_append, eval_attachScaleEdge hs, eval_attachScaleEdge hs, iterated_nil]
    norm_num
    ring
  | a :: b :: w =>
    have ha : a ≠ .one := fun h => hw (b :: w) (by rw [h])
    rw [iteratedOneDerivative_cons_cons hs ha, scale_boundary_at_one]
    simp only [scaleEndpointSteps, evalScaleSteps_append, eval_attachScaleEdge hs,
      evalScaleSteps_consWord, eval_scaleInteriorSteps hs (b :: w), evalDeletions,
      List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    by_cases hb : b = .one
    · subst b
      simp only [sub_self, zero_mul, zero_add, ite_true]
      norm_num [evalScaleSteps]
    · simp only [ite_eq_right hb, evalScaleSteps_append, eval_attachScaleEdge hs]
      norm_num
      ring

private theorem scaleStep_mem_attach {n : ℤ} {a b : I5C2Pole} {w : List I5C2Pole}
    {p : ScaleStep} (hp : p ∈ attachScaleEdge n a b w) : p.2.2 = w := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  rfl

private theorem scaleInteriorSteps_length {w : List I5C2Pole} {p : ScaleStep}
    (hp : p ∈ scaleInteriorSteps w) : p.2.2.length + 1 = w.length := by
  match w with
  | [] => simp [scaleInteriorSteps] at hp
  | [a] =>
    rw [scaleInteriorSteps] at hp
    simp [scaleStep_mem_attach hp]
  | a :: b :: w =>
    simp only [scaleInteriorSteps, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨q, hq, rfl⟩
    · simp [scaleStep_mem_attach hp]
    · simp [scaleStep_mem_attach hp]
    · have h := scaleInteriorSteps_length hq
      simp only [List.length_cons] at h ⊢
      omega

theorem scaleEndpointSteps_length {w : List I5C2Pole} {p : ScaleStep}
    (hp : p ∈ scaleEndpointSteps w) : p.2.2.length + 1 = w.length := by
  match w with
  | [] => simp [scaleEndpointSteps] at hp
  | [a] =>
    simp only [scaleEndpointSteps, List.mem_append] at hp
    rcases hp with hp | hp <;> simp [scaleStep_mem_attach hp]
  | a :: b :: w =>
    simp only [scaleEndpointSteps, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨q, hq, rfl⟩
    · split at hp
      · simp at hp
      · rcases List.mem_append.mp hp with hp | hp <;> simp [scaleStep_mem_attach hp]
    · simp [scaleStep_mem_attach hp]
    · have h := scaleInteriorSteps_length hq
      simp only [List.length_cons] at h ⊢
      omega

theorem scaleEndpointSteps_convergent {w : List I5C2Pole} {p : ScaleStep}
    (hw : ∀ u, w ≠ .one :: u) (hp : p ∈ scaleEndpointSteps w) (u : List I5C2Pole) :
    p.2.2 ≠ .one :: u := by
  match w with
  | [] => simp [scaleEndpointSteps] at hp
  | [a] =>
    simp only [scaleEndpointSteps, List.mem_append] at hp
    rcases hp with hp | hp <;> simp [scaleStep_mem_attach hp]
  | a :: b :: w =>
    have ha : a ≠ .one := fun h => hw (b :: w) (by rw [h])
    simp only [scaleEndpointSteps, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨q, hq, rfl⟩
    · split at hp
      · simp at hp
      · rename_i hb
        rcases List.mem_append.mp hp with hp | hp <;> simp [scaleStep_mem_attach hp, hb]
    · simp [scaleStep_mem_attach hp, ha]
    · simp [ha]

end QED.ThreeLoopD.I5C2Pole
