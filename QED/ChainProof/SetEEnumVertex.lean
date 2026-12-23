/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumSum
public import QED.ChainProof.SetCLinkVertex

/-!
# The set (e) vertex as the sum of the 122 orbit values

At any flavour data `Φ` and counterterm data `D` (in particular at `noLoopRemainder D s`), the
family vertex (Gf₁) of the selection `IsOnePI ∧ IsOpenLineOnly` at graded order `7` is `(1/i)` times
the sum of the graded values (G₅) of the representatives at their gradings.

* `QED.ChainProof.SetEEnum.familyVertex_setE_eq_reps`: by vertex number.
* `QED.ChainProof.SetEEnum.familyVertex_setE_eq_classes`: written out, each class with coefficient
  `+1`: the 50 diagrams, the 54 two-loop and 12 one-loop graphs with level-`0` counterterms, the 5
  one-loop graphs with a level-`1` counterterm, and the level-`2` tree.
-/

@[expose] public section

open Complex

namespace QED.ChainProof.SetEEnum

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.Enum
open QED.ChainProof.SetCLink (repS0 repS1 repS2 repS3 repS4 gOne sum_flatMap_C)

/-- **The set (e) vertex by vertex number**, at any flavour and counterterm data: `(1/i)` times,
over the numbers of vertices `N ≤ 7`, the signed sum of the graded values of the representatives
with `N` vertices at their gradings, each with coefficient one. -/
theorem familyVertex_setE_eq_reps (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C) 7 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (7 + 1),
        ((repsE N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  ext α β
  simp only [Graded.familyVertex, Graded.selectedPart, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have hmom : ∑ i : Fin 1, (fun _ => p') i =
      ∑ i : Fin 1, (fun _ => p) i + ∑ j : Fin 1, (fun _ => p' - p) j := by
    simp
  have key := sum_setE (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => Classical.decEq _)
    (instG := fun _ => Classical.decPred _) (instC := fun _ _ => Classical.decPred _)
    (fun C g => Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ))
    (fun π hκ C g hC => QED.GradedProof.VP2.contractionValue_relabelK P Φ D π hκ hC g hmom _ _ _)
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [show (N.factorial : ℂ)⁻¹ * _ = (N.factorial : ℂ)⁻¹ * ((N.factorial : ℂ) *
      ∑ i : Fin (repsE N).length, ((fermionSign ((repsE N).get i).rep : ℤ) : ℂ) *
        Graded.contractionValue P Φ D ((repsE N).get i).rep ((repsE N).get i).grad
          (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β)
          (fun _ => μ)) from congrArg _ (by convert key), ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (repsE N) fun R => ((fermionSign R.rep : ℤ) : ℂ) *
    Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ)

/-- **The set (e) vertex is the sum of the 122 orbit values, each with coefficient one**, at any
flavour data `Φ` and counterterm data `D`: for all momenta `p'`, `p` (incoming photon momentum
`p' - p`). `V` is the graded value (G₅) of a representative at its grading: level `0` except the
five graphs `repS0`, …, `repS4` (level `1`, the same terms as in
`SetCLink.familyVertex_setC_eq_classes`) and the tree (level `2`). -/
theorem familyVertex_setE_eq_classes (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C) 7 p' p μ =
      Matrix.of fun α β =>
        let V := fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
            (g : Graded.Grading κ) =>
          Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
            (fun _ => α) (fun _ => β) (fun _ => μ)
        (1 / I) * (∑ f : Fin 10, ∑ j : Fin 5, V (seDiag f j) 0 +
          (∑ s : Fin 2, ∑ j : Fin 3, ∑ l : Fin 4, V (seTwoF s j l) 0 +
            ∑ s : Fin 2, ∑ j : Fin 3, ∑ v : Fin 5, V (seTwoG s j v) 0) +
          (∑ m : Fin 3, V (seOneFF m) 0 + ∑ v : Fin 3, ∑ l : Fin 2, V (seOneGF v l) 0 +
            ∑ v : Fin 3, V (seOneGG v) 0) +
          (V repS0 (gOne _) + V repS1 (gOne _) + V repS2 (gOne _) + V repS3 (gOne _) +
            V repS4 (gOne _)) +
          V seTree (seLevelTwo _)) := by
  rw [familyVertex_setE_eq_reps]
  ext α β
  simp only [Matrix.of_apply]
  congr 1
  have hs : ∀ N, ((repsE N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
      Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => α) (fun _ => β) (fun _ => μ)) =
      (repsE N).map fun R => Graded.contractionValue P Φ D R.rep R.grad (fun _ => p')
        (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ) := fun N =>
    List.map_congr_left fun R hR => by rw [(repsE_props R hR).2.2.2, Int.cast_one, one_mul]
  simp only [hs, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [repsE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append,
    List.sum_append, List.map_map, List.map_flatMap, sum_flatMap_C, Function.comp_def,
    ← Fin.sum_univ_def]
  ring

end QED.ChainProof.SetEEnum

end
