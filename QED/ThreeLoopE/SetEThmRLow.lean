/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRSound
public import QED.ThreeLoopE.SetEThmRFastCone
public import QED.ThreeLoopE.SetEThmRFastTree

/-!
# Theorem R with the fast checks of the tree and of the cones

`Fast.dominated` is Theorem R for a density whose tree and cones pass the fast checks. Every ray
passes (V) at order `0`, or at the orders `-1` and `0` with a certificate. `dens_atoms`: atoms that
no term uses do not change the density.
-/

public section

namespace QED.ThreeLoopE.ThmR

/-- The fast checks of the cones, with their tables. -/
@[expose] noncomputable def Fast.conesF (S : Data) (R : List Ray) (Gs : List (List (List ℕ)))
    (exs : List (ℕ × ℕ)) (C : List (List ℕ × ℕ)) : Bool :=
  Fast.sideC S R Gs exs && C.all fun c => Fast.coneP R.length S.P.length
    (Fast.Tab.of (R.map fun r => Fast.pkN r.ms))
    (Fast.Tab.of (Gs.map fun G => Fast.msk R fun r => G.all (S.grpOK [r]))) (Fast.exT R exs) c

/-- The fast check of the tree, with its tables. -/
@[expose] noncomputable def Fast.coverF (n : ℕ) (vs : List (List ℤ)) (cs : List (List ℕ))
    (T : Tree) : Bool :=
  Fast.sideF n vs (Fast.idP n 0) && Fast.treeF n (Fast.Tab.of (vs.map (Fast.pk (2 ^ 256))))
    (Fast.Tab.of (cs.map Fast.orS)) (Fast.idP n 0) T []

/-- **Theorem R with the fast checks.** -/
theorem Fast.dominated {n : ℕ} {S : Data} {R : List Ray} {Gs : List (List (List ℕ))}
    {exs : List (ℕ × ℕ)} {C : List (List ℕ × ℕ)} {T : Tree} {p q a b : ℕ}
    (hw : S.wfOK n = true) (hF : R.all S.rayF = true)
    (hV : ∀ r ∈ R, S.rayV r = true ∨ ∃ f, S.rayV1 r f = true) (hq : 0 < q) (hb : 0 < b)
    (hM : R.all (S.margOK p q a b) = true)
    (hl : (R.all fun r => decide (r.v.length ≤ n)) = true)
    (hC : Fast.conesF S R Gs exs C = true)
    (hT : Fast.coverF n (R.map Ray.v) (C.map Prod.fst) T = true) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α := by
  simp only [Fast.conesF, Fast.coverF, Bool.and_eq_true] at hC hT
  refine (part (C := C.map (Fast.mkCone Gs)) (T := T) hw hF hV rfl hq hb hM hl ?_ ?_).all
  · rw [List.all_map]
    exact List.all_eq_true.2 fun c hc => Fast.coneOK_of_coneP hC.1 rfl rfl rfl rfl rfl
      (List.all_eq_true.1 hC.2 c hc)
  · rw [List.map_map, show Cone.rs ∘ Fast.mkCone Gs = Prod.fst from rfl]
    exact Fast.treeOK_of_treeF hT.1 rfl rfl rfl hT.2

/-- Atoms that no term uses do not change the density. -/
theorem dens_atoms {n : ℕ} {S : Data} (hw : S.wfOK n = true) (l : List (Poly × ℕ)) (d : ℂ)
    (α : Fin n → ℝ) : Data.dens { S with atoms := S.atoms ++ l } d α = S.dens d α := by
  obtain ⟨-, -, -, -, w5⟩ := wf_spec hw
  unfold Data.dens
  congr 2
  refine List.map_congr_left fun X hX => ?_
  unfold Data.tval
  congr 3
  refine List.map_congr_left fun m hm => ?_
  unfold Data.evA
  congr 2
  refine List.map_congr_left fun e he => ?_
  have h : Data.at { S with atoms := S.atoms ++ l } e.1 = S.at e.1 := by
    simp only [Data.at, List.getD, List.getElem?_append_left ((w5 X hX).2 m hm e he)]
  rw [h]; rfl

end QED.ThreeLoopE.ThmR
