/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopSector7
public import QED.DimReg.ThreeLoopFace8MellinPolyBoundary

/-!
# Sector decompositions of the two four-line banana polynomials

The parameter lists are `[5,6,1,4]` for the on-shell graph and
`[3,4,6,7]` for the equal-mass vacuum. The leaves certify a common
convergence direction and the subtraction order for the physical strip.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.ThreeLoop

/-- Coordinates of the four-line sectors in the set (d) family. -/
def bananaCoordinates (vac : Bool) : Fin 4 → Fin 9 :=
  if vac then ![3,4,6,7] else ![5,6,1,4]

/-- The embedding for the two four-line graphs. -/
def bananaEmb (vac : Bool) : Fin 4 ↪ Fin 9 :=
  ⟨bananaCoordinates vac, by cases vac <;> decide +kernel⟩

/-- The restricted polynomial list with projected exponents. -/
def bananaRestrict (vac : Bool) (P : NPoly) : NPoly :=
  (P.filter fun t => (List.finRange 9).all fun j =>
    decide (j ∈ Finset.univ.map (bananaEmb vac) ∨ t.1.getD j.val 0 = 0)).map fun t =>
      ((List.finRange 4).map fun i => t.1.getD (bananaEmb vac i).val 0, t.2)

/-- The four-line Lee–Pomeransky polynomial. -/
def bananaPoly (vac : Bool) : NPoly := bananaRestrict vac lpPolyLit

/-- The partial degrees in the four parameters. -/
def bananaDegrees (vac : Bool) : List ℕ := if vac then [2,2,2,2] else [2,2,1,2]

/-- Decode a preorder tree with four-bit node indices and the leaf code 16. -/
def bananaDecode : ℕ → List ℕ → Option (SplitTree 4 × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: cs =>
    if c = 16 then some (.leaf, cs) else
      match bananaDecode n cs with
      | none => none
      | some (l, cs') =>
        match bananaDecode n cs' with
        | none => none
        | some (r, cs'') =>
          some (.node ⟨c / 4 % 4, Nat.mod_lt _ (by decide)⟩
            ⟨c % 4, Nat.mod_lt _ (by decide)⟩ l r, cs'')

def bananaTreesOnShell : List (List ℕ) := [
  [1, 11, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16, 16, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16,
   16, 11, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16, 16, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16,
   16],
  [6, 7, 16, 11, 16, 16, 7, 16, 11, 16, 16],
  [2, 3, 16, 11, 16, 16, 3, 16, 11, 16, 16],
  [1, 11, 16, 16, 11, 16, 16],
  [1, 3, 16, 7, 16, 16, 3, 16, 7, 16, 16],
  [7, 16, 16],
  [3, 16, 16],
  [1, 16, 16],
  [1, 2, 16, 6, 16, 16, 2, 16, 6, 16, 16],
  [3, 6, 16, 16, 6, 16, 16],
  [2, 7, 16, 16, 7, 16, 16],
  [1, 3, 16, 7, 16, 16, 3, 16, 7, 16, 16],
  [1, 16, 16],
  [3, 16, 16],
  [7, 16, 16],
  [1, 6, 11, 16, 3, 16, 7, 16, 16, 7, 16, 3, 16, 16, 2, 11, 16, 3, 16, 7, 16, 16, 3,
   16, 7, 16, 16]]

def bananaTreesVacuum : List (List ℕ) := [
  [1, 11, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16, 16, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16,
   16, 11, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16, 16, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16,
   16],
  [6, 7, 16, 11, 16, 16, 7, 16, 11, 16, 16],
  [2, 3, 16, 11, 16, 16, 3, 16, 11, 16, 16],
  [1, 11, 16, 16, 11, 16, 16],
  [1, 3, 16, 7, 16, 16, 3, 16, 7, 16, 16],
  [2, 7, 16, 16, 7, 16, 16],
  [3, 6, 16, 16, 6, 16, 16],
  [1, 2, 16, 6, 16, 16, 2, 16, 6, 16, 16],
  [1, 2, 16, 6, 16, 16, 2, 16, 6, 16, 16],
  [3, 6, 16, 16, 6, 16, 16],
  [2, 7, 16, 16, 7, 16, 16],
  [1, 3, 16, 7, 16, 16, 3, 16, 7, 16, 16],
  [1, 11, 16, 16, 11, 16, 16],
  [2, 3, 16, 11, 16, 16, 3, 16, 11, 16, 16],
  [6, 7, 16, 11, 16, 16, 7, 16, 11, 16, 16],
  [1, 11, 7, 2, 16, 6, 16, 16, 2, 3, 16, 16, 16, 6, 3, 16, 7, 16, 16, 2, 3, 16, 16,
   16, 11, 3, 2, 16, 6, 16, 16, 6, 7, 16, 16, 16, 2, 3, 16, 7, 16, 16, 6, 7, 16, 16,
   16]]

/-- Sector tree on the box indexed by its inversion flags. -/
def bananaTreeAt (vac : Bool) (b : ℕ) : SplitTree 4 :=
  let cs := (if vac then bananaTreesVacuum else bananaTreesOnShell).getD b []
  ((bananaDecode (cs.length + 1) cs).map Prod.fst).getD .leaf

/-- Box polynomial represented by exponent lists. -/
def bananaBoxPoly (vac : Bool) (fl : List Bool) : NPoly :=
  (bananaPoly vac).map fun t =>
    ((List.finRange 4).map fun i =>
      if fl.getD i.val false then (bananaDegrees vac).getD i.val 0 - t.1.getD i.val 0
      else t.1.getD i.val 0, t.2)

theorem bananaBoxPoly_eq (vac : Bool) (fl : List Bool) :
    bananaBoxPoly vac fl = boxPolyF (flagSet (N := 4) fl) (bananaDegrees vac) (bananaPoly vac) := by
  simp only [bananaBoxPoly, boxPolyF, boxExpF, mem_flagSet]

/-- Real-dimension exponents, expressed as `A - B ε`. -/
def bananaBase (f : AffForm) : ℤ :=
  f.1 + ((List.finRange 4).map fun i => f.2.1.getD i.val 0).sum + 2 * f.2.2

def bananaFormOk (f : AffForm) : Bool :=
  decide (-2 ≤ bananaBase f ∧ -2 ≤ bananaBase f - f.2.2 ∧
    (f.2.2 = 0 → 1 ≤ bananaBase f) ∧ (-24 ≤ 10 * bananaBase f + f.2.2) ∧
    (4 * bananaBase f - 3 * f.2.2 ≥ 1))

private def bananaCheck (vac : Bool) (b : ℕ) : Bool :=
  let fl := bitsOf 4 b
  let P := bananaBoxPoly vac fl
  let t := bananaTreeAt vac b
  pchk3 5 t (prune (P.map Prod.fst)) (vec3 4 (bananaDegrees vac) fl (fun _ => 4) 5) &&
    t.paths.all fun ps =>
      (leafForms (bananaDegrees vac) fl ps (NPoly.minE (P.pull ps))).all bananaFormOk

private theorem bananaCheck_all (vac : Bool) (b : ℕ) (hb : b < 16) :
    bananaCheck vac b = true := by
  have H (v : Bool) : (List.range 16).all (bananaCheck v) = true := by
    cases v <;> decide +kernel
  exact List.all_eq_true.mp (H vac) b (List.mem_range.mpr hb)

theorem bananaDeg_ok (vac : Bool) : ∀ t ∈ bananaPoly vac, ∀ i : Fin 4,
    t.1.getD i.val 0 ≤ (bananaDegrees vac).getD i.val 0 := by
  cases vac <;> decide +kernel

theorem bananaBoxCheck (vac : Bool) (T : Finset (Fin 4)) :
    (⟨bananaTreeAt vac (flagIdx (flagsOf T)),
        [boxPolyF T (bananaDegrees vac) (bananaPoly vac)]⟩ : SDCert 4).check = true ∧
      ∀ ps ∈ (bananaTreeAt vac (flagIdx (flagsOf T))).paths, ∀ k,
      let f := leafForm (bananaDegrees vac) (flagsOf T) ps
        (NPoly.minE ((boxPolyF T (bananaDegrees vac) (bananaPoly vac)).pull ps)) k
      formOk (fun _ : Fin 4 => 4) 5 f = true ∧ bananaFormOk f = true := by
  have hl : (flagsOf T).length = 4 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 16 := by simpa [hl] using flagIdx_lt (flagsOf T)
  have hfl : bitsOf 4 (flagIdx (flagsOf T)) = flagsOf T := by
    simpa only [hl] using bitsOf_flagIdx (flagsOf T)
  have h := bananaCheck_all vac _ hb
  unfold bananaCheck at h
  dsimp only at h
  rw [hfl] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hf⟩ := h
  have hP : ∀ t ∈ bananaBoxPoly vac (flagsOf T), t.2 ≠ 0 := by
    have H : ∀ t ∈ bananaPoly vac, t.2 ≠ 0 := by cases vac <;> decide +kernel
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact H u hu
  have hw : ∀ i : Fin 4, 4 ≤ 5 * (bananaDegrees vac).getD i.val 0 := by
    cases vac <;> decide +kernel
  have hC := check_of_pchk3 (fun i _ => hw i) hP hc
  rw [bananaBoxPoly_eq, flagSet_flagsOf] at hC hf
  refine ⟨hC.1, fun ps hp k => ⟨hC.2 ps hp k, ?_⟩⟩
  have hh := List.all_eq_true.mp hf ps hp
  unfold leafForms at hh
  exact List.all_eq_true.mp hh _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- The checked sector decomposition. -/
def bananaSector (vac : Bool) : LPSectorData 4 where
  G := bananaPoly vac
  D := bananaDegrees vac
  tree T := bananaTreeAt vac (flagIdx (flagsOf T))
  deg := bananaDeg_ok vac
  check T := (bananaBoxCheck vac T).1

end QED.DimReg.ThreeLoop
