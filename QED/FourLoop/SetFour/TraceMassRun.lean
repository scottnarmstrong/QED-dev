/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceColsScale
public import QED.FourLoop.SetFour.TraceMassCheck
public import QED.FourLoop.SetFour.TraceMassModel

/-!
# The packed value of the polynomial of the run without inner photon

* `packGram`, `onePack_massX`: the packed scalar products and factors of the lines;
* `single_mul_massPoly`: **the packed value of `massPoly`**, times a number `u`, is the result of
  the steps for the packed data, with `u` in the start;
* `isOne_of_model`: the list, if the steps for the packed data give the value of the lists.
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceBlade.Code

namespace QED.FourLoop.TraceModel

section Pack

variable (N : ℕ)

/-- The ring map to the packed values. -/
noncomputable def onePack : PolyM →+* AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ :=
  packHom (2 ^ N - 1) oneKey oneWidth

/-- The key of a column of a form: the variables, the number one, the square of the mass. -/
def oneColKey (i : Fin 16) : ℕ :=
  if h : i.val < 14 then oneKey (some (some ⟨i, h⟩)) else if i = 14 then 0 else 2 * 16 ^ 15

/-- The width of a column of a form. -/
def oneColWidth (i : Fin 16) : ℕ :=
  if h : i.val < 14 then oneWidth (some (some ⟨i, h⟩)) else 0

/-- The packed scalar products. -/
noncomputable def packGram (a b : Fin 5) : AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ :=
  ∑ i, gramMC a b i • AddMonoidAlgebra.single (oneColKey i) (2 ^ oneColWidth i)

theorem onePack_mass : onePack N massM = AddMonoidAlgebra.single (16 ^ 15) 1 := by
  rw [onePack, massM, packHom_X, show oneKey (some none) = 16 ^ 15 from rfl,
    show oneWidth (some none) = 0 from rfl, pow_zero]

theorem onePack_none : onePack N (X none) = AddMonoidAlgebra.single 0 (2 ^ 50) := by
  rw [onePack, packHom_X]
  rfl

theorem onePack_mono16 (i : Fin 16) :
    onePack N (mono16 i) = AddMonoidAlgebra.single (oneColKey i) (2 ^ oneColWidth i) := by
  rw [mono16, oneColKey, oneColWidth]
  split_ifs
  · rw [onePack, packHom_X]
  · rw [map_one, pow_zero, AddMonoidAlgebra.one_def]
  · rw [map_pow, onePack_mass, AddMonoidAlgebra.single_pow, one_pow, pow_zero, smul_eq_mul]

/-- **The packed scalar products** are sums over the columns. -/
theorem onePack_gramM (a b : Fin 5) : onePack N (gramM a b) = packGram N a b := by
  rw [gramM, formM_apply, map_sum, packGram]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, onePack_mono16]

/-- **The packed factor of a line.** The program stores the half of it. -/
theorem onePack_massX (k : ℕ) : onePack N (massX k) =
    AddMonoidAlgebra.single (oneKey (some (some (lineVar 0 (Fin.ofNat 5 (k + 4))))))
      (2 * 2 ^ oneWidth (some (some (lineVar 0 (Fin.ofNat 5 (k + 4)))))) := by
  rw [massX, map_mul, map_ofNat, lineM, onePack, packHom_X, two_mul, two_mul,
    AddMonoidAlgebra.single_add]

/-- **The packed value of the polynomial of the run**, times `u`: the steps for the packed data,
with `u` in the coefficients of the words. -/
theorem single_mul_massPoly (u : ZMod (2 ^ N - 1)) :
    ((shareData 0 (AddMonoidAlgebra.single 0 (2 ^ 50)) (AddMonoidAlgebra.single (16 ^ 15) 1)
        (packGram N) fun i => onePack N (massX i)).runC (shareDot 0 (packGram N)) stepsO
      (startC univ (codeS 0) fun w =>
        AddMonoidAlgebra.single 0 u * wordCoef 0 w (packGram N))).s3 0 0 =
      AddMonoidAlgebra.single 0 u * onePack N massPoly := by
  have hG : (fun a b => onePack N (gramM a b)) = packGram N := by
    funext a b; exact onePack_gramM N a b
  have h2 := map_runC (onePack N) massData (shareDot 0 gramM) stepsO
    (startC univ (codeS 0) fun w => wordCoef 0 w gramM)
  rw [massData, map_shareData, onePack_none, onePack_mass, base_startC] at h2
  simp only [map_shareDot, map_wordCoef, hG] at h2
  rw [← startC_scale, runC_scale, h2]
  rfl

end Pack

/-- **The list of the loop without inner photon**, if the steps for the packed data give the value
of the lists. -/
theorem isOne_of_model {N : ℕ} (hN : 9800 < N) (ho : Odd N) {L : List (ℕ × List ℤ)}
    (hL : OneFits (L.map fun e => (e.1, poly e.2))) {u e : ℕ}
    (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e) {P : AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ}
    (hP : ((shareData 0 (AddMonoidAlgebra.single 0 (2 ^ 50)) (AddMonoidAlgebra.single (16 ^ 15) 1)
        (packGram N) fun i => onePack N (massX i)).runC (shareDot 0 (packGram N)) stepsO
      (startC univ (codeS 0) fun w =>
        AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) * wordCoef 0 w (packGram N))).s3 =
          .single 0 (.single 0 P))
    (h : P = (L.map fun e => AddMonoidAlgebra.single (oneReader.key e.1)
        ((u : ZMod (2 ^ N - 1)) * 2 ^ oneReader.pos e.1 *
          (((poly e.2).eval ((2 ^ 50 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    IsOne d (oneEntries L) := by
  refine isOne_of_run hN ho massPoly_mul_lines hL hu ?_ d
  rw [← h, show packHom (2 ^ N - 1) oneKey oneWidth massPoly = onePack N massPoly from rfl,
    ← single_mul_massPoly, hP, Finsupp.single_eq_same, Finsupp.single_eq_same]

end QED.FourLoop.TraceModel

end
