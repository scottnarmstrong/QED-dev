/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetNumRel
public import QED.ThreeLoopE.SetECertF3g
public import QED.ThreeLoopE.SetEF3gJet9

/-!
# The value function of `f3g` and its reduction

`f3gVal` is the value of the integrals of `f3g` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3gSplit9.jet` in the Minkowski sign.

* `f3gVal_eq_zero`: the scaleless sectors of `f3g`, at every label.
* `f3gVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3g` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3g`.** -/
@[expose] noncomputable def f3gVal : (Fin f3g.nProp → ℤ) → ℂ → ℂ := f3gSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3g.nLoop, ∀ j < f3g.nMom,
    jetIbpRow f3g 4 (f3gU9 ++ f3gΦ9) i j = true := fun i hi j hj =>
  match i, j, hi, hj with
  | 0, 0, _, _ => ibp00
  | 0, 1, _, _ => ibp01
  | 0, 2, _, _ => ibp02
  | 0, 3, _, _ => ibp03
  | 1, 0, _, _ => ibp10
  | 1, 1, _, _ => ibp11
  | 1, 2, _, _ => ibp12
  | 1, 3, _, _ => ibp13
  | 2, 0, _, _ => ibp20
  | 2, 1, _, _ => ibp21
  | 2, 2, _, _ => ibp22
  | 2, 3, _, _ => ibp23
  | _ + 3, _, h, _ => absurd h (by change ¬ _ < 3; omega)
  | _, _ + 4, _, h => absurd h (by change ¬ _ < 4; omega)

private theorem zero_ok : jetZeroOk f3g 4 f3gSplit9.jet.g f3gFacetG = true := by
  change jetZeroOk f3g 4 f3gSplit9.g f3gFacetG = true
  decide +kernel

private theorem off0 : seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gB0 = true := by
  decide +kernel

private theorem off1 : seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gB1 = true := by
  decide +kernel

private theorem off2 : seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gB2 = true := by
  decide +kernel

private theorem off3 : seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gB3 = true := by
  decide +kernel

private theorem off4 : seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gB4 = true := by
  decide +kernel

private theorem seeds_off :
    (seedList f3gBlocks).all (fun s => offOk 9 f3gCtx.B f3gCtx.o [7, 8] s.2.2) = true := by
  change seedsOff 9 f3gCtx.B f3gCtx.o [7, 8] f3gBlocks = true
  simp only [f3gBlocks, rApp_eq, seedsOff_append, Bool.and_self,
    off0, off1, off2, off3, off4]

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3gSplit9.g → (b : ℕ) ∈ [7, 8] := by
  decide +kernel

private theorem sym0 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3gU9 ++ f3gΦ9) f3gFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 0, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 3, 6, 4, 5]
    [(4, [0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0])] =
      true := by
  decide +kernel

private theorem sym1 : JetFamily.symOk 7 9 [0, 1, 2, 3, 4, 5, 6] (f3gU9 ++ f3gΦ9) f3gFacetG
    [0, 0, 0, 1, 1, 1, 0, 0, 0] [0, 0, 0, 0, 1, 1, 1, 0, 0] 0 0 0 [0, 1, 2, 6, 3, 4, 5]
    [(0, [0, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0])] =
      true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3g` vanish. -/
theorem f3gVal_eq_zero {n : Fin f3g.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3g.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3gVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3g) f3gSplit9.jet rfl (G := f3gFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetries** of the certificate of `f3g`. -/
theorem f3gVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3gSyms, f3g.SymHoldsAt f3gVal d e.1 e.2.1 := by
  refine f3gSplit9.jet.certVal_symHoldsAt (F := f3g) (T := [
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0])]) (by decide +kernel) ?_
  have hg : (List.ofFn fun i => (f3gSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6] := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨f3gSplit9.jet.certVal_eq_of_check rfl rfl hg sym0 hd,
    f3gSplit9.jet.certVal_eq_of_check rfl rfl hg sym1 hd⟩

/-- The numerator relations of the certificate of `f3g`, without the labels that have a positive
power off the lines of `f3g`: these drop out of the sum of the relations (`f3gMs_comb'`). -/
noncomputable def f3gNumRels : List (LinComb × Poly) := [
  ([([-1, 0, 1, 1, 0, 1, 1, 0, 0], [1]), ([0, -1, 1, 1, 0, 1, 1, 0, 0], [-1])],
    (f3gRels.getD 1 ([], [])).2),
  ([([-1, 0, 1, 1, 0, 1, 1, 0, 0], [1]), ([0, 0, 0, 1, 0, 1, 1, 0, 0], [-1]),
    ([0, 0, 1, 1, -1, 1, 1, 0, 0], [1]), ([0, 0, 1, 1, 0, 1, 1, -1, 0], [1]),
    ([0, 0, 1, 1, 0, 1, 1, 0, -1], [1]), ([0, 0, 1, 1, 0, 1, 1, 0, 0], [-4])],
    (f3gRels.getD 2 ([], [])).2)]

private theorem num0 : numRelOk 7 9 4 [0, 1, 2, 3, 4, 5, 6] (f3gU9 ++ f3gΦ9) f3gFacetG
    [0, 0, 1, 1, 0, 1, 1, 0, 0]
    [([0, 0, 1, 1, 0, 2, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 1, 1, 0, 2, 3], [0, 1, 2, 6, 4, 5, 3]),
     ([0, 0, 1, 1, 0, 3, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 1, 2, 0, 3, 1], [0, 1, 2, 5, 4, 3, 6]),
     ([0, 0, 2, 1, 0, 1, 2], [0, 1, 2, 6, 4, 3, 5]),
     ([0, 0, 2, 1, 0, 1, 3], [0, 1, 2, 6, 4, 3, 5]),
     ([0, 0, 2, 1, 0, 2, 1], [0, 1, 2, 5, 4, 3, 6]),
     ([0, 0, 2, 1, 0, 2, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 2, 1, 0, 3, 1], [0, 1, 2, 5, 4, 3, 6])]
    [(4, [0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0]), (23, [0, 0, 1, 0, 0, 0, 0])]
    [(1, some 0), (-1, some 1)] = true := by
  decide +kernel

private theorem zer0 : ∀ t ∈ ([] : LinComb),
    f3g.zeroPred t.1 = true := by
  decide +kernel

private theorem num1 : numRelOk 7 9 4 [0, 1, 2, 3, 4, 5, 6] (f3gU9 ++ f3gΦ9) f3gFacetG
    [0, 0, 1, 1, 0, 1, 1, 0, 0]
    [([0, 0, 1, 1, 0, 2, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 1, 1, 0, 2, 3], [0, 1, 2, 6, 4, 5, 3]),
     ([0, 0, 1, 1, 0, 3, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 6, 5]),
     ([0, 0, 1, 2, 0, 1, 3], [0, 1, 2, 6, 4, 3, 5]),
     ([0, 0, 1, 2, 0, 3, 1], [0, 1, 2, 5, 4, 3, 6]),
     ([0, 0, 1, 3, 0, 1, 2], [0, 1, 2, 3, 4, 6, 5]),
     ([0, 0, 2, 1, 0, 1, 2], [0, 1, 2, 6, 4, 3, 5]),
     ([0, 0, 2, 1, 0, 1, 3], [0, 1, 2, 6, 4, 3, 5]),
     ([0, 0, 2, 1, 0, 2, 1], [0, 1, 2, 5, 4, 3, 6]),
     ([0, 0, 2, 1, 0, 2, 2], [0, 1, 2, 5, 4, 6, 3]),
     ([0, 0, 2, 1, 0, 3, 1], [0, 1, 2, 5, 4, 3, 6]),
     ([0, 0, 2, 2, 0, 1, 2], [0, 1, 2, 3, 4, 6, 5])]
    [(4, [0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0]), (23, [0, 0, 1, 0, 0, 0, 0])]
    [(1, some 0), (-1, some 2), (1, some 4), (1, some 7), (1, some 8), (-4, none),
     (-4, some 3)] = true := by
  decide +kernel

private theorem zer1 : ∀ t ∈ ([([0, 0, 1, 0, 0, 1, 1, 0, 0], [-4])] : LinComb),
    f3g.zeroPred t.1 = true := by
  decide +kernel

/-- **The numerator relations** hold for the values, at every irrational `d`. -/
theorem f3gVal_numRels {d : ℂ} (hd : Irr d) : ∀ e ∈ f3gNumRels,
    LinComb.eval (fun l => f3gVal (toVec f3g.nProp l) d) d e.1 = 0 := by
  have hz : f3g.ZeroSectors f3gVal d := fun _ hS _ hν => f3gVal_eq_zero hS hν hd
  have hg : (List.ofFn fun i => (f3gSplit9.g i : ℕ)) = [0, 1, 2, 3, 4, 5, 6] := by decide +kernel
  simp only [f3gNumRels, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨f3gSplit9.jet.certVal_numRel rfl rfl rfl hg num0 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3g f3gVal d hz t.1 (zer0 t ht),
    f3gSplit9.jet.certVal_numRel rfl rfl rfl hg num1 (by decide +kernel) hd
      fun t ht => zeroPred_sound f3g f3gVal d hz t.1 (zer1 t ht)⟩

private theorem f3gMs_comb' : LinComb.ofTerms (f3gMs ++ LinComb.smul [-1] (f3gMasters ++
    symTerms f3gSyms ++ relTerms f3gNumRels)) = [] := by
  decide +kernel

/-- **The reduction of `f3g` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3gVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3gDen ≠ 0) :
    (f3gTarget.map fun t => Poly.eval d t.2 * f3gVal (toVec f3g.nProp t.1) d).sum =
      (f3gMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3gDen * f3gVal (toVec f3g.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3g) f3gSplit9.jet (P := f3gU9 ++ f3gΦ9)
    (jetIbpOk_of_rows ibp) rfl rfl (G := f3gFacetG) rfl (fun _ _ => rfl) zero_ok off_cases
    (C := f3gCtx) (p := 8) f3gZS_eq f3gBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 8) (den := f3gDen) (T := f3gTarget) (Ms := f3gMs)
    (tl := f3gTargetL) (ml := f3gMsL) (zs := f3gZS) (Yb := f3gYb) f3gMT_ok f3gFac_ok
    f3gBlocks_ok f3gClaim_range f3gTargetL_lt f3gMsL_lt f3gBound f3g_parts f3gVal d hI hz hq]
  exact masters_of_comb_rel f3g f3gVal d f3gDen f3gMs f3gMasters f3gSyms f3gNumRels f3gMs_comb'
    (f3gVal_symHoldsAt hd) (f3gVal_numRels hd)

end QED.ThreeLoopE
