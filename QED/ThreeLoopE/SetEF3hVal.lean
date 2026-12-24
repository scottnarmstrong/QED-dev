/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.ThreeLoopE.SetECertF3h
public import QED.ThreeLoopE.SetEF3hJet9
import QED.DimReg.F3cJetSym

/-!
# The value function of `f3h` and its reduction

`f3hVal` is the value of the integrals of `f3h` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3hSplit9.jet` in the Minkowski sign.

* `f3hVal_eq_zero`: the scaleless sectors of `f3h`, at every label.
* `f3hVal_symHoldsAt`: the relabelling symmetry of the certificate.
* `f3hVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3h` is
  the certified combination of its four masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3h`.** -/
@[expose] noncomputable def f3hVal : (Fin f3h.nProp → ℤ) → ℂ → ℂ := f3hSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp0 : jetIbpOk f3h 4 (f3hU9 ++ f3hΦ9) 0 = true := by decide +kernel

private theorem ibp1 : jetIbpOk f3h 4 (f3hU9 ++ f3hΦ9) 1 = true := by decide +kernel

private theorem ibp2 : jetIbpOk f3h 4 (f3hU9 ++ f3hΦ9) 2 = true := by decide +kernel

private theorem ibp : ∀ i < f3h.nLoop, jetIbpOk f3h 4 (f3hU9 ++ f3hΦ9) i = true := fun i hi =>
  match i, hi with
  | 0, _ => ibp0
  | 1, _ => ibp1
  | 2, _ => ibp2
  | _ + 3, h => absurd h (by change ¬ _ < 3; omega)

private theorem zero_ok : jetZeroOk f3h 4 f3hSplit9.jet.g f3hFacetG = true := by
  change jetZeroOk f3h 4 f3hSplit9.g f3hFacetG = true
  decide +kernel

private theorem seeds_off :
    (seedList f3hBlocks).all (fun s => offOk 9 f3hCtx.B f3hCtx.o [6, 7, 8] s.2.2) = true := by
  decide +kernel

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3hSplit9.g → (b : ℕ) ∈ [6, 7, 8] := by
  decide +kernel

private theorem sym_ok : JetFamily.symOk 6 9 [0, 1, 2, 3, 4, 5] (f3hU9 ++ f3hΦ9) f3hFacetG
    [1, 0, 1, 0, 1, 1, 0, 0, 0] [1, 1, 0, 0, 1, 1, 0, 0, 0] 0 0 0 [0, 2, 1, 3, 5, 4]
    [(11, [-2, -1, 0, 0, -1, -1]), (12, [0, 0, 0, 0, 0, 1]), (13, [1, 1, 0, 0, 1, 0]),
      (27, [0, -1, 0, 0, 0, 0]), (32, [1, 1, 0, 0, 0, 0])] = true := by
  decide +kernel

/-! ### The relations -/

/-- **The scaleless sectors** of `f3h` vanish. -/
theorem f3hVal_eq_zero {n : Fin f3h.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3h.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3hVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3h) f3hSplit9.jet rfl (G := f3hFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The relabelling symmetry** of the certificate of `f3h`. -/
theorem f3hVal_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3hSyms, f3h.SymHoldsAt f3hVal d e.1 e.2.1 := by
  have hl : f3hSyms.map (fun e => (e.2.1, permLabel e.1 e.2.1)) =
      [([1, 0, 1, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0, 0])] := by
    decide +kernel
  intro e he
  have hm := List.mem_map_of_mem (f := fun e => (e.2.1, permLabel e.1 e.2.1)) he
  rw [hl, List.mem_singleton, Prod.mk.injEq] at hm
  change f3hSplit9.jet.certVal (toVec 9 (permLabel e.1 e.2.1)) d =
    f3hSplit9.jet.certVal (toVec 9 e.2.1) d
  rw [hm.2, hm.1, JetFamily.certVal, JetFamily.certVal,
    f3hSplit9.jet.jetVal_eq_of_check rfl rfl
      (show (List.ofFn fun i => (f3hSplit9.g i : ℕ)) = _ by decide +kernel) sym_ok hd]
  exact congrArg (fun s : ℤ => (-1 : ℂ) ^ s * _) (by decide +kernel)

/-- **The reduction of `f3h` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3hVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3hDen ≠ 0) :
    (f3hTarget.map fun t => Poly.eval d t.2 * f3hVal (toVec f3h.nProp t.1) d).sum =
      (f3hMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3hDen * f3hVal (toVec f3h.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f3h) f3hSplit9.jet (P := f3hU9 ++ f3hΦ9) ibp rfl
    rfl (G := f3hFacetG) rfl (fun _ _ => rfl) zero_ok off_cases (C := f3hCtx) (p := 4) f3hZS_eq
    f3hBlocks_ok seeds_off hd
  rw [gcert_reduction_at (P := 4) (den := f3hDen) (T := f3hTarget) (Ms := f3hMs)
    (tl := f3hTargetL) (ml := f3hMsL) (zs := f3hZS) (Yb := f3hYb) f3hMT_ok f3hFac_ok f3hBlocks_ok
    f3hClaim_range f3hTargetL_lt f3hMsL_lt f3hBound f3h_parts f3hVal d hI hz hq]
  exact masters_of_comb f3h f3hVal d f3hDen f3hMs f3hMasters f3hSyms f3hMs_comb
    (f3hVal_symHoldsAt hd)

end QED.ThreeLoopE
