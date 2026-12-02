/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3cFamily
public import QED.Algebra.IBPCertSectorSound
public import QED.ThreeLoopE.SetECertSymTerms
public import QED.ThreeLoopE.SetECertRelI7Data2
public import QED.ThreeLoopE.SetECertRelI7Part0

/-!
# The `f3cRelI7` reduction of set (e)

The label-split certificate of `QED.Algebra.IBPCertSector` reduces the dotted integral of the `I7`
relation (`QED.ThreeLoopE.SetECert.f3cRelI7Target`, integrals in scaleless sectors dropped) to the
Kira masters `QED.ThreeLoopE.SetECert.f3cRelI7Masters` of the family `QED.ThreeLoopE.SetECert.f3c`,
with the IBP relations, the scaleless sectors and the relabelling symmetries `I(permLabel σ ν) =
I(ν)` of the entries of `QED.ThreeLoopE.SetECert.f3cRelI7Syms`. The checker reduces to a master list
`f3cRelI7Ms` that holds the masters and the terms of the symmetry entries (`f3cRelI7Ms_comb`).

## Main statements

* `QED.ThreeLoopE.SetECert.f3cRelI7_reduction_at`: at every `d` with `q(d) ≠ 0`, for every family of
  values satisfying the hypotheses at `d`, the target combination equals the certified combination
  of the masters.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

private theorem f3cRelI7MT_ok : mtOk f3c f3cRelI7Ctx 92 37 = true := by decide +kernel

private theorem f3cRelI7Fac_ok : facOk f3cRelI7Ctx f3cRelI7Fac f3cRelI7QE f3cRelI7NF = true := by
  decide +kernel

private theorem f3cRelI7ZS_eq :
    f3cRelI7ZS = f3c.zeroSectors.map fun S => S.map fun a => (a, f3cRelI7Ctx.B ^ a) := by
  decide +kernel

private theorem f3cRelI7Blocks_ok :
    f3cRelI7Blocks.all (GBlock.ok f3cRelI7Ctx 3 4 9 4 f3cRelI7QE f3cRelI7Yb f3cRelI7NF f3cRelI7ZS) =
        true := by
  simp only [f3cRelI7Blocks, rApp_eq, List.all_append, f3cRelI7B0_ok, f3cRelI7B1_ok, Bool.and_self]

private theorem f3cRelI7Claim_range :
    (f3cRelI7Target ++ f3cRelI7Ms).all (fun t => inRange 7 2 9 t.1) = true := by
  decide +kernel

private theorem f3cRelI7Bound :
    (f3cRelI7Blocks.map fun b => b.seeds.length).sum * (37 * (f3cRelI7Yb * 92)) +
      Poly.norm1 f3cRelI7Den * (f3cRelI7Target.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum +
      (f3cRelI7Ms.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum < f3cRelI7Ctx.x0 := by
  decide +kernel

private theorem f3cRelI7TargetL_lt : f3cRelI7TargetL.length < 4 := by decide +kernel

private theorem f3cRelI7MsL_lt : f3cRelI7MsL.length < 4 := by decide +kernel

/-- The master list of the checker is the Kira masters plus the symmetry terms. -/
private theorem f3cRelI7Ms_comb :
    LinComb.ofTerms (f3cRelI7Ms ++ LinComb.smul [-1] (f3cRelI7Masters ++ symTerms f3cRelI7Syms)) =
      [] := by
  decide +kernel

private theorem f3cRelI7_parts : ∀ p < 4,
    partOk f3cRelI7Ctx f3cRelI7Den (rGetL (chunks f3cRelI7TargetL f3cRelI7Target) p)
      (rGetL (chunks f3cRelI7MsL f3cRelI7Ms) p) f3cRelI7Blocks p = true := fun p hp =>
  match p, hp with
  | 0, _ => f3cRelI7Part0
  | 1, _ => f3cRelI7Part1
  | 2, _ => f3cRelI7Part2
  | 3, _ => f3cRelI7Part3
  | _ + 4, h => absurd h (by omega)

/-- The `f3cRelI7` reduction at every dimension `d` where the common denominator `q(d)` is nonzero:
for every family of values `I` satisfying the IBP relations, the scaleless sectors and the
relabelling symmetries of `f3cRelI7Syms` of `f3c` at `d`, the target combination `Σ tₗ(d) I(l)`
equals `Σ (nⱼ(d) / q(d)) I(Mⱼ)` over the Kira masters. -/
theorem f3cRelI7_reduction_at {K : Type*} [Field K] (I : (Fin f3c.nProp → ℤ) → K → K) (d : K)
    (hI : f3c.IBPHolds I d) (hz : f3c.ZeroSectors I d)
    (hs : ∀ e ∈ f3cRelI7Syms, f3c.SymHoldsAt I d e.1 e.2.1)
    (hq : Poly.eval d f3cRelI7Den ≠ 0) :
    (f3cRelI7Target.map fun t => Poly.eval d t.2 * I (toVec f3c.nProp t.1) d).sum =
      (f3cRelI7Masters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cRelI7Den * I (toVec f3c.nProp m.1) d).sum := by
  have h := gcert_reduction (P := 4) (den := f3cRelI7Den) (T := f3cRelI7Target) (Ms := f3cRelI7Ms)
    (tl := f3cRelI7TargetL) (ml := f3cRelI7MsL) f3cRelI7MT_ok f3cRelI7Fac_ok f3cRelI7ZS_eq
    f3cRelI7Blocks_ok f3cRelI7Claim_range f3cRelI7TargetL_lt f3cRelI7MsL_lt f3cRelI7Bound
    f3cRelI7_parts I d hI hz hq
  rw [h]
  exact masters_of_comb f3c I d f3cRelI7Den f3cRelI7Ms f3cRelI7Masters f3cRelI7Syms f3cRelI7Ms_comb
    hs

end QED.ThreeLoopE.SetECert
