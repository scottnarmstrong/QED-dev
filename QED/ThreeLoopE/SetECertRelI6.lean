/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3cFamily
public import QED.Algebra.IBPCertSectorSound
public import QED.ThreeLoopE.SetECertSymTerms
public import QED.ThreeLoopE.SetECertRelI6Data2
public import QED.ThreeLoopE.SetECertRelI6Part0

/-!
# The `f3cRelI6` reduction of set (e)

The label-split certificate of `QED.Algebra.IBPCertSector` reduces the dotted integral of the `I6`
relation (`QED.ThreeLoopE.SetECert.f3cRelI6Target`, integrals in scaleless sectors dropped) to the
Kira masters `QED.ThreeLoopE.SetECert.f3cRelI6Masters` of the family `QED.ThreeLoopE.SetECert.f3c`,
with the IBP relations, the scaleless sectors and the relabelling symmetries `I(permLabel σ ν) =
I(ν)` of the entries of `QED.ThreeLoopE.SetECert.f3cRelI6Syms`. The checker reduces to a master list
`f3cRelI6Ms` that holds the masters and the terms of the symmetry entries (`f3cRelI6Ms_comb`).

## Main statements

* `QED.ThreeLoopE.SetECert.f3cRelI6_reduction_at`: at every `d` with `q(d) ≠ 0`, for every family of
  values satisfying the hypotheses at `d`, the target combination equals the certified combination
  of the masters.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

private theorem f3cRelI6MT_ok : mtOk f3c f3cRelI6Ctx 102 37 = true := by decide +kernel

private theorem f3cRelI6Fac_ok : facOk f3cRelI6Ctx f3cRelI6Fac f3cRelI6QE f3cRelI6NF = true := by
  decide +kernel

private theorem f3cRelI6ZS_eq :
    f3cRelI6ZS = f3c.zeroSectors.map fun S => S.map fun a => (a, f3cRelI6Ctx.B ^ a) := by
  decide +kernel

private theorem f3cRelI6Blocks_ok :
    f3cRelI6Blocks.all (GBlock.ok f3cRelI6Ctx 3 4 9 4 f3cRelI6QE f3cRelI6Yb f3cRelI6NF f3cRelI6ZS) =
        true := by
  simp only [f3cRelI6Blocks, rApp_eq, List.all_append, f3cRelI6B0_ok, f3cRelI6B1_ok, Bool.and_self]

private theorem f3cRelI6Claim_range :
    (f3cRelI6Target ++ f3cRelI6Ms).all (fun t => inRange 7 3 9 t.1) = true := by
  decide +kernel

private theorem f3cRelI6Bound :
    (f3cRelI6Blocks.map fun b => b.seeds.length).sum * (37 * (f3cRelI6Yb * 102)) +
      Poly.norm1 f3cRelI6Den * (f3cRelI6Target.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum +
      (f3cRelI6Ms.map fun t : List ℤ × Poly => Poly.norm1 t.2).sum < f3cRelI6Ctx.x0 := by
  decide +kernel

private theorem f3cRelI6TargetL_lt : f3cRelI6TargetL.length < 4 := by decide +kernel

private theorem f3cRelI6MsL_lt : f3cRelI6MsL.length < 4 := by decide +kernel

/-- The master list of the checker is the Kira masters plus the symmetry terms. -/
private theorem f3cRelI6Ms_comb :
    LinComb.ofTerms (f3cRelI6Ms ++ LinComb.smul [-1] (f3cRelI6Masters ++ symTerms f3cRelI6Syms)) =
      [] := by
  decide +kernel

private theorem f3cRelI6_parts : ∀ p < 4,
    partOk f3cRelI6Ctx f3cRelI6Den (rGetL (chunks f3cRelI6TargetL f3cRelI6Target) p)
      (rGetL (chunks f3cRelI6MsL f3cRelI6Ms) p) f3cRelI6Blocks p = true := fun p hp =>
  match p, hp with
  | 0, _ => f3cRelI6Part0
  | 1, _ => f3cRelI6Part1
  | 2, _ => f3cRelI6Part2
  | 3, _ => f3cRelI6Part3
  | _ + 4, h => absurd h (by omega)

/-- The `f3cRelI6` reduction at every dimension `d` where the common denominator `q(d)` is nonzero:
for every family of values `I` satisfying the IBP relations, the scaleless sectors and the
relabelling symmetries of `f3cRelI6Syms` of `f3c` at `d`, the target combination `Σ tₗ(d) I(l)`
equals `Σ (nⱼ(d) / q(d)) I(Mⱼ)` over the Kira masters. -/
theorem f3cRelI6_reduction_at {K : Type*} [Field K] (I : (Fin f3c.nProp → ℤ) → K → K) (d : K)
    (hI : f3c.IBPHolds I d) (hz : f3c.ZeroSectors I d)
    (hs : ∀ e ∈ f3cRelI6Syms, f3c.SymHoldsAt I d e.1 e.2.1)
    (hq : Poly.eval d f3cRelI6Den ≠ 0) :
    (f3cRelI6Target.map fun t => Poly.eval d t.2 * I (toVec f3c.nProp t.1) d).sum =
      (f3cRelI6Masters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cRelI6Den * I (toVec f3c.nProp m.1) d).sum := by
  have h := gcert_reduction (P := 4) (den := f3cRelI6Den) (T := f3cRelI6Target) (Ms := f3cRelI6Ms)
    (tl := f3cRelI6TargetL) (ml := f3cRelI6MsL) f3cRelI6MT_ok f3cRelI6Fac_ok f3cRelI6ZS_eq
    f3cRelI6Blocks_ok f3cRelI6Claim_range f3cRelI6TargetL_lt f3cRelI6MsL_lt f3cRelI6Bound
    f3cRelI6_parts I d hI hz hq
  rw [h]
  exact masters_of_comb f3c I d f3cRelI6Den f3cRelI6Ms f3cRelI6Masters f3cRelI6Syms f3cRelI6Ms_comb
    hs

end QED.ThreeLoopE.SetECert
