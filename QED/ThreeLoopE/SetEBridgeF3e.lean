/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3e
public import QED.ThreeLoopE.SetEBridgeF3b

/-!
# Set (e), family `f3e`: the reduction in the Laporta-Remiddi basis

The family `f3e` is the mirror of `f3b` (reversal of the electron line): relabelling the index
vectors by `permLabel f3eSigma` carries the target combination of `f3e` onto that of `f3b`
(`QED.ThreeLoopE.SetECert.f3eTarget_map`). The relabelling comes from the change of loop momenta

  `k₁ ↦ k₂`, `k₂ ↦ k₃`, `k₃ ↦ k₁`, `p ↦ p`,

which carries the nine denominators of `f3e` onto those of `f3b`:
`D_(f3eSigma a)^f3e(T q) = D_a^f3b(q)` for all `a`. This is checked from the two family files
(`QED.ThreeLoopE.SetECert.f3eMirror_check`, with the meaning
`QED.ThreeLoopE.SetECert.bridgePerm_sound`).

So the bridge is that of `f3b` (`QED.ThreeLoopE.SetECert.f3b_bridge_of_den`), with the same
coefficients `f3bBridgeLR` over `f3bDen`. It is stated with the values of the `f3b` integrals as a
separate family `Ib`, on which the hypotheses of the `f3b` bridge bear, and the mirror identity
`QED.ThreeLoopE.SetECert.f3eMirrorHold` between the values of the two families. The latter is
the invariance of the integrals under the change of loop momenta above; it is a hypothesis here,
to be supplied with the dimensionally regularized integrals.

## Main statements

* `QED.ThreeLoopE.SetECert.f3e_bridge_of_den`: at every `d` with `q(d) ≠ 0` (`q = f3bDen`), the
  projected combination of the `f3e` diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert

/-- The change of loop momenta `k₁ ↦ k₂`, `k₂ ↦ k₃`, `k₃ ↦ k₁` as a matrix acting on
`(k₁, k₂, k₃, p)`. -/
def f3eMirrorT : List (List ℤ) := [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 1]]

/-- The substitution `f3eMirrorT` carries the denominators of `f3e`, permuted by `f3eSigma`, onto
those of `f3b`. -/
theorem f3eMirror_check : bridgePermOk f3e f3b f3eSigma f3eMirrorT = true := by
  decide +kernel

/-- The mirror identity: the value `I(ν)` of `f3e` is the value `Ib(σ·ν)` of `f3b`, with
`σ = f3eSigma`. -/
def f3eMirrorHold {K : Type*} [Field K] (I : (Fin f3e.nProp → ℤ) → K → K)
    (Ib : (Fin f3b.nProp → ℤ) → K → K) (d : K) : Prop :=
  ∀ ν : List ℤ, I (toVec f3e.nProp ν) d = Ib (toVec f3b.nProp (permLabel f3eSigma ν)) d

/-- **The `f3e` reduction in the Laporta-Remiddi basis.** If `q(d) ≠ 0` (`q = f3bDen`), the
values `Ib` of `f3b` satisfy the IBP relations, the scaleless sectors and the symmetry relations
of `f3b` at `d`, the values `J` of `f3c` satisfy the cross-family relabellings of `f3b` with
`Ib`, and the values `I` of `f3e` satisfy the mirror identity with `Ib`, then the projected
combination of the `f3e` diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)`, with the coefficients of the
`f3b` bridge. -/
theorem f3e_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3bDen ≠ 0)
    (I : (Fin f3e.nProp → ℤ) → K → K) (Ib : (Fin f3b.nProp → ℤ) → K → K)
    (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3b.IBPHolds Ib d) (hz : f3b.ZeroSectors Ib d)
    (hs : ∀ e ∈ f3bSyms, f3b.SymHoldsAt Ib d e.1 e.2.1)
    (hx : f3bCrossHold Ib J d) (hm : f3eMirrorHold I Ib d) :
    (f3eTarget.map fun t => Poly.eval d t.2 * I (toVec f3e.nProp t.1) d).sum =
      (f3bBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3bDen * J (toVec f3c.nProp m.1) d).sum := by
  have h := sum_relabel f3e.nProp f3b.nProp f3eSigma I Ib d (Poly.eval d) f3eTarget
    fun t _ => hm t.1
  rw [f3eTarget_map] at h
  exact h.trans (f3b_bridge_of_den d hq Ib J hI hz hs hx)

end QED.ThreeLoopE.SetECert
