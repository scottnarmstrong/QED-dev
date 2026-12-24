/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3f
public import QED.ThreeLoopE.SetEBridgeF3d

/-!
# Set (e), family `f3f`: the reduction in the Laporta-Remiddi basis

The family `f3f` is the mirror of `f3d` (reversal of the electron line): relabelling the index
vectors by `permLabel f3fSigma` carries the target combination of `f3f` onto that of `f3d`
(`QED.ThreeLoopE.SetECert.f3fTarget_map`). The relabelling comes from the change of loop momenta

  `k₁ ↦ k₂`, `k₂ ↦ k₃`, `k₃ ↦ k₁`, `p ↦ p`,

which carries the nine denominators of `f3f` onto those of `f3d`:
`D_(f3fSigma a)^f3f(T q) = D_a^f3d(q)` for all `a`. This is checked from the two family files
(`QED.ThreeLoopE.SetECert.f3fMirror_check`, with the meaning
`QED.ThreeLoopE.SetECert.bridgePerm_sound`).

So the bridge is that of `f3d` (`QED.ThreeLoopE.SetECert.f3d_bridge_of_den`), with the same
coefficients `f3dBridgeLR` over `f3dDen`. It is stated with the values of the `f3d` integrals as a
separate family `Ib`, on which the hypotheses of the `f3d` bridge bear, and the mirror identity
`QED.ThreeLoopE.SetECert.f3fMirrorHold` between the values of the two families. The latter is
the invariance of the integrals under the change of loop momenta above; it is a hypothesis here,
to be supplied with the dimensionally regularized integrals.

## Main statements

* `QED.ThreeLoopE.SetECert.f3f_bridge_of_den`: at every `d` with `q(d) ≠ 0` (`q = f3dDen`), the
  projected combination of the `f3f` diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert

/-- The change of loop momenta `k₁ ↦ k₂`, `k₂ ↦ k₃`, `k₃ ↦ k₁` as a matrix acting on
`(k₁, k₂, k₃, p)`. -/
def f3fMirrorT : List (List ℤ) := [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 1]]

/-- The substitution `f3fMirrorT` carries the denominators of `f3f`, permuted by `f3fSigma`, onto
those of `f3d`. -/
theorem f3fMirror_check : bridgePermOk f3f f3d f3fSigma f3fMirrorT = true := by
  decide +kernel

/-- The mirror identity: the value `I(ν)` of `f3f` is the value `Ib(σ·ν)` of `f3d`, with
`σ = f3fSigma`. -/
def f3fMirrorHold {K : Type*} [Field K] (I : (Fin f3f.nProp → ℤ) → K → K)
    (Ib : (Fin f3d.nProp → ℤ) → K → K) (d : K) : Prop :=
  ∀ ν : List ℤ, I (toVec f3f.nProp ν) d = Ib (toVec f3d.nProp (permLabel f3fSigma ν)) d

/-- **The `f3f` reduction in the Laporta-Remiddi basis.** If `q(d) ≠ 0` (`q = f3dDen`), the
values `Ib` of `f3d` satisfy the IBP relations, the scaleless sectors and the symmetry relations
of `f3d` at `d`, the values `J` of `f3c` satisfy the cross-family relabellings of `f3d` with
`Ib`, and the values `I` of `f3f` satisfy the mirror identity with `Ib`, then the projected
combination of the `f3f` diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)`, with the coefficients of the
`f3d` bridge. -/
theorem f3f_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3dDen ≠ 0)
    (I : (Fin f3f.nProp → ℤ) → K → K) (Ib : (Fin f3d.nProp → ℤ) → K → K)
    (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3d.IBPHolds Ib d) (hz : f3d.ZeroSectors Ib d)
    (hs : ∀ e ∈ f3dSyms, f3d.SymHoldsAt Ib d e.1 e.2.1)
    (hx : f3dCrossHold Ib J d) (hm : f3fMirrorHold I Ib d) :
    (f3fTarget.map fun t => Poly.eval d t.2 * I (toVec f3f.nProp t.1) d).sum =
      (f3dBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3dDen * J (toVec f3c.nProp m.1) d).sum := by
  have h := sum_relabel f3f.nProp f3d.nProp f3fSigma I Ib d (Poly.eval d) f3fTarget
    fun t _ => hm t.1
  rw [f3fTarget_map] at h
  exact h.trans (f3d_bridge_of_den d hq Ib J hI hz hs hx)

end QED.ThreeLoopE.SetECert
