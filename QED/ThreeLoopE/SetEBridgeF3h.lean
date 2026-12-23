/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3h
public import QED.ThreeLoopE.SetEBridgeSym

/-!
# Set (e), family `f3h`: the reduction in the Laporta-Remiddi basis

The four masters of the `f3h` reduction (`QED.ThreeLoopE.SetECert.f3h_reduction_of_den`) are
corner integrals of the family `f3h`. A change of loop momenta `k ↦ A k + b p`, with
`A ∈ GL₃(ℤ)` and `p` fixed, carries each of them onto a Laporta-Remiddi (LR) master, written as
a corner vector of the family `f3c` (`QED.ThreeLoopE.SetEBridgeSym`). Each substitution below is
made in the integrand of the `f3h` master and gives the integrand of the LR master.

* `[1,1,0,0,1,1,0,0,0] ↦ I₁₆`: `k₁ ↦ k₂`, `k₂ ↦ k₃`, `k₃ ↦ k₁ + k₃`; the lines
  `k₁, k₂, p - k₁ - k₂, p - k₁ - k₃` become `k₂, k₃, p - k₂ - k₃, p - k₁ - k₂ - k₃`;
* `[0,1,1,0,1,1,0,0,0] ↦ I₁₄`: `k₁ ↦ -k₁ - k₃ + 2p`, `k₂ ↦ k₁`, `k₃ ↦ -k₂`; the lines
  `k₂, k₃, p - k₁ - k₂, p - k₁ - k₃` become `k₁, -k₂, -(p - k₃), -(p - k₁ - k₂ - k₃)`;
* `[1,1,1,0,1,1,0,0,0] ↦ I₁₀`: `k₁ ↦ k₂`, `k₂ ↦ k₁`, `k₃ ↦ k₃`; the lines
  `k₁, k₂, k₃, p - k₁ - k₂, p - k₁ - k₃` become `k₂, k₁, k₃, p - k₁ - k₂, p - k₂ - k₃`;
* `[0,0,0,1,1,1,0,0,0] ↦ I₁₈`: `k₁ ↦ k₁`, `k₂ ↦ -k₁ + k₂ + k₃`, `k₃ ↦ -k₁ + k₃`; the lines
  `p - k₁, p - k₁ - k₂, p - k₁ - k₃` become `p - k₁, p - k₂ - k₃, p - k₃`.

These identities relate integrals of two different families, so they are stated as a hypothesis
`QED.ThreeLoopE.SetECert.f3hCrossHold` on the two families of values. The substitutions are
recorded in `QED.ThreeLoopE.SetECert.f3hToLRMaps`, and
`QED.ThreeLoopE.SetECert.f3hToLRMaps_check` verifies from the two family files that each one is
unimodular, fixes `p` and carries the propagators of the `f3h` corner (momenta and masses) one
for one onto those of the `f3c` corner.

The reduction also uses the one relabelling symmetry of `f3hSyms`: `k₂ ↔ k₃`, which identifies
`[1,0,1,0,1,1,0,0,0]` with `[1,1,0,0,1,1,0,0,0]`.

Offline checks, not part of the Lean proof: an independent elimination over `ℚ` gives the same
four coefficients at sampled `d`, and, added to the other families' parts, they reproduce the
survey's total coefficient of `I₁₀` (`setECoeffI10`, times `512 (d - 1)(d - 2)`).

## Main statements

* `QED.ThreeLoopE.SetECert.f3h_bridge_of_den`: at every `d` with `q(d) ≠ 0`, the projected
  combination of the `f3h` diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)` over `I₁₆, I₁₄, I₁₀, I₁₈`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert

/-! ### The LR masters and the changes of loop momenta -/

/-- For each master of the `f3h` reduction: its LR master as a corner vector of `f3c`, and the
substitution of loop momenta as a `4 × 4` integer matrix `T` acting on `(k₁, k₂, k₃, p)`
(row `u` is the image of the momentum `u`; the last row keeps `p`). -/
def f3hToLRMaps : List (List ℤ × List ℤ × List (List ℤ)) :=
  [([1, 1, 0, 0, 1, 1, 0, 0, 0], f3cLRI16,
      [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 1, 0], [0, 0, 0, 1]]),
    ([0, 1, 1, 0, 1, 1, 0, 0, 0], f3cLRI14,
      [[-1, 0, -1, 2], [1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, 1]]),
    ([1, 1, 1, 0, 1, 1, 0, 0, 0], f3cLRI10,
      [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], f3cLRI18,
      [[1, 0, 0, 0], [-1, 1, 1, 0], [-1, 0, 1, 0], [0, 0, 0, 1]])]

/-- The LR master, as a corner vector of `f3c`, of each master of the `f3h` reduction. -/
def f3hToLR : List (List ℤ × List ℤ) := f3hToLRMaps.map fun m => (m.1, m.2.1)

/-- The determinant of the loop-momentum block of `T`. -/
def f3hDet (T : List (List ℤ)) : ℤ :=
  get2 T 0 0 * (get2 T 1 1 * get2 T 2 2 - get2 T 1 2 * get2 T 2 1)
    - get2 T 0 1 * (get2 T 1 0 * get2 T 2 2 - get2 T 1 2 * get2 T 2 0)
    + get2 T 0 2 * (get2 T 1 0 * get2 T 2 1 - get2 T 1 1 * get2 T 2 0)

/-- The propagator `D_a` of `f3h`, after the substitution `T`, is the propagator `D_b` of `f3c`:
equal quadratic forms in `(k₁, k₂, k₃, p)` and equal constants. -/
def f3hLineMaps (T : List (List ℤ)) (a b : ℕ) : Bool :=
  (List.range 4).all (fun u => (List.range 4).all fun v =>
    ((List.range 4).map fun x => ((List.range 4).map fun y =>
        get2 T x u * (get2 (f3h.quad.getD a []) x y + get2 (f3h.quad.getD a []) y x)
          * get2 T y v).sum).sum
      == get2 (f3c.quad.getD b []) u v + get2 (f3c.quad.getD b []) v u) &&
    f3h.const.getD a 0 == f3c.const.getD b 0

/-- The lines of a corner vector. -/
def f3hLines (ν : List ℤ) : List ℕ := (List.range 9).filter fun a => ν.getD a 0 == 1

/-- The substitution `T` is unimodular, fixes `p` and carries the lines of the `f3h` corner `ν`
one for one onto the lines of the `f3c` corner `μ`. -/
def f3hMapOk (ν μ : List ℤ) (T : List (List ℤ)) : Bool :=
  (f3hDet T == 1 || f3hDet T == -1) && T.getD 3 [] == [0, 0, 0, 1] &&
    (ν.all fun x => x == 0 || x == 1) && (μ.all fun x => x == 0 || x == 1) &&
    (f3hLines ν).length == (f3hLines μ).length &&
    (f3hLines ν).all (fun a => (f3hLines μ).any (f3hLineMaps T a)) &&
    (f3hLines μ).all fun b => (f3hLines ν).any fun a => f3hLineMaps T a b

/-- Every substitution of `f3hToLRMaps` carries its `f3h` corner integrand onto the `f3c` corner
integrand of its LR master. -/
theorem f3hToLRMaps_check : f3hToLRMaps.all (fun m => f3hMapOk m.1 m.2.1 m.2.2) = true := by
  decide +kernel

/-! ### The basis change -/

/-- The cross-family relabellings: the value of each `f3h` master is that of its LR master in
`f3c`. -/
def f3hCrossHold {K : Type*} [Field K] (I : (Fin f3h.nProp → ℤ) → K → K)
    (J : (Fin f3c.nProp → ℤ) → K → K) (d : K) : Prop :=
  ∀ p ∈ f3hToLR, I (toVec f3h.nProp p.1) d = J (toVec f3c.nProp p.2) d

/-- The `f3h` coefficients on the LR masters of `f3c` (numerators over `f3hDen`). -/
noncomputable def f3hBridgeLR : List (List ℤ × Poly) :=
  f3hMasters.map fun m => ((f3hToLR.lookup m.1).getD m.1, m.2)

/-- The LR masters of `f3hBridgeLR`, in order. -/
theorem f3hBridgeLR_masters :
    f3hBridgeLR.map Prod.fst = [f3cLRI16, f3cLRI14, f3cLRI10, f3cLRI18] := by
  decide +kernel

theorem f3hToLR_mem : ∀ m ∈ f3hMasters, (m.1, (f3hToLR.lookup m.1).getD m.1) ∈ f3hToLR := by
  decide +kernel

/-- **The `f3h` reduction in the Laporta-Remiddi basis.** If `q(d) ≠ 0`, `I` satisfies the IBP
relations, the scaleless sectors and the symmetry relations of `f3h` at `d`, and the values `J`
of `f3c` satisfy the cross-family relabellings, then the projected combination of the `f3h`
diagrams equals `Σⱼ (nⱼ(d) / q(d)) J(LRⱼ)` over `I₁₆, I₁₄, I₁₀, I₁₈`. -/
theorem f3h_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3hDen ≠ 0)
    (I : (Fin f3h.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3h.IBPHolds I d) (hz : f3h.ZeroSectors I d)
    (hs : ∀ e ∈ f3hSyms, f3h.SymHoldsAt I d e.1 e.2.1) (hx : f3hCrossHold I J d) :
    (f3hTarget.map fun t => Poly.eval d t.2 * I (toVec f3h.nProp t.1) d).sum =
      (f3hBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3hDen * J (toVec f3c.nProp m.1) d).sum := by
  rw [f3h_reduction_of_den d hq I hI hz hs, f3hBridgeLR, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  simp only [Function.comp_apply]
  rw [hx _ (f3hToLR_mem m hm)]

end QED.ThreeLoopE.SetECert
