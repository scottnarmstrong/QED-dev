/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtMasters
public import QED.ThreeLoopE.SetEMastersPhysical
public import QED.ThreeLoopE.SetECertF1aV0p
public import QED.ThreeLoopE.SetECertF1aV1p
public import QED.ThreeLoopE.SetECertF1aV2p
public import QED.ThreeLoopE.SetECertF1aV0t
public import QED.ThreeLoopE.SetECertF1aV1t
public import QED.ThreeLoopE.SetECertF1aS0
public import QED.ThreeLoopE.SetECertF1aS1
public import QED.ThreeLoopE.SetECertF2aV0p
public import QED.ThreeLoopE.SetECertF2aV1p
public import QED.ThreeLoopE.SetECertF2aV0t
public import QED.ThreeLoopE.SetECertF2aS0

/-!
# The counterterm of set (e) and `setEBridgeCt`

`setECtDR d` is the counterterm of set (e) in dimension `d`: the third-order coefficient of
`Z F₂(x; h)` without the genuine three-loop part, with `Z` fixed by `F₁(0) = 1` and the mass
counterterm `h` by the pole condition. It is a polynomial in the values of the integrals of
`f1a`, `f2a`, `f2b`.

* `setECtDR_eq`: at every irrational `d > 2` it is `setEBridgeCt J d`, for each `J` whose three
  values at `I₁₅, I₁₆, I₁₈` are the products of the lower masters.
* `setECtDR_eventually_masters`: its value in the physical masters, without hypotheses.
* `setECtDR_eventually`: the hypothesis `hct` of `setEBridge_assembly`, from the values of `J` at
  `I₁₅, I₁₆, I₁₈` only, for every filter `l ≤ irrNear`, in particular `irrNearNeg`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.LineCont
open QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The counterterm of set (e) in dimension `d`.** Here `f₁, f₂` are the one- and two-loop
coefficients of `F₁(0)`, `s, s₂` those of the mass counterterm, `f₁', s'` the coefficients with one
mass insertion. -/
@[expose] noncomputable def setECtDR (d : ℂ) : ℂ :=
  let t₁ T := setETargetValue f1a T f1aVal d
  let t₂ T T' := setETargetValue f2a T f2aVal d + setETargetValue f2b T' f2bVal d
  let f₁ := t₁ f1aV0tTarget / 8
  let f₁' := t₁ f1aV1tTarget / 8
  let s := t₁ f1aS0Target / 2
  let s' := t₁ f1aS1Target / 2
  let f₂ := t₂ f2aV0tTarget f2bV0tTarget / 8
  let s₂ := t₂ f2aS0Target f2bS0Target / 2;
  -s * t₂ f2aV1pTarget f2bV1pTarget - f₁ * t₂ f2aV0pTarget f2bV0pTarget
    - f₂ * t₁ f1aV0pTarget - s₂ * t₁ f1aV1pTarget + s * s' * t₁ f1aV1pTarget
    + s ^ 2 * t₁ f1aV2pTarget + f₁ * s * t₁ f1aV1pTarget + (f₁ ^ 2 + s * f₁') * t₁ f1aV0pTarget

/-! ### Common denominators -/

/-- `2 (d - 3) (d - 4) (d - 5)`, the common denominator at one loop. -/
private noncomputable def ctL1 : Poly := [-120, 94, -24, 2]

/-- `8 (2 d - 7) (d - 1) (d - 3)² (d - 4)² (d - 5)²`, the common denominator at two loops. -/
private noncomputable def ctL2 : Poly :=
  [201600, -575040, 668024, -422856, 161568, -38448, 5592, -456, 16]

private theorem irr_sub_ne {d : ℂ} (hd : Irr d) (a b : ℚ) (ha : a ≠ 0 := by norm_num) :
    (a : ℂ) * d - b ≠ 0 := fun h => hd (b / a) (by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp
  linear_combination h)

/-- **The denominators do not vanish at irrational dimensions.** -/
private theorem ctL_ne {d : ℂ} (hd : Irr d) : Poly.eval d ctL1 ≠ 0 ∧ Poly.eval d ctL2 ≠ 0 := by
  have h1 := irr_sub_ne hd 1 1
  have h3 := irr_sub_ne hd 1 3
  have h4 := irr_sub_ne hd 1 4
  have h5 := irr_sub_ne hd 1 5
  have h7 := irr_sub_ne hd 2 7
  push_cast at h1 h3 h4 h5 h7
  rw [one_mul] at h1 h3 h4 h5
  rw [show Poly.eval d ctL1 = 2 * (d - 3) * (d - 4) * (d - 5) by
      simp only [ctL1, Poly.eval]; push_cast; ring,
    show Poly.eval d ctL2 = 8 * (2 * d - 7) * (d - 1) * (d - 3) ^ 2 * (d - 4) ^ 2 *
      (d - 5) ^ 2 by simp only [ctL2, Poly.eval]; push_cast; ring]
  simp [h1, h3, h4, h5, h7]

/-- The numerator of the `i`-th master of a certificate, over the denominator `den · H`. -/
private noncomputable def ctP (M : LinComb) (H : Poly) (i : ℕ) : Poly :=
  Poly.mul (M.getD i ([], [])).2 H

/-- One master value over the common denominator. -/
private theorem ct_term {d : ℂ} {p q H L : Poly}
    (hc : Poly.isZero (Poly.add (Poly.mul q H) (Poly.neg L)) = true) (hL : Poly.eval d L ≠ 0) :
    Poly.eval d p / Poly.eval d q = Poly.eval d (Poly.mul p H) / Poly.eval d L := by
  rw [Poly.eval_mul, eq_div_iff hL, setEBridge_div_mul d hc hL]

/-- A one-loop target over the common denominator. -/
private theorem ct_one {d : ℂ} (hd : Irr d) {T M : LinComb} {q : Poly} (H : Poly)
    (h : Poly.eval d q ≠ 0 → setETargetValue f1a T f1aVal d =
      (M.map fun m => Poly.eval d m.2 / Poly.eval d q * f1aVal (toVec f1a.nProp m.1) d).sum)
    (hM : M.map Prod.fst = [[0, 1]])
    (hc : Poly.isZero (Poly.add (Poly.mul q H) (Poly.neg ctL1)) = true) :
    setETargetValue f1a T f1aVal d =
      -(Poly.eval d (ctP M H 0) * ctTFacet.one d) / Poly.eval d ctL1 := by
  have hL := (ctL_ne hd).1
  rw [h (setEBridge_ne_zero d hc hL)]
  match M, hM with
  | [(_, p)], hM =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM
    subst hM
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f1aVal_T hd,
      ct_term hc hL, ctP, List.getD_cons_zero]
    ring

/-- A two-loop target of `f2a` and `f2b` over the common denominator. -/
private theorem ct_two {d : ℂ} (hd : Irr d) {T M T' M' : LinComb} {q q' : Poly} (H H' : Poly)
    (h : Poly.eval d q ≠ 0 → setETargetValue f2a T f2aVal d =
      (M.map fun m => Poly.eval d m.2 / Poly.eval d q * f2aVal (toVec f2a.nProp m.1) d).sum)
    (h' : Poly.eval d q' ≠ 0 → setETargetValue f2b T' f2bVal d =
      (M'.map fun m => Poly.eval d m.2 / Poly.eval d q' * f2bVal (toVec f2b.nProp m.1) d).sum)
    (hM : M.map Prod.fst = [[0, 0, 1, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 1, 1]])
    (hM' : M'.map Prod.fst = [[1, 1, 0, 1, 0], [0, 0, 1, 1, 0]])
    (hc : Poly.isZero (Poly.add (Poly.mul q H) (Poly.neg ctL2)) = true)
    (hc' : Poly.isZero (Poly.add (Poly.mul q' H') (Poly.neg ctL2)) = true) :
    setETargetValue f2a T f2aVal d + setETargetValue f2b T' f2bVal d =
      ((Poly.eval d (ctP M H 0) + Poly.eval d (ctP M' H' 1)) * ctTTFacet.one d
        - (Poly.eval d (ctP M H 1) + Poly.eval d (ctP M' H' 0)) * ctS0Facet.one d
        - Poly.eval d (ctP M H 2) * ctS3Facet.one d) / Poly.eval d ctL2 := by
  have hL := (ctL_ne hd).2
  rw [h (setEBridge_ne_zero d hc hL), h' (setEBridge_ne_zero d hc' hL)]
  match M, M', hM, hM' with
  | [(_, _), (_, _), (_, _)], [(_, _), (_, _)], hM, hM' =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM hM'
    obtain ⟨rfl, rfl, rfl⟩ := hM
    obtain ⟨rfl, rfl⟩ := hM'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f2aVal_TT hd,
      f2aVal_S0 hd, f2aVal_S3 hd, f2bVal_S0 hd, f2bVal_TT hd, ct_term hc hL, ct_term hc' hL, ctP,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

/-! ### The final identity -/

/-! The numerators of the seven one-loop targets, and of the four two-loop targets on the masters
`TT`, `S0`, `S3`. -/

private noncomputable def ctV0p : Poly := ctP f1aV0pMasters [40, -18, 2] 0
private noncomputable def ctV1p : Poly := ctP f1aV1pMasters [-120, 94, -24, 2] 0
private noncomputable def ctV2p : Poly := ctP f1aV2pMasters [2] 0
private noncomputable def ctV0t : Poly := ctP f1aV0tMasters [-10, 2] 0
private noncomputable def ctV1t : Poly := ctP f1aV1tMasters [2] 0
private noncomputable def ctS0 : Poly := ctP f1aS0Masters [40, -18, 2] 0
private noncomputable def ctS1 : Poly := ctP f1aS1Masters [-5, 1] 0

/-- The three numerators of a two-loop target. -/
private noncomputable def ctTwo (M M' : LinComb) (H H' : Poly) : Poly × Poly × Poly :=
  (Poly.add (ctP M H 0) (ctP M' H' 1), Poly.add (ctP M H 1) (ctP M' H' 0), ctP M H 2)

private noncomputable def ctYV0p : Poly × Poly × Poly :=
  ctTwo f2aV0pMasters f2bV0pMasters [-100, 140, -44, 4]
    [-800, 520, -112, 8]
private noncomputable def ctYV1p : Poly × Poly × Poly :=
  ctTwo f2aV1pMasters f2bV1pMasters [7, -9, 2]
    [-1120, 824, -200, 16]
private noncomputable def ctYV0t : Poly × Poly × Poly :=
  ctTwo f2aV0tMasters f2bV0tMasters [-1, 1]
    [-80, 116, -40, 4]
private noncomputable def ctYS0 : Poly × Poly × Poly :=
  ctTwo f2aS0Masters f2bS0Masters [-25, 35, -11, 1]
    [-300, 595, -402, 124, -18, 1]

/-- `32 s y₁ + 8 f y₀ + 8 x₀ y₂ + 32 x₁ y₃`, linear in the two-loop numerators. -/
private noncomputable def ctQ (y₀ y₁ y₂ y₃ : Poly) : Poly :=
  Poly.add (Poly.add (Poly.smul 32 (Poly.mul ctS0 y₁)) (Poly.smul 8 (Poly.mul ctV0t y₀)))
    (Poly.add (Poly.smul 8 (Poly.mul ctV0p y₂)) (Poly.smul 32 (Poly.mul ctV1p y₃)))

/-- The cubic part in the one-loop numerators. -/
private noncomputable def ctC : Poly :=
  Poly.add (Poly.add (Poly.smul 16 (Poly.mul (Poly.mul ctS0 ctS1) ctV1p))
    (Poly.smul 16 (Poly.mul (Poly.mul ctS0 ctS0) ctV2p)))
    (Poly.add (Poly.smul 4 (Poly.mul (Poly.mul ctV0t ctS0) ctV1p))
      (Poly.add (Poly.mul (Poly.mul ctV0t ctV0t) ctV0p)
        (Poly.smul 4 (Poly.mul (Poly.mul ctS0 ctV1t) ctV0p))))

/-! The three identities of integer polynomials. -/

private theorem ct_check15 : Poly.isZero (Poly.add (Poly.mul setEBridgeCtDen15
    (ctQ ctYV0p.2.2 ctYV1p.2.2 ctYV0t.2.2 ctYS0.2.2)) (Poly.neg
      (Poly.smul (-64) (Poly.mul (Poly.mul ctL1 ctL2) setEBridgeCtNum15)))) = true := by
  decide +kernel

private theorem ct_check16 : Poly.isZero (Poly.add (Poly.mul setEBridgeCtDen16
    (ctQ ctYV0p.2.1 ctYV1p.2.1 ctYV0t.2.1 ctYS0.2.1)) (Poly.neg
      (Poly.smul (-64) (Poly.mul (Poly.mul ctL1 ctL2) setEBridgeCtNum16)))) = true := by
  decide +kernel

private theorem ct_check18 : Poly.isZero (Poly.add (Poly.mul setEBridgeCtDen18
    (Poly.add (Poly.mul (Poly.mul ctL1 ctL1) (ctQ ctYV0p.1 ctYV1p.1 ctYV0t.1 ctYS0.1))
      (Poly.neg (Poly.mul ctL2 ctC)))) (Poly.neg (Poly.smul (-64)
        (Poly.mul (Poly.mul (Poly.mul (Poly.mul ctL1 ctL1) ctL1) ctL2) setEBridgeCtNum18)))) =
    true := by
  decide +kernel

/-- The identity in the field, from the three identities of the coefficients. -/
private theorem ct_algebra {t u v A B x₀ x₁ x₂ f f' s s' a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃
    n₁ m₁ n₂ m₂ n₃ m₃ : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (h₃ : m₃ ≠ 0)
    (e₁ : m₁ * (32 * s * c₁ + 8 * f * c₀ + 8 * x₀ * c₂ + 32 * x₁ * c₃) = -64 * A * B * n₁)
    (e₂ : m₂ * (32 * s * b₁ + 8 * f * b₀ + 8 * x₀ * b₂ + 32 * x₁ * b₃) = -64 * A * B * n₂)
    (e₃ : m₃ * (A ^ 2 * (32 * s * a₁ + 8 * f * a₀ + 8 * x₀ * a₂ + 32 * x₁ * a₃) -
      B * (16 * s * s' * x₁ + 16 * s ^ 2 * x₂ + 4 * f * s * x₁ + f ^ 2 * x₀ + 4 * s * f' * x₀)) =
        -64 * A ^ 3 * B * n₃) :
    -(-(s * t) / A / 2) * ((a₁ * (t * t) - b₁ * u - c₁ * v) / B)
      - -(f * t) / A / 8 * ((a₀ * (t * t) - b₀ * u - c₀ * v) / B)
      - (a₂ * (t * t) - b₂ * u - c₂ * v) / B / 8 * (-(x₀ * t) / A)
      - (a₃ * (t * t) - b₃ * u - c₃ * v) / B / 2 * (-(x₁ * t) / A)
      + -(s * t) / A / 2 * (-(s' * t) / A / 2) * (-(x₁ * t) / A)
      + (-(s * t) / A / 2) ^ 2 * (-(x₂ * t) / A)
      + -(f * t) / A / 8 * (-(s * t) / A / 2) * (-(x₁ * t) / A)
      + ((-(f * t) / A / 8) ^ 2 + -(s * t) / A / 2 * (-(f' * t) / A / 8)) * (-(x₀ * t) / A) =
    n₁ / m₁ * (t * v) + n₂ / m₂ * (t * u) + n₃ / m₃ * -(t * (t * t)) := by
  have k₁ : n₁ / m₁ = (32 * s * c₁ + 8 * f * c₀ + 8 * x₀ * c₂ + 32 * x₁ * c₃) / (-64 * A * B) := by
    rw [div_eq_div_iff h₁ (by simp [hA, hB])]; linear_combination -e₁
  have k₂ : n₂ / m₂ = (32 * s * b₁ + 8 * f * b₀ + 8 * x₀ * b₂ + 32 * x₁ * b₃) / (-64 * A * B) := by
    rw [div_eq_div_iff h₂ (by simp [hA, hB])]; linear_combination -e₂
  have k₃ : n₃ / m₃ = (A ^ 2 * (32 * s * a₁ + 8 * f * a₀ + 8 * x₀ * a₂ + 32 * x₁ * a₃) -
      B * (16 * s * s' * x₁ + 16 * s ^ 2 * x₂ + 4 * f * s * x₁ + f ^ 2 * x₀ + 4 * s * f' * x₀)) /
        (-64 * A ^ 3 * B) := by
    rw [div_eq_div_iff h₃ (by simp [hA, hB])]; linear_combination -e₃
  rw [k₁, k₂, k₃]
  field_simp
  ring

end QED.ThreeLoopE
