/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.IrrDim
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

/-- The three numerators of a two-loop target. -/
private noncomputable def ctTwo (M M' : LinComb) (H H' : Poly) : Poly × Poly × Poly :=
  (Poly.add (ctP M H 0) (ctP M' H' 1), Poly.add (ctP M H 1) (ctP M' H' 0), ctP M H 2)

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
private theorem ct_two {d : ℂ} (hd : Irr d) {T M T' M' : LinComb} {q q' H H' : Poly}
    {Y : Poly × Poly × Poly} (hY : Y = ctTwo M M' H H')
    (h : Poly.eval d q ≠ 0 → setETargetValue f2a T f2aVal d =
      (M.map fun m => Poly.eval d m.2 / Poly.eval d q * f2aVal (toVec f2a.nProp m.1) d).sum)
    (h' : Poly.eval d q' ≠ 0 → setETargetValue f2b T' f2bVal d =
      (M'.map fun m => Poly.eval d m.2 / Poly.eval d q' * f2bVal (toVec f2b.nProp m.1) d).sum)
    (hM : M.map Prod.fst = [[0, 0, 1, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 1, 1]])
    (hM' : M'.map Prod.fst = [[1, 1, 0, 1, 0], [0, 0, 1, 1, 0]])
    (hc : Poly.isZero (Poly.add (Poly.mul q H) (Poly.neg ctL2)) = true)
    (hc' : Poly.isZero (Poly.add (Poly.mul q' H') (Poly.neg ctL2)) = true) :
    setETargetValue f2a T f2aVal d + setETargetValue f2b T' f2bVal d =
      (Poly.eval d Y.1 * ctTTFacet.one d
        - Poly.eval d Y.2.1 * ctS0Facet.one d
        - Poly.eval d Y.2.2 * ctS3Facet.one d) / Poly.eval d ctL2 := by
  subst hY
  have hL := (ctL_ne hd).2
  rw [h (setEBridge_ne_zero d hc hL), h' (setEBridge_ne_zero d hc' hL)]
  match M, M', hM, hM' with
  | [(_, _), (_, _), (_, _)], [(_, _), (_, _)], hM, hM' =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM hM'
    obtain ⟨rfl, rfl, rfl⟩ := hM
    obtain ⟨rfl, rfl⟩ := hM'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f2aVal_TT hd,
      f2aVal_S0 hd, f2aVal_S3 hd, f2bVal_S0 hd, f2bVal_TT hd, ct_term hc hL, ct_term hc' hL, ctP,
      ctTwo, Poly.eval_add, List.getD_cons_zero, List.getD_cons_succ]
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

/-! ### The counterterm -/

/-- The value of the counterterm in the lower masters. -/
private theorem setECtDR_value {d : ℂ} (hd : Irr d)
    (hTT : ctTTFacet.one d = ctTFacet.one d * ctTFacet.one d) : setECtDR d =
      Poly.eval d setEBridgeCtNum15 / Poly.eval d setEBridgeCtDen15 *
          (ctTFacet.one d * ctS3Facet.one d)
        + Poly.eval d setEBridgeCtNum16 / Poly.eval d setEBridgeCtDen16 *
          (ctTFacet.one d * ctS0Facet.one d)
        + Poly.eval d setEBridgeCtNum18 / Poly.eval d setEBridgeCtDen18 *
          -(ctTFacet.one d * (ctTFacet.one d * ctTFacet.one d)) := by
  have hI := f1aVal_ibpHolds hd
  have hZ := f1aVal_zeroSectors hd
  have hI' := f2aVal_ibpHolds hd
  have hZ' := f2aVal_zeroSectors hd
  have vV0p : setETargetValue f1a f1aV0pTarget f1aVal d =
      -(Poly.eval d ctV0p * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aV0p_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vV1p : setETargetValue f1a f1aV1pTarget f1aVal d =
      -(Poly.eval d ctV1p * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aV1p_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vV2p : setETargetValue f1a f1aV2pTarget f1aVal d =
      -(Poly.eval d ctV2p * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aV2p_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vV0t : setETargetValue f1a f1aV0tTarget f1aVal d =
      -(Poly.eval d ctV0t * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aV0t_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vV1t : setETargetValue f1a f1aV1tTarget f1aVal d =
      -(Poly.eval d ctV1t * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aV1t_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vS0 : setETargetValue f1a f1aS0Target f1aVal d =
      -(Poly.eval d ctS0 * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aS0_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have vS1 : setETargetValue f1a f1aS1Target f1aVal d =
      -(Poly.eval d ctS1 * ctTFacet.one d) / Poly.eval d ctL1 :=
    ct_one hd _ (fun hq => f1aS1_reduction_of_den _ hq _ hI hZ) (by decide +kernel)
      (by decide +kernel)
  have wV0p := ct_two hd (Y := ctYV0p) rfl
    (fun hq => f2aV0p_reduction_of_den _ hq _ hI' hZ' (f2aVal_symHoldsAt hd (by decide +kernel)))
    (f2bV0p_value hd) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have wV1p := ct_two hd (Y := ctYV1p) rfl
    (fun hq => f2aV1p_reduction_of_den _ hq _ hI' hZ' (f2aVal_symHoldsAt hd (by decide +kernel)))
    (f2bV1p_value hd) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have wV0t := ct_two hd (Y := ctYV0t) rfl
    (fun hq => f2aV0t_reduction_of_den _ hq _ hI' hZ' (f2aVal_symHoldsAt hd (by decide +kernel)))
    (f2bV0t_value hd) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have wS0 := ct_two hd (Y := ctYS0) rfl
    (fun hq => f2aS0_reduction_of_den _ hq _ hI' hZ' (f2aVal_symHoldsAt hd (by decide +kernel)))
    (f2bS0_value hd) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hL := ctL_ne hd
  have hLL : Poly.eval d (Poly.mul ctL1 ctL2) ≠ 0 := by
    rw [Poly.eval_mul]
    exact mul_ne_zero hL.1 hL.2
  have c₁ := setEBridge_eval_eq d ct_check15
  have c₂ := setEBridge_eval_eq d ct_check16
  have c₃ := setEBridge_eval_eq d ct_check18
  simp only [ctQ, ctC, Poly.eval_mul, Poly.eval_add, Poly.eval_smul, Poly.eval_neg] at c₁ c₂ c₃
  push_cast at c₁ c₂ c₃
  unfold setECtDR
  simp only [vV0p, vV1p, vV2p, vV0t, vV1t, vS0, vS1, wV0p, wV1p, wV0t, wS0, hTT]
  exact ct_algebra hL.1 hL.2
    (setEBridge_ne_zero d (c := [252000, -706200, 802240, -495016, 183920, -42472, 5984, -472, 16])
      (by decide +kernel) hLL)
    (setEBridge_ne_zero d (c := [-134400, 338560, -332496, 171072, -50688, 8736, -816, 32])
      (by decide +kernel) hLL)
    (setEBridge_ne_zero d (c := [560, -972, 512, -108, 8]) (by decide +kernel) hLL)
    (by linear_combination c₁) (by linear_combination c₂) (by linear_combination c₃)

/-- **The counterterm of set (e) is `setEBridgeCt`**, for each `J` whose values at `I₁₅, I₁₆, I₁₈`
are the products of the lower masters. -/
theorem setECtDR_eq {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {d : ℝ} (hd : Irr d) (h : 2 < d)
    (h15 : J (toVec f3c.nProp f3cLRI15) d = ctTS3Facet.one d)
    (h16 : J (toVec f3c.nProp f3cLRI16) d = ctTS0Facet.one d)
    (h18 : J (toVec f3c.nProp f3cLRI18) d = -ctTTTFacet.one d) :
    setECtDR d = setEBridgeCt J d := by
  rw [setECtDR_value hd (ctTT_eq hd h), setEBridgeCt, h15, h16, h18, ctTS3_eq hd h, ctTS0_eq hd h,
    ctTTT_eq hd h, ctTT_eq hd h]

/-- **The counterterm at the values of three physical masters.** The values of `J` at
`I₁₅, I₁₆, I₁₈` are the only input; no value at `I₁` or `I₄` is used. -/
theorem setECtDR_eventually {l : Filter ℂ} (hl : l ≤ irrNear)
    {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h15 : ∀ᶠ ε in l, J (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI15 ε)
    (h16 : ∀ᶠ ε in l, J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε)
    (h18 : ∀ᶠ ε in l, J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε)) :
    ∀ᶠ ε in l, setECtDR (4 - 2 * ε) = setEBridgeCt J (4 - 2 * ε) := by
  have hr : ∀ᶠ ε : ℂ in irrNear, ∃ d : ℝ, 4 - 2 * ε = d ∧ Irr d ∧ 2 < d := by
    refine eventually_map.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with ε hε h1
    exact ⟨4 - 2 * ε, by push_cast; ring, fun q hq => hε ⟨q, by exact_mod_cast hq.symm⟩,
      by linarith [Set.mem_Iio.1 h1]⟩
  have hl' := hl.trans irrNear_le
  filter_upwards [h15, h16, h18, hl hr, hl' ctTS3_eq_I15, hl' ctTS0_eq_I16, hl' ctTTT_eq_I18]
    with ε e15 e16 e18 ⟨d, hε, hd, h2⟩ m15 m16 m18
  rw [hε] at e15 e16 e18 m15 m16 m18 ⊢
  exact setECtDR_eq hd h2 (e15.trans (m15 hd).symm) (e16.trans (m16 hd).symm)
    (by rw [e18, m18 hd])

/-- **The counterterm in the physical masters**, without hypotheses. -/
theorem setECtDR_eventually_masters : ∀ᶠ ε in irrNear, setECtDR (4 - 2 * ε) =
    Gamma (1 + ε) ^ 3 *
      (Poly.eval (4 - 2 * ε) setEBridgeCtNum15 / Poly.eval (4 - 2 * ε) setEBridgeCtDen15 *
          setDMasterI15 ε
        + Poly.eval (4 - 2 * ε) setEBridgeCtNum16 / Poly.eval (4 - 2 * ε) setEBridgeCtDen16 *
          setDMasterI16 ε
        - Poly.eval (4 - 2 * ε) setEBridgeCtNum18 / Poly.eval (4 - 2 * ε) setEBridgeCtDen18 *
          setDMasterI18 ε) := by
  let e (d : ℂ) : ℂ := (4 - d) / 2
  have he (ε : ℂ) : e (4 - 2 * ε) = ε := by simp only [e]; ring
  let J (n : Fin f3c.nProp → ℤ) (d : ℂ) : ℂ := Gamma (1 + e d) ^ 3 *
    if n = toVec _ f3cLRI15 then setDMasterI15 (e d)
    else if n = toVec _ f3cLRI16 then setDMasterI16 (e d) else -setDMasterI18 (e d)
  have n1 : toVec f3c.nProp f3cLRI16 ≠ toVec f3c.nProp f3cLRI15 := by decide +kernel
  have n2 : toVec f3c.nProp f3cLRI18 ≠ toVec f3c.nProp f3cLRI15 := by decide +kernel
  have n3 : toVec f3c.nProp f3cLRI18 ≠ toVec f3c.nProp f3cLRI16 := by decide +kernel
  filter_upwards [setECtDR_eventually le_rfl (J := J) (.of_forall fun ε => by simp [J, he])
    (.of_forall fun ε => by simp [J, he, n1]) (.of_forall fun ε => by simp [J, he, n2, n3])]
    with ε h
  rw [h, setEBridgeCt]
  simp only [J, he, n1, n2, n3, ite_true, ite_false]
  ring

/-- `hct` of `setEBridge_assembly` from the hypothesis `hM` of that theorem. -/
theorem setECtDR_eventually_of_masters {l : Filter ℂ} (hl : l ≤ irrNear)
    {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (hM : ∀ᶠ ε in l, SetEMasterValues setEPhysicalMasters (Gamma (1 + ε) ^ 3) J ε) :
    ∀ᶠ ε in l, setECtDR (4 - 2 * ε) = setEBridgeCt J (4 - 2 * ε) :=
  setECtDR_eventually hl (hM.mono fun _ h => h.I15) (hM.mono fun _ h => h.I16)
    (hM.mono fun _ h => h.I18)

/-- **The common filter** `ε < 0`, `4 - 2 ε` irrational. -/
theorem setECtDR_eventually_neg {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h15 : ∀ᶠ ε in irrNearNeg, J (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI15 ε)
    (h16 : ∀ᶠ ε in irrNearNeg, J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε)
    (h18 : ∀ᶠ ε in irrNearNeg, J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε)) :
    ∀ᶠ ε in irrNearNeg, setECtDR (4 - 2 * ε) = setEBridgeCt J (4 - 2 * ε) :=
  setECtDR_eventually irrNearNeg_le_irrNear h15 h16 h18

end QED.ThreeLoopE
