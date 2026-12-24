/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeValues
public import QED.ThreeLoopE.SetEF3cJSym

/-!
# The reduction and the bridge of `f3c` for its value function

All seeds of the three certificates of `f3c` have nonpositive ninth or third power, where the
relations hold for `f3cJ`. So the bridge of `f3c` holds for `f3cJ`.

* `f3cJ_reduction`: the reduction of the target of `f3c` to the masters of its certificate.
* `f3cJ_bridge`: the bridge to the Laporta-Remiddi masters, the field `eC` of `SetEBridgeEqs`.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.F3cJet
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The check that every seed of the blocks has nonpositive ninth or third power. -/
private noncomputable def seedsEither (bs : List GBlock) : Bool :=
  (seedList bs).all fun s => offOk 9 10 4 [8] s.2.2 || offOk 9 10 4 [2] s.2.2

private theorem seedsEither_append (a b : List GBlock) :
    seedsEither (a ++ b) = (seedsEither a && seedsEither b) := by
  simp only [seedsEither, seedList, List.flatMap_append, List.all_append]

private theorem offC0 : seedsEither f3cB0 = true := by decide +kernel

private theorem offC1 : seedsEither f3cB1 = true := by decide +kernel

private theorem offC2 : seedsEither f3cB2 = true := by decide +kernel

private theorem offC3 : seedsEither f3cB3 = true := by decide +kernel

private theorem offC4 : seedsEither f3cB4 = true := by decide +kernel

private theorem offC5 : seedsEither f3cB5 = true := by decide +kernel

private theorem offC6 : seedsEither f3cB6 = true := by decide +kernel

private theorem offC7 : seedsEither f3cB7 = true := by decide +kernel

private theorem offC8 : seedsEither f3cB8 = true := by decide +kernel

private theorem offC9 : seedsEither f3cB9 = true := by decide +kernel

private theorem offC10 : seedsEither f3cB10 = true := by decide +kernel

private theorem offC11 : seedsEither f3cB11 = true := by decide +kernel

private theorem offC12 : seedsEither f3cB12 = true := by decide +kernel

private theorem offC13 : seedsEither f3cB13 = true := by decide +kernel

private theorem offC14 : seedsEither f3cB14 = true := by decide +kernel

private theorem offC15 : seedsEither f3cB15 = true := by decide +kernel

private theorem offC16 : seedsEither f3cB16 = true := by decide +kernel

private theorem offC17 : seedsEither f3cB17 = true := by decide +kernel

private theorem offC18 : seedsEither f3cB18 = true := by decide +kernel

private theorem offC19 : seedsEither f3cB19 = true := by decide +kernel

private theorem offC20 : seedsEither f3cB20 = true := by decide +kernel

private theorem offC21 : seedsEither f3cB21 = true := by decide +kernel

private theorem offC22 : seedsEither f3cB22 = true := by decide +kernel

private theorem offC23 : seedsEither f3cB23 = true := by decide +kernel

private theorem offC24 : seedsEither f3cB24 = true := by decide +kernel

private theorem offC25 : seedsEither f3cB25 = true := by decide +kernel

private theorem offC26 : seedsEither f3cB26 = true := by decide +kernel

private theorem offC27 : seedsEither f3cB27 = true := by decide +kernel

private theorem offC28 : seedsEither f3cB28 = true := by decide +kernel

private theorem offC29 : seedsEither f3cB29 = true := by decide +kernel

private theorem offC30 : seedsEither f3cB30 = true := by decide +kernel

private theorem offC31 : seedsEither f3cB31 = true := by decide +kernel

private theorem offC32 : seedsEither f3cB32 = true := by decide +kernel

private theorem offC33 : seedsEither f3cB33 = true := by decide +kernel

private theorem offC34 : seedsEither f3cB34 = true := by decide +kernel

private theorem offC35 : seedsEither f3cB35 = true := by decide +kernel

private theorem offC36 : seedsEither f3cB36 = true := by decide +kernel

private theorem offC37 : seedsEither f3cB37 = true := by decide +kernel

private theorem offC38 : seedsEither f3cB38 = true := by decide +kernel

private theorem offC39 : seedsEither f3cB39 = true := by decide +kernel

private theorem offC40 : seedsEither f3cB40 = true := by decide +kernel

private theorem offC41 : seedsEither f3cB41 = true := by decide +kernel

private theorem offC42 : seedsEither f3cB42 = true := by decide +kernel

private theorem offC43 : seedsEither f3cB43 = true := by decide +kernel

private theorem offC44 : seedsEither f3cB44 = true := by decide +kernel

private theorem offC45 : seedsEither f3cB45 = true := by decide +kernel

private theorem offC46 : seedsEither f3cB46 = true := by decide +kernel

private theorem offC47 : seedsEither f3cB47 = true := by decide +kernel

private theorem offC48 : seedsEither f3cB48 = true := by decide +kernel

private theorem offC49 : seedsEither f3cB49 = true := by decide +kernel

private theorem offC50 : seedsEither f3cB50 = true := by decide +kernel

private theorem offC51 : seedsEither f3cB51 = true := by decide +kernel

private theorem offC52 : seedsEither f3cB52 = true := by decide +kernel

private theorem offC53 : seedsEither f3cB53 = true := by decide +kernel

private theorem offC54 : seedsEither f3cB54 = true := by decide +kernel

private theorem offC55 : seedsEither f3cB55 = true := by decide +kernel

private theorem offC56 : seedsEither f3cB56 = true := by decide +kernel

private theorem offC57 : seedsEither f3cB57 = true := by decide +kernel

private theorem offC58 : seedsEither f3cB58 = true := by decide +kernel

private theorem offC59 : seedsEither f3cB59 = true := by decide +kernel

private theorem offC60 : seedsEither f3cB60 = true := by decide +kernel

private theorem offC61 : seedsEither f3cB61 = true := by decide +kernel

private theorem offC62 : seedsEither f3cB62 = true := by decide +kernel

private theorem offC63 : seedsEither f3cB63 = true := by decide +kernel

private theorem offC64 : seedsEither f3cB64 = true := by decide +kernel

private theorem offI0 : seedsEither f3cI1B0 = true := by decide +kernel

private theorem offI1 : seedsEither f3cI1B1 = true := by decide +kernel

private theorem offI2 : seedsEither f3cI1B2 = true := by decide +kernel

private theorem offI3 : seedsEither f3cI1B3 = true := by decide +kernel

private theorem offI4 : seedsEither f3cI1B4 = true := by decide +kernel

private theorem offI5 : seedsEither f3cI1B5 = true := by decide +kernel

private theorem offI6 : seedsEither f3cI1B6 = true := by decide +kernel

private theorem offI7 : seedsEither f3cI1B7 = true := by decide +kernel

private theorem offI8 : seedsEither f3cI1B8 = true := by decide +kernel

private theorem offI9 : seedsEither f3cI1B9 = true := by decide +kernel

private theorem offI10 : seedsEither f3cI1B10 = true := by decide +kernel

private theorem seeds_off : seedsEither f3cBlocks = true := by
  simp only [f3cBlocks, rApp_eq, seedsEither_append, Bool.and_self,
    offC0, offC1, offC2, offC3, offC4, offC5, offC6, offC7, offC8, offC9, offC10, offC11, offC12,
    offC13, offC14, offC15, offC16, offC17, offC18, offC19, offC20, offC21, offC22, offC23, offC24,
    offC25, offC26, offC27, offC28, offC29, offC30, offC31, offC32, offC33, offC34, offC35, offC36,
    offC37, offC38, offC39, offC40, offC41, offC42, offC43, offC44, offC45, offC46, offC47, offC48,
    offC49, offC50, offC51, offC52, offC53, offC54, offC55, offC56, offC57, offC58, offC59, offC60,
    offC61, offC62, offC63, offC64]

private theorem seeds_offI1 : seedsEither f3cI1Blocks = true := by
  simp only [f3cI1Blocks, rApp_eq, seedsEither_append, Bool.and_self,
    offI0, offI1, offI2, offI3, offI4, offI5, offI6, offI7, offI8, offI9, offI10]

private theorem seeds_offX : seedsEither f3cXBlocks = true := by decide +kernel

private theorem f3cJ_zeroSectors {d : ℂ} (hd : Irr d) : f3c.ZeroSectors f3cJ d :=
  fun _ hS _ hν => f3cJ_eq_zero hS hν hd

/-- The local hypotheses of the three certificates. -/
private theorem f3cJ_seeds {bs : List GBlock} {p qe Yb : ℕ} {nf : List ℕ}
    {zs : List (List (ℕ × ℕ))} {C : Ctx}
    (hblk : bs.all (GBlock.ok C f3c.nLoop f3c.nMom f3c.nProp p qe Yb nf zs) = true)
    (hs : seedsEither bs = true) {d : ℂ} (hd : Irr d) :
    ∀ s ∈ seedList bs, f3c.IBPHoldsAt f3cJ d s.1 s.2.1 (decodeVec f3c.nProp 10 4 s.2.2) := by
  intro s hm
  obtain ⟨hi, hj⟩ := seedList_lt hblk s hm
  have hv (b : Fin 9) (h : offOk 9 10 4 [(b : ℕ)] s.2.2 = true) :
      vecGet (decodeVec f3c.nProp 10 4 s.2.2) b ≤ 0 := by
    have h0 := nonpos_of_intNonpos (List.all_eq_true.1 h b (List.mem_singleton.2 rfl))
    change vecGet (decodeVec 9 10 4 s.2.2) b ≤ 0
    rw [decodeVec_eq_toVec_digL]
    simpa [vecGet, toVec] using h0
  exact f3cJ_ibpHoldsAt hi hj
    ((Bool.or_eq_true _ _ ▸ List.all_eq_true.1 hs s hm).imp (hv 8) (hv 2)) hd

private theorem f3cJ_zeros {bs : List GBlock} {p qe Yb : ℕ} {nf : List ℕ}
    {zs : List (List (ℕ × ℕ))} {C : Ctx}
    (hzs : zs = f3c.zeroSectors.map fun S => S.map fun a => (a, C.B ^ a))
    (hblk : bs.all (GBlock.ok C f3c.nLoop f3c.nMom f3c.nProp p qe Yb nf zs) = true) {d : ℂ}
    (hd : Irr d) : ∀ l ∈ zeroLabs C p bs, f3cJ (decodeVec f3c.nProp C.B C.o l) d = 0 := fun l hl =>
  let ⟨_, hS, h⟩ := zeroLabs_sector hzs hblk l hl
  f3cJ_eq_zero hS h hd

/-- **The reduction of `f3c` for its value function.** -/
theorem f3cJ_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3cDen ≠ 0) :
    (f3cTarget.map fun t => Poly.eval d t.2 * f3cJ (toVec f3c.nProp t.1) d).sum =
      (f3cMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cDen * f3cJ (toVec f3c.nProp m.1) d).sum :=
  gcert_reduction_at (P := 32) (den := f3cDen) (T := f3cTarget) (Ms := f3cMasters)
    (tl := f3cTargetL) (ml := f3cMastersL) (zs := f3cZS) (Yb := f3cYb) f3cMT_ok f3cFac_ok
    f3cBlocks_ok f3cClaim_range f3cTargetL_lt f3cMastersL_lt f3cBound f3c_parts f3cJ d
    (f3cJ_seeds (C := f3cCtx) f3cBlocks_ok seeds_off hd) (f3cJ_zeros f3cZS_eq f3cBlocks_ok hd) hq

private theorem reductionI1 {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3cI1Den ≠ 0) :
    (f3cI1Target.map fun t => Poly.eval d t.2 * f3cJ (toVec f3c.nProp t.1) d).sum =
      (f3cI1Masters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cI1Den * f3cJ (toVec f3c.nProp m.1) d).sum :=
  gcert_reduction_at (P := 32) (den := f3cI1Den) (T := f3cI1Target) (Ms := f3cI1Masters)
    (tl := f3cI1TargetL) (ml := f3cI1MastersL) (zs := f3cI1ZS) (Yb := f3cI1Yb) f3cI1MT_ok
    f3cI1Fac_ok f3cI1Blocks_ok f3cI1Claim_range f3cI1TargetL_lt f3cI1MastersL_lt f3cI1Bound
    f3cI1_parts f3cJ d (f3cJ_seeds (C := f3cI1Ctx) f3cI1Blocks_ok seeds_offI1 hd)
    (f3cJ_zeros f3cI1ZS_eq f3cI1Blocks_ok hd) hq

/-- The reduction of the sector-92 numerators for the value function of `f3c`. -/
theorem f3cJ_reductionX {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3cXDen ≠ 0) :
    (f3cXTarget.map fun t => Poly.eval d t.2 * f3cJ (toVec f3c.nProp t.1) d).sum =
      (f3cXMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cXDen * f3cJ (toVec f3c.nProp m.1) d).sum :=
  gcert_reduction_at (P := 1) (den := f3cXDen) (T := f3cXTarget) (Ms := f3cXMasters)
    (tl := f3cXTargetL) (ml := f3cXMastersL) (zs := f3cXZS) (Yb := f3cXYb) f3cXMT_ok
    f3cXFac_ok f3cXBlocks_ok f3cXClaim_range f3cXTargetL_lt f3cXMastersL_lt f3cXBound
    f3cX_parts f3cJ d (f3cJ_seeds (C := f3cXCtx) f3cXBlocks_ok seeds_offX hd)
    (f3cJ_zeros f3cXZS_eq f3cXBlocks_ok hd) hq

/-- **The bridge of `f3c` for its value function.** `hn` is the relation of the numerator master. -/
theorem f3cJ_bridge {d : ℂ} (hd : Irr d) (hQ : Poly.eval d f3cBridgeQ ≠ 0)
    (hn : f3cSymNHolds f3cJ d) :
    setETargetValue f3c f3cTarget f3cJ d = setEBridgeRhs f3cBridgeLR f3cBridgeDen f3cJ d +
      Poly.eval d f3cBridgeI1 / Poly.eval d f3cBridgeDen * f3cLRI1 f3cJ d := by
  rw [setETargetValue, setEBridgeRhs]
  set J : List ℤ → ℂ := fun l => f3cJ (toVec f3c.nProp l) d with hJ
  simp only [f3cBridgeQ, f3cBridgeDen, Poly.eval_mul, mul_ne_zero_iff] at hQ
  obtain ⟨⟨hq, ha⟩, hq1, hqx⟩ := hQ
  have hr : ∀ r ∈ f3cBridgeRels, LinComb.eval J d r.1 = 0 := by
    intro r hr
    simp only [f3cBridgeRels, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | rfl | rfl | ⟨⟨⟨σ, ν⟩, μ⟩, hp, rfl⟩
    · exact eval_combo_of_reduction J d _ _ _ hq1 (reductionI1 hd hq1)
    · exact eval_combo_of_reduction J d _ _ _ hqx (f3cJ_reductionX hd hqx)
    · exact f3cRelN_eval (f3cJ_zeroSectors hd) hn
    · exact symRel_eval (f3cJ_symsHold hd _ (List.of_mem_zip hp).1)
  have hc := eval_eq_zero_of_bridgeCheck J d f3cBridge_check hr
  rw [f3cBridgeClaim, LinComb.eval_eq_sum, List.map_append, List.map_append, List.sum_append,
    List.sum_append, ← LinComb.eval_eq_sum, ← LinComb.eval_eq_sum, ← LinComb.eval_eq_sum,
    LinComb.eval_smul, LinComb.eval_smul, f3cI1Target_eval, Poly.eval_neg] at hc
  have hneg : ∀ L : LinComb,
      LinComb.eval J d (L.map fun m => (m.1, Poly.neg m.2)) = -LinComb.eval J d L := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih => simp only [List.map_cons, LinComb.eval_cons, ih, Poly.eval_neg]; ring
  rw [hneg] at hc
  have e1 : (f3cMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d f3cDen * f3cJ (toVec f3c.nProp m.1) d).sum =
      LinComb.eval J d f3cMasters / Poly.eval d f3cDen := sum_map_div_mul J d _ _
  have e2 : (f3cBridgeLR.map fun m =>
      Poly.eval d m.2 / Poly.eval d f3cBridgeDen * f3cJ (toVec f3c.nProp m.1) d).sum =
      LinComb.eval J d f3cBridgeLR / Poly.eval d f3cBridgeDen := sum_map_div_mul J d _ _
  rw [f3cJ_reduction hd hq, e1, e2, ← f3cBridgeI1_eq, Poly.eval_smul,
    f3cBridgeDen, Poly.eval_mul]
  field_simp
  linear_combination hc

end QED.ThreeLoopE
