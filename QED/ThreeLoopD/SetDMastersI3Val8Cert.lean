/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8Sym
public import QED.ThreeLoopD.SetDMastersI3CertWire

/-!
# The dotted I3 reduction for the continued values

Every seed and scaleless label of the dotted certificate lies on the last face.
Its symmetry pairs also occur in the full certificate. This yields the five-master
dotted reduction directly for the continued values.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD.SetDCertI3

open QED.ThreeLoopD.SetDCert (lbl)

private theorem seedList_face8_I3 :
    (seedList sdBlocks).all (fun s =>
      intNonpos ((digL sdCtx.B sdCtx.o lbl.nProp s.2.2).getD 8 0)) = true := by
  decide +kernel

private theorem zeroLabs_face8_I3 :
    (zeroLabs sdCtx 4 sdBlocks).all (fun z =>
      intNonpos ((digL sdCtx.B sdCtx.o lbl.nProp z).getD 8 0)) = true := by
  decide +kernel

private def symEndpoints8 (e : List ℕ × List ℤ × Poly) : List ℤ × List ℤ :=
  (e.2.1, permLabel e.1 e.2.1)

private theorem sdSyms_I3_routes :
    sdSyms.all (fun e => SetDCertFull.sdSyms.any fun f =>
      decide (symEndpoints8 e = symEndpoints8 f ∨
        symEndpoints8 e = (symEndpoints8 f).swap)) = true := by
  decide +kernel

/-- Each symmetry at a dotted-certificate label is an unordered pair of the full certificate. -/
theorem sdSyms_val8_I3 {d : ℂ} (hd : Irr d) :
    ∀ e ∈ sdSyms, lbl.SymHoldsAt val8 d e.1 e.2.1 := by
  intro e he
  have H := List.all_eq_true.mp sdSyms_I3_routes e he
  simp only [List.any_eq_true, decide_eq_true_eq] at H
  obtain ⟨f, hf, heq⟩ := H
  have hf' := SetDCertFull.sdSyms_val8 hd f hf
  unfold symEndpoints8 at heq
  unfold Family.SymHoldsAt at hf' ⊢
  rcases heq with heq | heq
  · have h1 := congrArg (fun p : List ℤ × List ℤ => p.1) heq
    have h2 := congrArg (fun p : List ℤ × List ℤ => p.2) heq
    change val8 (toVec 9 (permLabel e.1 e.2.1)) d = val8 (toVec 9 e.2.1) d
    dsimp only [Prod.swap] at h1 h2
    rw [h2, h1]
    exact hf'
  · have h1 := congrArg (fun p : List ℤ × List ℤ => p.1) heq
    have h2 := congrArg (fun p : List ℤ × List ℤ => p.2) heq
    change val8 (toVec 9 (permLabel e.1 e.2.1)) d = val8 (toVec 9 e.2.1) d
    dsimp only [Prod.swap] at h1 h2
    rw [h2, h1]
    exact hf'.symm

/-- The denominator of the dotted certificate has only rational roots. -/
theorem sdDen_I3_ne_of_irr {d : ℂ} (hd : Irr d) : Poly.eval d sdDen ≠ 0 := by
  have h : Poly.eval d sdDen = 1024 * (d - 4) ^ 2 * (d - 3) ^ 2 * (2 * d - 7) * (2 * d - 5) := by
    simp only [sdDen, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero]
    push_cast
    ring
  have hlin (q : ℚ) : 2 * d - (2 * q : ℚ) ≠ 0 := by
    intro he
    apply hd q
    push_cast at he
    linear_combination he / 2
  rw [h]
  have h4 : d - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd 4)
  have h3 : d - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd 3)
  have h7 : 2 * d - 7 ≠ 0 := fun h => hlin (7 / 2) (by push_cast; linear_combination h)
  have h5 : 2 * d - 5 ≠ 0 := fun h => hlin (5 / 2) (by push_cast; linear_combination h)
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h4)) (pow_ne_zero _ h3)) h7) h5

/-- The dotted reduction at irrational dimensions for the continued values on the last face. -/
theorem i3_reduction_val8 {d : ℂ} (hd : Irr d) :
    (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum =
      (sdMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec lbl.nProp m.1) d).sum := by
  have hI : ∀ s ∈ seedList sdBlocks,
      lbl.IBPHoldsAt val8 d s.1 s.2.1 (decodeVec lbl.nProp sdCtx.B sdCtx.o s.2.2) := by
    intro s hs
    obtain ⟨hi, hj⟩ := seedList_lt (F := lbl) (C := sdCtx) (P := 4) (qe := sdQE)
      (Yb := sdYb) (nf := sdNF) (zs := sdZS) sdBlocks_ok s hs
    rw [decodeVec_eq_toVec_digL]
    exact ibpHoldsAt_val8 hd hi hj _
      (nonpos_of_intNonpos (List.all_eq_true.mp seedList_face8_I3 s hs))
  have hz : ∀ z ∈ zeroLabs sdCtx 4 sdBlocks,
      val8 (decodeVec lbl.nProp sdCtx.B sdCtx.o z) d = 0 := by
    intro z hz
    obtain ⟨S, hS, hν⟩ := zeroLabs_sector (F := lbl) (C := sdCtx) (P := 4) (qe := sdQE)
      (Yb := sdYb) (nf := sdNF) (zs := sdZS) sdZS_eq sdBlocks_ok z hz
    refine val8_zero_of_sector hd hS _ hν ?_
    rw [decodeVec_eq_toVec_digL]
    exact nonpos_of_intNonpos (List.all_eq_true.mp zeroLabs_face8_I3 z hz)
  have h := gcert_reduction_at (P := 4) (den := sdDen) (T := sdTarget) (Ms := sdMs)
    (tl := sdTargetL) (ml := sdMsL) (zs := sdZS) (Yb := sdYb) sdMT_ok sdFac_ok sdBlocks_ok
    sdClaim_range sdTargetL_lt sdMsL_lt sdBound sd_parts val8 d hI hz (sdDen_I3_ne_of_irr hd)
  have hc := congrArg (LinComb.eval (fun l => val8 (toVec lbl.nProp l) d) d) sdMs_comb
  rw [LinComb.eval_ofTerms, eval_append, LinComb.eval_smul, eval_append,
    eval_symTerms val8 d sdSyms (sdSyms_val8_I3 hd)] at hc
  simp only [LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil] at hc
  rw [h, sum_div_eq val8 d _ sdMs, sum_div_eq val8 d _ sdMasters]
  congr 1
  push_cast at hc
  linear_combination hc

end QED.ThreeLoopD.SetDCertI3
