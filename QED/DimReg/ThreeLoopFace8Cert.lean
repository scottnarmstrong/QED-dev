/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertSectorLocal
public import QED.ThreeLoopD.SetDCertFull
import Mathlib.Tactic.LinearCombination

/-!
# The full set (d) reduction with local hypotheses

`QED.ThreeLoopD.SetDCertFull.setD_reduction_at` (`QED/ThreeLoopD/SetDCertFull.lean`) consumes the
global hypotheses `IBPHolds` and `ZeroSectors` of `QED.ThreeLoopD.SetDCert.lbl`. Dimensionally
regularized values (such as the face values of `QED/DimReg/ThreeLoopVal3.lean`) satisfy the IBP
relations and the vanishing of scaleless integrals only label by label, so here the same
certificate is read through the local checker `QED.Algebra.IBPCert.Sector.gcert_reduction_at`
(`QED/Algebra/IBPCertSectorLocal.lean`). No new kernel check is run: the hypotheses are the IBP
relations at the seeds of the certificate (`sdSeeds`) and the vanishing at the labels it treats
as `0` (`sdZeros`), each of which lies in a declared scaleless sector (`sdZeros_sector`).

## Main statements

* `QED.ThreeLoopD.SetDCertFull.setD_reduction_at_local`: the conclusion of `setD_reduction_at`
  under the IBP relations at `sdSeeds`, the vanishing at `sdZeros` and the symmetry entries of
  `sdSyms`.
* `QED.ThreeLoopD.SetDCertFull.setD_reduction_local`: the same off a finite set of `d`.
-/

@[expose] public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ThreeLoopD.SetDCert

/-- The seeds `(i, j, ν)` of the full certificate: the IBP relation `(i, j)` at `ν`. -/
noncomputable def sdSeeds : List (ℕ × ℕ × List ℤ) :=
  (seedList sdBlocks).map fun s => (s.1, s.2.1, digL sdCtx.B sdCtx.o lbl.nProp s.2.2)

/-- The labels the full certificate treats as vanishing (with repetitions). -/
noncomputable def sdZeros : List (List ℤ) :=
  (zeroLabs sdCtx 16 sdBlocks).map (digL sdCtx.B sdCtx.o lbl.nProp)

theorem sdSeeds_lt : ∀ s ∈ sdSeeds, s.1 < lbl.nLoop ∧ s.2.1 < lbl.nMom := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact seedList_lt (F := lbl) (C := sdCtx) (P := 16) (qe := sdQE) (Yb := sdYb) (nf := sdNF)
    (zs := sdZS) sdBlocks_ok t ht

/-- Every label of `sdZeros` lies in a declared scaleless sector of `lbl`. -/
theorem sdZeros_sector : ∀ z ∈ sdZeros, ∃ S ∈ lbl.zeroSectors,
    ∀ a ∈ S, vecGet (toVec lbl.nProp z) a ≤ 0 := by
  intro z hz
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
  rw [← decodeVec_eq_toVec_digL]
  exact zeroLabs_sector (F := lbl) (C := sdCtx) (P := 16) (qe := sdQE) (Yb := sdYb) (nf := sdNF)
    (zs := sdZS) sdZS_eq sdBlocks_ok l hl

/-- **The full set (d) reduction at a point, with local hypotheses.** At `d` with `q(d) ≠ 0`,
for every family of values `I` satisfying the IBP relations at the seeds `sdSeeds`, vanishing
at the labels `sdZeros` and satisfying the relabelling symmetries of `sdSyms` at `d`, the target
combination `Σ tₗ(d) I(l)` equals `Σ (nⱼ(d) / q(d)) I(Mⱼ)` over the eleven masters. -/
theorem setD_reduction_at_local {K : Type*} [Field K] (I : (Fin lbl.nProp → ℤ) → K → K) (d : K)
    (hI : ∀ s ∈ sdSeeds, lbl.IBPHoldsAt I d s.1 s.2.1 (toVec lbl.nProp s.2.2))
    (hz : ∀ z ∈ sdZeros, I (toVec lbl.nProp z) d = 0)
    (hs : ∀ e ∈ sdSyms, lbl.SymHoldsAt I d e.1 e.2.1) (hq : Poly.eval d sdDen ≠ 0) :
    (sdTarget.map fun t => Poly.eval d t.2 * I (toVec lbl.nProp t.1) d).sum =
      (sdMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d sdDen * I (toVec lbl.nProp m.1) d).sum := by
  have hI' : ∀ s ∈ seedList sdBlocks,
      lbl.IBPHoldsAt I d s.1 s.2.1 (decodeVec lbl.nProp sdCtx.B sdCtx.o s.2.2) := by
    intro s hs
    rw [decodeVec_eq_toVec_digL]
    exact hI (s.1, s.2.1, digL sdCtx.B sdCtx.o lbl.nProp s.2.2) (List.mem_map.2 ⟨s, hs, rfl⟩)
  have hz' : ∀ l ∈ zeroLabs sdCtx 16 sdBlocks,
      I (decodeVec lbl.nProp sdCtx.B sdCtx.o l) d = 0 := by
    intro l hl
    rw [decodeVec_eq_toVec_digL]
    exact hz (digL sdCtx.B sdCtx.o lbl.nProp l) (List.mem_map.2 ⟨l, hl, rfl⟩)
  have h := gcert_reduction_at (P := 16) (den := sdDen) (T := sdTarget) (Ms := sdMs)
    (tl := sdTargetL) (ml := sdMsL) (zs := sdZS) (Yb := sdYb) sdMT_ok sdFac_ok sdBlocks_ok
    sdClaim_range
    sdTargetL_lt sdMsL_lt sdBound sd_parts I d hI' hz' hq
  have hc := congrArg (LinComb.eval (fun l => I (toVec lbl.nProp l) d) d) sdMs_comb
  rw [LinComb.eval_ofTerms, eval_append, LinComb.eval_smul, eval_append,
    eval_symTerms I d sdSyms hs] at hc
  simp only [LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil] at hc
  rw [h, sum_div_eq, sum_div_eq]
  congr 1
  push_cast at hc
  linear_combination hc

/-- **The full set (d) reduction with local hypotheses.** Off a finite set of dimensions `d`,
`q(d) ≠ 0` and, for every family of values `I` satisfying the IBP relations at `sdSeeds`,
vanishing at `sdZeros` and satisfying the symmetries of `sdSyms` at `d`, the target combination
equals the certified combination of the eleven masters. -/
theorem setD_reduction_local {K : Type*} [Field K] [CharZero K] :
    ∃ s : Finset K, ∀ d ∉ s, Poly.eval d sdDen ≠ 0 ∧
      ∀ I : (Fin lbl.nProp → ℤ) → K → K,
        (∀ s ∈ sdSeeds, lbl.IBPHoldsAt I d s.1 s.2.1 (toVec lbl.nProp s.2.2)) →
        (∀ z ∈ sdZeros, I (toVec lbl.nProp z) d = 0) →
        (∀ e ∈ sdSyms, lbl.SymHoldsAt I d e.1 e.2.1) →
        (sdTarget.map fun t => Poly.eval d t.2 * I (toVec lbl.nProp t.1) d).sum =
          (sdMasters.map fun m =>
            Poly.eval d m.2 / Poly.eval d sdDen * I (toVec lbl.nProp m.1) d).sum := by
  obtain ⟨s, hs⟩ := Poly.exists_finset_eval_ne_zero (K := K) sdDen_ne_zero
  exact ⟨s, fun d hd => ⟨hs d hd, fun I hI hz hsym =>
    setD_reduction_at_local I d hI hz hsym (hs d hd)⟩⟩

end QED.ThreeLoopD.SetDCertFull
