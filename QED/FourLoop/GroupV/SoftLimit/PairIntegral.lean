/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Dual
public import QED.FourLoop.GroupV.SoftLimit.PairWords

/-!
# A pair of half words as an integral over the crossing photons

* `GammaRep.word_eq_integral_halves`: the charge or the magnetic moment of a word with an external
  vertex and any number of crossing photons, at given scales, is an integral over the momenta of the
  crossing photons only. The integrand is the projection of the two halves of the word, and each
  half is an integral over its own photons.

The traces of `PairWords` are divided at the external vertex (`indexedWordMatrix_joinHalves`). The
transfer is `-1 / 2` before the external vertex and `1 / 2` behind it, so the first order in the
transfer is half the difference of the derivatives of the two halves
(`sum_transfer_indexedWordMatrix`). Then the coordinates of the photons are divided into the
crossing ones and those of each half, and the integrals over the halves go through the projection,
which is bilinear in the two halves (`integral_wordKernel_eq`).
-/

@[expose] public section

open QED QED.FourLoop QED.WickModel QED.DimReg QED.DimReg.DilVal MeasureTheory Set
open QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WordPair

section HalfProducts

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The sum of the momenta of the photons over a line. -/
private def momentumOver (w : List (Point 4)) (ξ : Photon → Momentum D) (e : ℕ) : Momentum D :=
  ∑ i ∈ photonsOver w e, ξ i

/-- A line in the opposite algebra is the same matrix. -/
private theorem line_opposite (R : GammaRep D 𝔄) (K : Momentum D) :
    R.opposite.lines.line K = MulOpposite.op (R.lines.line K) := by
  have hs : R.opposite.slash (GammaRep.external - K) =
      MulOpposite.op (R.slash (GammaRep.external - K)) := by
    change _ = (MulOpposite.opLinearEquiv ℂ) (R.slash (GammaRep.external - K))
    simp only [GammaRep.slash, map_sum, map_smul]
    rfl
  simp only [GammaRep.lines, GammaRep.propagator, hs, MulOpposite.op_neg, MulOpposite.op_smul,
    MulOpposite.op_sub, MulOpposite.op_one]

/-- The matrices of the points of a half word; only the photons have a matrix. -/
private def halfVertexMatrix {B : Type} [One B] (G : Photon → B) : Point 4 → B
  | .photon i => G i
  | _ => 1

/-- The product along a half word, with a line behind each point. -/
private def halfProduct (T : LineAlgebra D 𝔄) (w : List (Point 4)) (ξ : Photon → Momentum D)
    (G : Photon → 𝔄) : 𝔄 :=
  orderedProduct w (fun e => T.line (momentumOver w ξ e)) (halfVertexMatrix G)

omit [NeZero D] [NormedAlgebra ℂ 𝔄] in
/-- A half word has no external vertex and no transfer vertex, so their matrices do not matter. -/
private theorem halfProduct_eq_orderedProduct (T : LineAlgebra D 𝔄) (w : List (Point 4))
    (ξ : Photon → Momentum D) (r : Photon → Fin D) (hn : .external ∉ w) (htr : .transfer ∉ w)
    (M A : 𝔄) :
    halfProduct T w ξ (fun i => T.gamma (r i)) =
      orderedProduct w (fun e => T.line (momentumOver w ξ e))
        (fun p => match p with
          | .photon i => T.gamma (r i)
          | .external => M
          | .unit => 1
          | .transfer => A) := by
  apply orderedProduct_congr_points
  intro p hp
  cases p with
  | photon i => rfl
  | unit => rfl
  | external => exact (hn hp).elim
  | transfer => exact (htr hp).elim

/-- Multiply the derivative of a dual number by `c`. -/
private def scaleDerivative (c : ℂ) (x : Dual 𝔄) : Dual 𝔄 := ⟨x.fst, c • x.snd⟩

/-- This map respects products. -/
private def scaleDerivativeHom (c : ℂ) : Dual 𝔄 →* Dual 𝔄 where
  toFun := scaleDerivative c
  map_one' := by apply TrivSqZeroExt.ext <;> simp [scaleDerivative]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change c • (x * y).snd = (scaleDerivative c x * scaleDerivative c y).snd
      rw [DualNumber.snd_mul x y, DualNumber.snd_mul (scaleDerivative c x) (scaleDerivative c y)]
      change c • (x.fst * y.snd + x.snd * y.fst) =
        x.fst * (c • y.snd) + (c • x.snd) * y.fst
      rw [smul_add, mul_smul_comm, smul_mul_assoc]

/-- A dual number over the opposite algebra as an element of the opposite of the dual numbers. -/
private def oppositeDualHom : (Dual 𝔄)ᵐᵒᵖ →* Dual 𝔄ᵐᵒᵖ where
  toFun x := ⟨MulOpposite.op x.unop.fst, MulOpposite.op x.unop.snd⟩
  map_one' := rfl
  map_mul' x y := by
    ext
    · rfl
    · change MulOpposite.op (y.unop * x.unop).snd = _
      rw [DualNumber.snd_mul, MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_mul]
      change _ = MulOpposite.op x.unop.fst * MulOpposite.op y.unop.snd +
        MulOpposite.op x.unop.snd * MulOpposite.op y.unop.fst
      exact add_comm _ _

/-- The first component does not change. -/
@[simp] private theorem fst_scaleDerivativeHom (c : ℂ) (x : Dual 𝔄) :
    (scaleDerivativeHom c x).fst = x.fst := rfl
/-- The derivative has the factor `c`. -/
@[simp] private theorem snd_scaleDerivativeHom (c : ℂ) (x : Dual 𝔄) : (scaleDerivativeHom c x).snd =
    c • x.snd := rfl
omit [NormedAlgebra ℂ 𝔄] in
/-- The first component in the opposite algebra. -/
@[simp] private theorem fst_oppositeDualHom (x : (Dual 𝔄)ᵐᵒᵖ) :
    (oppositeDualHom x).fst = MulOpposite.op x.unop.fst := rfl
omit [NormedAlgebra ℂ 𝔄] in
/-- The derivative in the opposite algebra. -/
@[simp] private theorem snd_oppositeDualHom (x : (Dual 𝔄)ᵐᵒᵖ) :
    (oppositeDualHom x).snd = MulOpposite.op x.unop.snd := rfl

/-- The matrix of a half word for given momenta and indices of its photons. -/
private def halfValue (R : GammaRep D 𝔄) (w : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) : 𝔄 :=
  halfProduct R.lines w ξ (fun i => R.gamma (r i))

/-- The same matrix in dual numbers, with the derivative in the transfer in the direction `a`. -/
private def halfDual (R : GammaRep D 𝔄) (w : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (a : Fin D) : Dual 𝔄 :=
  halfProduct (R.dualLines a) w ξ (fun i => .inl (R.gamma (r i)))

/-- The first component of the matrix in dual numbers. -/
private theorem fst_halfDual (R : GammaRep D 𝔄) (w : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (a : Fin D) :
    (halfDual R w ξ r a).fst = halfValue R w ξ r := by
  unfold halfDual halfValue halfProduct orderedProduct
  simp only [TrivSqZeroExt.fst_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext p
  dsimp only [Function.comp_apply]
  rw [TrivSqZeroExt.fst_mul]
  congr 1
  · simp [GammaRep.dualLines]
  · cases w.get p <;> rfl

/-- **The matrix of a word** is the matrix of the second half, the external vertex and the matrix of
the first half. -/
private theorem indexedWordMatrix_joinHalves (R : GammaRep D 𝔄) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (M A : 𝔄) :
    indexedWordMatrix R (joinHalves h g) ξ r M A =
      (halfValue R.opposite g ξ r).unop * M * halfValue R h ξ r := by
  let v := joinHalves h g
  let S e := if e < lineCount v then R.lines.line (momentumOver v ξ e) else 1
  let G := vertexMatrix R r M A
  change wordMatrix v _ G = _
  simp only [wordMatrix, gapMomentum_eq_sub]
  change orderedProduct v S G = _
  rw [orderedProduct_joinHalves h g S G (by simp [S, v, lineCount_joinHalves])]
  congr 2
  · have hr := halfProduct_eq_orderedProduct R.opposite.lines g ξ r hg.2.2.1 hg.2.2.2.1
        (MulOpposite.op M) (MulOpposite.op A)
    change halfValue R.opposite g ξ r = _ at hr
    rw [hr]
    congr 1
    apply Eq.trans (orderedProduct_congr_lines g _ _ _ ?_)
    · apply orderedProduct_congr_points
      intro p _
      cases p <;> rfl
    · intro e he
      have hl : h.length + (g.length - 1 - e) < lineCount v := by
        simp [v, lineCount_joinHalves]; omega
      simp only [S, hl, ite_true, momentumOver, v,
          photonsOver_joinHalves_right (hasEnds_joinHalves hh hg hd) he, line_opposite]
  · have hl' := halfProduct_eq_orderedProduct R.lines h ξ r hh.2.2.1 hh.2.2.2.1 M A
    change halfValue R h ξ r = _ at hl'
    rw [hl']
    apply Eq.trans (orderedProduct_congr_lines h _ _ _ ?_)
    · apply orderedProduct_congr_points
      intro p _
      cases p <;> rfl
    · intro e he
      have hl : e < lineCount v := by simp [v, lineCount_joinHalves]; omega
      simp [S, hl, momentumOver, v, photonsOver_joinHalves_left h g he]

/-- The lines of the word in dual numbers, with the part of the transfer that each line has. -/
private def lineWithTransferAt (R : GammaRep D 𝔄) (v : List (Point 4)) (ξ : Photon → Momentum D)
    (a : Fin D) (e : ℕ) : Dual 𝔄 :=
  if e < lineCount v then
    lineWithTransfer (fun u => R.lines.line (∑ i ∈ openPhotons u, ξ i))
      (fun u => if Point.external ∈ u then 1 / 2 else -1 / 2) (R.gamma a) (v.take (e + 1))
  else 1

/-- Before the external vertex the transfer is `-1 / 2`. -/
private theorem orderedProduct_transfer_left (R : GammaRep D 𝔄) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (ξ : Photon → Momentum D) (r : Photon → Fin D)
    (M A : 𝔄) (a : Fin D) :
    orderedProduct h (lineWithTransferAt R (joinHalves h g) ξ a)
      (fun p => TrivSqZeroExt.inl (vertexMatrix R r M A p)) =
        scaleDerivativeHom (-1 / 2) (halfDual R h ξ r a) := by
  have hhalf := halfProduct_eq_orderedProduct (R.dualLines a) h ξ r hh.2.2.1 hh.2.2.2.1
    (.inl M) (.inl A)
  change halfDual R h ξ r a = _ at hhalf
  rw [hhalf, map_orderedProduct]
  apply Eq.trans (orderedProduct_congr_lines h _ _ _ ?_)
  · apply orderedProduct_congr_points
    intro p _
    cases p <;> apply TrivSqZeroExt.ext <;> simp [GammaRep.dualLines, vertexMatrix]
  · intro e he
    have hl : e < lineCount (joinHalves h g) := by rw [lineCount_joinHalves]; omega
    simp only [lineWithTransferAt, hl, lineWithTransfer, ← photonsOver_eq_openPhotons,
      photonsOver_joinHalves_left h g he, external_mem_take_joinHalves hh, Nat.not_le.mpr he,
      ite_false,
      momentumOver, GammaRep.dualLines]
    ext <;> simp

/-- Behind the external vertex the transfer is `1 / 2`. -/
private theorem orderedProduct_transfer_right (R : GammaRep D 𝔄) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (M A : 𝔄) (a : Fin D) :
    oppositeDualHom (orderedProduct g
      (fun p => MulOpposite.op (lineWithTransferAt R (joinHalves h g) ξ a (h.length +
        (g.length - 1 - p))))
      (fun p => MulOpposite.op (TrivSqZeroExt.inl (vertexMatrix R r M A p)))) =
      scaleDerivativeHom (1 / 2) (halfDual R.opposite g ξ r a) := by
  have hhalf := halfProduct_eq_orderedProduct (R.opposite.dualLines a) g ξ r hg.2.2.1 hg.2.2.2.1
    (.inl (MulOpposite.op M)) (.inl (MulOpposite.op A))
  change halfDual R.opposite g ξ r a = _ at hhalf
  rw [hhalf, map_orderedProduct, map_orderedProduct]
  apply Eq.trans (orderedProduct_congr_lines g _ _ _ ?_)
  · apply orderedProduct_congr_points
    intro p _
    cases p <;> apply TrivSqZeroExt.ext <;> simp [vertexMatrix, GammaRep.dualLines,
        GammaRep.opposite]
  · intro e he
    have hl : h.length + (g.length - 1 - e) < lineCount (joinHalves h g) := by
      rw [lineCount_joinHalves]; omega
    have hr : h.length ≤ h.length + (g.length - 1 - e) := Nat.le_add_right _ _
    have hp := (external_mem_take_joinHalves hh (g := g) _).mpr hr
    let K := momentumOver g ξ e
    let L := R.lines.line K
    let J : Dual 𝔄 := ⟨L, (1 / 2 : ℂ) • (L * R.gamma a * L)⟩
    have hjet : lineWithTransferAt R (joinHalves h g) ξ a (h.length + (g.length - 1 - e)) = J := by
      rw [lineWithTransferAt, ite_eq_left hl]
      have hS : (∑ i ∈ openPhotons ((joinHalves h g).take (h.length + (g.length - 1 - e) + 1)),
          ξ i) = K := by
        rw [← photonsOver_eq_openPhotons,
            photonsOver_joinHalves_right (hasEnds_joinHalves hh hg hd) he]
        rfl
      apply TrivSqZeroExt.ext
      · exact congrArg R.lines.line hS
      · change (if Point.external ∈ (joinHalves h g).take (h.length + (g.length - 1 - e) + 1)
          then (1 / 2 : ℂ) else -1 / 2) • (_ * R.gamma a * _) = (1 / 2 : ℂ) • (L * R.gamma a * L)
        rw [ite_eq_left hp]
        exact congrArg (fun K' => (1 / 2 : ℂ) • (R.lines.line K' * R.gamma a * R.lines.line K')) hS
    rw [hjet]
    apply TrivSqZeroExt.ext
    · rw [fst_oppositeDualHom, MulOpposite.unop_op, fst_scaleDerivativeHom]
      simp [J, L, K, GammaRep.dualLines, line_opposite]
    · rw [snd_oppositeDualHom, MulOpposite.unop_op, snd_scaleDerivativeHom]
      have hJ : J.snd = (1 / 2 : ℂ) • (L * R.gamma a * L) := rfl
      have hS : ((R.opposite.dualLines a).line K).snd =
          R.opposite.lines.line K * R.opposite.gamma a * R.opposite.lines.line K := by
            simp [GammaRep.dualLines]
      rw [hJ, hS, line_opposite, MulOpposite.op_smul, MulOpposite.op_mul, MulOpposite.op_mul]
      simp only [GammaRep.opposite, L, mul_assoc]

/-- **The first order in the transfer**: the sum over the lines with a transfer vertex is half the
difference of the derivatives of the two halves. -/
private theorem sum_transfer_indexedWordMatrix (R : GammaRep D 𝔄) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (M : 𝔄) (a : Fin D) :
    let v := joinHalves h g
    (∑ e ∈ Finset.range (lineCount v), (transferCoeff v e : ℂ) •
      indexedWordMatrix R (v.insertIdx (e + 1) .transfer) ξ r M (R.gamma a)) =
      (1 / 2 : ℂ) • ((halfDual R.opposite g ξ r a).snd.unop * M * halfValue R h ξ r -
        (halfValue R.opposite g ξ r).unop * M * (halfDual R h ξ r a).snd) := by
  let v := joinHalves h g
  let S := lineWithTransferAt R v ξ a
  let G (p : Point 4) : Dual 𝔄 := TrivSqZeroExt.inl (vertexMatrix R r M (R.gamma a) p)
  dsimp only
  rw [← snd_wordMatrix_dual R v ξ r M (R.gamma a)]
  change (orderedProduct v S G).snd = _
  rw [orderedProduct_joinHalves h g S G (by simp [S, v, lineWithTransferAt, lineCount_joinHalves])]
  let O := orderedProduct g
    (fun p => MulOpposite.op (S (h.length + (g.length - 1 - p))))
    (fun p => MulOpposite.op (G p))
  have hr := orderedProduct_transfer_right R hh hg hd ξ r M (R.gamma a) a
  change oppositeDualHom O = _ at hr
  have h₁ := congrArg (fun x : Dual 𝔄ᵐᵒᵖ => x.fst.unop) hr
  have h₂ := congrArg (fun x : Dual 𝔄ᵐᵒᵖ => x.snd.unop) hr
  change O.unop.fst = (halfDual R.opposite g ξ r a).fst.unop at h₁
  change O.unop.snd = ((1 / 2 : ℂ) • (halfDual R.opposite g ξ r a).snd).unop at h₂
  change (O.unop * (TrivSqZeroExt.inl M : Dual 𝔄) * orderedProduct h S G).snd = _
  have hl := orderedProduct_transfer_left (g := g) R hh ξ r M (R.gamma a) a
  change orderedProduct h S G = _ at hl
  rw [hl]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inl, mul_zero, zero_add, h₁, h₂, MulOpposite.unop_smul]
  change _ * ((-1 / 2 : ℂ) • (halfDual R h ξ r a).snd) +
    _ * (halfDual R h ξ r a).fst = _
  simp only [fst_halfDual, smul_sub]
  rw [mul_smul_comm, neg_div, neg_smul]
  simp only [smul_mul_assoc]
  abel

end HalfProducts

section PauliWord

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The matrix of a half and its derivatives in the transfer. -/
abbrev HalfData (D : ℕ) (A : Type) := A × (Fin D → A)

/-- The matrix of a half word with its derivatives in the spatial directions. -/
private def halfData (R : GammaRep D 𝔄) (w : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) :
    HalfData D 𝔄 :=
  (halfValue R w ξ r, fun a => if a = 0 then 0 else (halfDual R w ξ r a).snd)

/-- The projection on the magnetic moment for the data of the two halves. -/
private def momentTraceOfHalves (R : GammaRep D 𝔄) (Y : HalfData D 𝔄ᵐᵒᵖ) (X : HalfData D 𝔄) : ℂ :=
  R.momentTrace Y.1.unop X.1 (fun a => (Y.2 a).unop) X.2

/-- The magnetic moment of a word, with the transfer in all its lines, before the division by the
factors of the dimension. -/
private def pauliNumerator (v : List (Point 4)) (d : ℝ) (t : Times) : ℝ :=
  pauliRest v d t + ∑ e ∈ Finset.range (lineCount v),
      transferCoeff v e * pauliTransfer (v.insertIdx (e + 1) .transfer) d t

/-- The integrand of this number over all photon momenta. -/
private def momentKernel (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton) (h g : List (Point 4))
    (x : wordPhotons (joinHalves h g) → RealMomentum D) : ℂ :=
  photonDensities P x * ∑ j : wordPhotons (joinHalves h g) → Fin D,
    momentTraceOfHalves R (halfData R.opposite g (scaledMomenta P x) (photonIndex j))
      (halfData R h (scaledMomenta P x) (photonIndex j))

/-- The traces without transfer in the two halves. -/
private theorem sum_trace_restFactor (R : GammaRep D 𝔄) {Z : Finset Photon} {h g : List (Point 4)}
    (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (ξ : Photon → Momentum D) :
    (∑ μ, R.trace (R.restFactor μ *
      contractedWordMatrix R (wordPhotons (joinHalves h g)) (joinHalves h g) ξ (R.gamma μ) 1)) =
      ∑ j : wordPhotons (joinHalves h g) → Fin D, ∑ μ,
        R.trace (R.restFactor μ * (halfValue R.opposite g ξ (photonIndex j)).unop * R.gamma μ *
          halfValue R h ξ (photonIndex j)) := by
  simp only [contractedWordMatrix, Finset.mul_sum, map_sum, indexedWordMatrix_joinHalves R hh hg hd,
      mul_assoc]
  exact Finset.sum_comm

/-- The traces with a transfer vertex in the two halves. -/
private theorem sum_trace_transferFactor (R : GammaRep D 𝔄) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (ξ : Photon → Momentum D) :
    let v := joinHalves h g
    (∑ e ∈ Finset.range (lineCount v), (transferCoeff v e : ℂ) * ∑ μ, ∑ a with a ≠ 0,
      R.trace (R.transferFactor a μ *
      contractedWordMatrix R (wordPhotons v) (v.insertIdx (e +
      1) .transfer) ξ (R.gamma μ) (R.gamma a))) =
      ∑ j : wordPhotons v → Fin D, ∑ μ, 1 / 2 * ∑ a with a ≠ 0,
        R.trace (R.transferFactor a μ * ((halfDual R.opposite g ξ (photonIndex j) a).snd.unop *
          R.gamma μ * halfValue R h ξ (photonIndex j) -
          (halfValue R.opposite g ξ (photonIndex j)).unop *
            R.gamma μ * (halfDual R h ξ (photonIndex j) a).snd)) := by
  let v := joinHalves h g
  change (∑ e ∈ Finset.range (lineCount v), _) = _
  simp only [contractedWordMatrix, Finset.mul_sum, map_sum]
  simp_rw [Finset.sum_comm (s := Finset.range (lineCount v))]
  conv_lhs =>
    arg 2
    intro μ
    rw [Finset.sum_comm (s := {a : Fin D | a ≠ 0})]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D)))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  let L := R.trace.comp (LinearMap.mulLeft ℂ (R.transferFactor a μ))
  calc
    _ = L (∑ e ∈ Finset.range (lineCount v), (transferCoeff v e : ℂ) •
        indexedWordMatrix R (v.insertIdx (e + 1) .transfer) ξ (photonIndex j) (R.gamma μ)
            (R.gamma a)) := by
      simp [L, v]
    _ = _ := by
      rw [sum_transfer_indexedWordMatrix R hh hg hd]
      simp [L, smul_eq_mul]

/-- The magnetic moment as an integral over all photon momenta, with the word in two halves. -/
private theorem hasScaledIntegral_momentKernel (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    HasScaledIntegral P D (wordPhotons (joinHalves h g)) (momentKernel R P h g)
      (pauliNumerator (joinHalves h g) (D : ℝ) (scaledTimes P)) := by
  let v := joinHalves h g
  let T := wordPhotons v
  have hc := isCovered_joinHalves hh hg hd
  have he := hasEnds_joinHalves hh hg hd
  obtain ⟨hp, htr⟩ := count_vertices_joinHalves hh hg
  have rest := hasScaledIntegral_pauliRest hD R P hP hc he hp htr
  have transfer (e : ℕ) (hem : e ∈ Finset.range (lineCount v)) :=
    let heg := Finset.mem_range.mp hem
    let hg' := isCovered_hasEnds_insertIdx hc he heg
    have hle : e + 1 ≤ v.length := by have := heg; unfold lineCount at this; omega
    have hp' : (v.insertIdx (e + 1) .transfer).count .external = 1 := by
      simpa [count_insertIdx v _ hle] using hp
    have htr' : (v.insertIdx (e + 1) .transfer).count .transfer = 1 := by
      have hk0 : v.count .transfer = 0 := htr
      simp [count_insertIdx v _ hle, hk0]
    (hasScaledIntegral_pauliTransfer hD R P hP hg'.1 hg'.2 hp' htr').scale (transferCoeff v e)
  refine (rest.add (HasScaledIntegral.sum (Finset.range (lineCount v)) transfer)).congr fun x => ?_
  change _ = photonDensities P x * _
  conv_lhs =>
    enter [2]
    simp only [mul_left_comm _ (photonDensities P x), ← Finset.mul_sum]
  rw [← mul_add (photonDensities P x), sum_trace_restFactor R hh hg hd,
      sum_trace_transferFactor R hh hg hd]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
  simp only [halfData]
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
  simp [ha']

/-- The projection on the magnetic moment or on the charge for the data of the two halves. -/
private def projectionOfHalves (R : GammaRep D 𝔄) (mag : Bool) (Y : HalfData D 𝔄ᵐᵒᵖ)
    (X : HalfData D 𝔄) : ℂ :=
  projection R mag Y.1.unop X.1 (fun a => (Y.2 a).unop) X.2

/-- The integrand of a word over all photon momenta: the projection of the two halves with the
densities of the photons. -/
private def wordKernel (R : GammaRep D 𝔄) (mag : Bool) (P : Photon → ScaledPhoton)
    (h g : List (Point 4)) (x : wordPhotons (joinHalves h g) → RealMomentum D) : ℂ :=
  photonDensities P x * ∑ r : wordPhotons (joinHalves h g) → Fin D,
    projectionOfHalves R mag (halfData R.opposite g (scaledMomenta P x) (photonIndex r))
      (halfData R h (scaledMomenta P x) (photonIndex r))

/-- **Both readings of a word** are integrals of the projection of the two halves over all photon
momenta. -/
private theorem hasScaledIntegral_wordKernel (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (mag : Bool) :
    let v := joinHalves h g
    let s := scaledTimes P
    HasScaledIntegral P D (wordPhotons v) (wordKernel R mag P h g)
      (if mag then pauliReading v (D : ℝ) s else chargeReading v (D : ℝ) s) := by
  let v := joinHalves h g
  cases mag
  · have hr := hasScaledIntegral_charge hD R P hP (isCovered_joinHalves hh hg hd)
      (hasEnds_joinHalves hh hg hd) (count_vertices_joinHalves hh hg).1
        (count_vertices_joinHalves hh hg).2
    refine hr.congr fun x => ?_
    simp only [wordKernel, projectionOfHalves, projection, Bool.false_eq_true, ite_false, halfData,
      indexedWordMatrix_joinHalves R hh hg hd, mul_assoc]
  · have hr := (hasScaledIntegral_momentKernel hD R P hP hh hg hd).div
      (8 * ((D : ℝ) - 1) * ((D : ℝ) - 2))
    change HasScaledIntegral P D (wordPhotons v) (wordKernel R true P h g)
        (pauliReading v (D : ℝ) (scaledTimes P))
    unfold pauliReading
    refine hr.congr fun x => ?_
    simp only [momentKernel, wordKernel, projectionOfHalves, projection, momentTraceOfHalves,
      ite_true, ← Finset.mul_sum]
    push_cast
    ring

end PauliWord

section HalfIntegrability

variable {D : ℕ} [NeZero D]

/-- The values `y` for the photons of `U`, and `x` for the others. -/
private def overrideOn {E : Type} (U : Finset Photon) (x : Photon → E) (y : U → E) (i : Photon) :
    E :=
  if hi : i ∈ U then y ⟨i, hi⟩ else x i

/-- A half word with a crossing photon has a point. -/
private theorem halfWord_ne_nil {Z : Finset Photon} {w : List (Point 4)} (hZ : Z.Nonempty)
    (hw : IsHalfWordOn Z w) :
    w ≠ [] := by
  obtain ⟨i, hi⟩ := hZ
  intro hn
  simpa [hn] using hw.1 i hi

/-- The external vertex at the end does not change the photons over the lines. -/
private theorem photonsOver_append_external (w : List (Point 4)) {e : ℕ} (he : e < w.length) :
    photonsOver (w ++ [.external]) e = photonsOver w e := by
  simp [photonsOver, List.take_append_of_le_length (by omega : e + 1 ≤ w.length)]

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

omit [NeZero D] [NormedAlgebra ℂ B] in
/-- A half word with the external vertex at its end has a line behind each photon. -/
private theorem wordMatrix_append_external (T : LineAlgebra D B) (w : List (Point 4))
    (ξ : Photon → Momentum D) (G : Photon → B) :
    wordMatrix (w ++ [.external]) (fun e => T.line (momentumOver (w ++ [.external]) ξ e))
        (halfVertexMatrix G) =
      halfProduct T w ξ G := by
  let S e := if e < lineCount (w ++ [.external]) then T.line
    (momentumOver (w ++ [.external]) ξ e) else 1
  change orderedProduct (w ++ [.external]) S (halfVertexMatrix G) = _
  rw [orderedProduct_append]
  have hm : orderedProduct [.external] (fun e => S (w.length + e)) (halfVertexMatrix G) = 1 := by
    simp [orderedProduct, S, lineCount, halfVertexMatrix]
  rw [hm, one_mul]
  apply orderedProduct_congr_lines
  intro e he
  simp [S, lineCount, he, photonsOver_append_external w he, momentumOver]

/-- The matrix of a half word with the densities of its own photons, for given data of the crossing
photons. -/
private def weightedHalf (T : LineAlgebra D B) (P : Photon → ScaledPhoton) (w : List (Point 4))
    (U : Finset Photon) (x : MomentumSample D) (V : Photon → B) (y : U → RealMomentum D)
    (r : U → Fin D) : B :=
  photonDensities P y • halfProduct T w (fun i => scaledMomentum (P i).scale (overrideOn U x y i))
    (overrideOn U V fun i => T.gamma (r i))

/-- The sum over the indices is the integrand of the side integral. -/
private theorem sum_weightedHalf (T : LineAlgebra D B) (P : Photon → ScaledPhoton)
    (w : List (Point 4)) (U : Finset Photon) (x : MomentumSample D) (V : Photon → B)
    (y : U → RealMomentum D) :
    (∑ r, weightedHalf T P w U x V y r) =
      skeletonIntegrand T (fun i => (P i).time) (fun i => (P i).scale) x U 0 (w ++ [.external])
          (fun _ => T.line) V y := by
  unfold weightedHalf skeletonIntegrand
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  let ξ (i : Photon) := scaledMomentum (P i).scale (overrideOn U x y i)
  let G := overrideOn U V fun i => T.gamma (r i)
  change photonDensities P y • halfProduct T w ξ G = photonDensities P y • _
  apply congrArg (fun q : B => photonDensities P y • q)
  rw [← wordMatrix_append_external]
  simp only [momentumOver, ξ, photonFlow, overrideOn, zero_add]
  apply wordMatrix_congr_points
  intro p _
  cases p <;> rfl

/-- The sum of the scaled momenta of the photons of `s`. -/
private def momentumSum (P : Photon → ScaledPhoton) (s : Finset Photon)
    (x : Photon → RealMomentum D) : Momentum D :=
  ∑ i ∈ s, scaledMomentum (P i).scale (x i)

/-- The heights of the photons add up, the sum is in the strip or zero, and its aspect is at most
the product of the aspects. -/
private theorem momentumSum_bounds (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    (x : Photon → RealMomentum D) (s : Finset Photon) :
    height (momentumSum P s x) = ∑ i ∈ s, (P i).scale / 16 ∧
    IsInStripOrZero ((s.card : ℝ) / 16) (momentumSum P s x) ∧
    aspect (momentumSum P s x) ≤ ∏ i ∈ s, aspect (scaledMomentum 1 (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp [momentumSum, height, IsInStripOrZero, aspect]
  | @insert i s hi ih =>
    rcases ih with ⟨hh, hs, ha⟩
    have hb := (height_add_scaledMomentum D (P i).scale (x i) (hP i).1).2.2.2 ((s.card : ℝ) / 16) _
      (by positivity) hs
    rcases hb with ⟨_, _, hstrip, hht, hasp⟩
    have h₁ := (hP i).2.1
    have hnonneg : 0 ≤ aspect (scaledMomentum 1 (x i)) := by
      unfold aspect
      rw [(height_add_scaledMomentum D 1 (x i) one_pos).1]
      positivity
    simp only [momentumSum, Finset.sum_insert hi, Finset.prod_insert hi,
        Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one] at hh hht hasp ⊢
    rw [add_comm (scaledMomentum (P i).scale (x i))]
    refine ⟨by linarith, Or.inr ⟨hstrip.1, ?_, hstrip.2.2⟩, ?_⟩
    · apply hstrip.2.1.trans
      linarith
    · exact hasp.trans ((mul_le_mul_of_nonneg_right ha hnonneg).trans_eq (mul_comm _ _))

/-- The aspect of the momentum of a photon is at least one. -/
private theorem one_le_aspect_scaledMomentum (x : RealMomentum D) :
    1 ≤ aspect (scaledMomentum 1 x) := by
  unfold aspect
  rw [(height_add_scaledMomentum D 1 x one_pos).1]
  have h : 0 ≤ ‖scaledMomentum 1 x‖ / (1 / 16) := by positivity
  linarith

/-- The sum over a nonempty set of photons is in the strip of height one. -/
private theorem isInStrip_momentumSum (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    (x : Photon → RealMomentum D) {s : Finset Photon} (hs : s.Nonempty) :
    IsInStrip 1 (momentumSum P s x) := by
  obtain ⟨hh, ht', _⟩ := momentumSum_bounds P hP x s
  have hp : 0 < height (momentumSum P s x) := by
    rw [hh]
    exact Finset.sum_pos (fun i _ => div_pos (hP i).1 (by norm_num)) hs
  rcases ht' with hz | ⟨_, hl, hIm⟩
  · simp [hz, height] at hp
  · have hc : s.card ≤ 4 := (Finset.card_le_univ s).trans (by decide)
    have hc' : (s.card : ℝ) ≤ 4 := by exact_mod_cast hc
    exact ⟨hp, hl.trans (by linarith), hIm⟩

/-- The matrix of a half word is continuous in the momenta of its own photons. -/
private theorem continuous_weightedHalf (T : LineAlgebra D B)
    (hcont : ContinuousOn T.line {K | IsInStrip 1 K}) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {w : List (Point 4)}
    (hw : ∀ e < w.length, (photonsOver w e).Nonempty) (U : Finset Photon) (x₀ : MomentumSample D)
    (V : Photon → B) (r : U → Fin D) :
    Continuous (fun x => weightedHalf T P w U x₀ V x r) := by
  unfold weightedHalf photonDensities halfProduct orderedProduct
  apply Continuous.smul
  · apply continuous_finsetProd
    intro i _
    exact (integrable_photonDensity_mul_aspect_pow D (P i) (hP i)).1.comp (continuous_apply i)
  · let F (p : Fin w.length) (x : U → RealMomentum D) :=
      T.line (momentumSum P (photonsOver w p) (overrideOn U x₀ x)) *
        halfVertexMatrix (overrideOn U V fun i => T.gamma (r i)) (w.get p)
    change Continuous (fun x => (List.ofFn fun p => F p x).reverse.prod)
    have hF (p : Fin w.length) : Continuous (F p) := by
      apply Continuous.mul _ continuous_const
      apply hcont.comp_continuous
      · unfold momentumSum scaledMomentum
        apply continuous_finsetSum
        intro i _
        apply continuous_pi
        intro μ
        have hc : Continuous (fun x : U → RealMomentum D => overrideOn U x₀ x i) := by
          by_cases hi : i ∈ U
          · simpa only [overrideOn, hi, dite_true] using continuous_apply (⟨i, hi⟩ : U)
          · simp [overrideOn, hi, continuous_const]
        have he := (continuous_apply μ).comp hc
        fun_prop
      · intro x
        exact isInStrip_momentumSum P hP _ (hw p p.isLt)
    let L := (List.ofFn fun p : Fin w.length => p).reverse
    have hL (x : U → RealMomentum D) :
        (L.map (fun p => F p x)).prod = (List.ofFn fun p => F p x).reverse.prod := by
      simp [L, List.map_reverse, List.map_ofFn, Function.comp_def]
    simp_rw [← hL]
    exact continuous_list_prod L (fun p _ => hF p)

/-- **The matrix of a half word is integrable** over the momenta of its own photons. -/
private theorem integrable_weightedHalf (T : LineAlgebra D B) (hok : T.IsRegular)
    (hcont : ContinuousOn T.line {K | IsInStrip 1 K}) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {w : List (Point 4)}
    (hw : ∀ e < w.length, (photonsOver w e).Nonempty) (hne : w ≠ []) (U : Finset Photon)
    (x₀ : MomentumSample D) (V : Photon → B) (r : U → Fin D) :
    Integrable (fun x => weightedHalf T P w U x₀ V x r) := by
  obtain ⟨C, hC⟩ := hok.2.2.2
  let pt (p : Fin w.length) : B :=
    halfVertexMatrix (overrideOn U V fun i => T.gamma (r i)) (w.get p)
  let t (p : Fin w.length) := ∑ i ∈ photonsOver w p, (P i).scale / 16
  let c (p : Fin w.length) := max 0 C / t p * ‖pt p‖
  let m (x : RealMomentum D) := aspect (scaledMomentum 1 x)
  let base := ∏ i ∈ Finset.univ \ U, m (x₀ i)
  let b (x : U → RealMomentum D) := base * ∏ i, m (x i)
  have hprofile (x : U → RealMomentum D) : (∏ i, m (overrideOn U x₀ x i)) = b x := by
    rw [← Finset.prod_sdiff (Finset.subset_univ U)]
    change (∏ i ∈ Finset.univ \ U, m (overrideOn U x₀ x i)) * (∏ i ∈ U, m (overrideOn U x₀ x i)) = _
    unfold b base
    rw [← Finset.prod_coe_sort (s := U)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [overrideOn, (Finset.mem_sdiff.mp hi).2]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [overrideOn]
  let N := w.length
  have hp (p : Fin w.length) : 0 < t p :=
    Finset.sum_pos (fun i _ => div_pos (hP i).1 (by norm_num)) (hw p p.isLt)
  have hc (p : Fin w.length) : 0 ≤ c p := by
    exact mul_nonneg (div_nonneg (le_max_left _ _) (hp p).le) (norm_nonneg _)
  have hbound (x : U → RealMomentum D) (p : Fin w.length) :
      ‖T.line (momentumSum P (photonsOver w p) (overrideOn U x₀ x)) * pt p‖ ≤ c p * b x := by
    let y := overrideOn U x₀ x
    let K := momentumSum P (photonsOver w p) y
    have hs := isInStrip_momentumSum P hP y (hw p p.isLt)
    obtain ⟨hht, _, hA⟩ := momentumSum_bounds P hP y (photonsOver w p)
    have hA' : aspect K ≤ b x := by
      rw [← hprofile x]
      exact hA.trans (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ => le_trans zero_le_one (one_le_aspect_scaledMomentum (y i)))
        (fun i _ _ => one_le_aspect_scaledMomentum (y i)))
    have hpos : 0 ≤ aspect K := by
      unfold aspect; exact add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs.1.le)
    have hS := hC K hs
    change height K = t p at hht
    rw [hht, ← le_div_iff₀ (hp p)] at hS
    have hn : ‖T.line K‖ ≤ max 0 C / t p * b x := calc
      _ ≤ C * aspect K / t p := hS
      _ ≤ max 0 C * b x / t p := div_le_div_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hA' hpos (le_max_left _ _)) (hp p).le
      _ = _ := by ring
    exact (norm_mul_le _ _).trans (by
      rw [show c p * b x = (max 0 C / t p * b x) * ‖pt p‖ by unfold c; ring]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hnorm (x : U → RealMomentum D) :
      ‖weightedHalf T P w U x₀ V x r‖ ≤
        ((∏ p, c p) * base ^ N) * ∏ i : U, (‖photonDensity (P i) (x i)‖ * m (x i) ^ N) := by
    unfold weightedHalf halfProduct orderedProduct
    change ‖photonDensities P x • (List.ofFn fun p : Fin w.length =>
      T.line (momentumSum P (photonsOver w p) (overrideOn U x₀ x)) * pt p).reverse.prod‖ ≤ _
    let L := List.ofFn fun p : Fin w.length =>
      T.line (momentumSum P (photonsOver w p) (overrideOn U x₀ x)) * pt p
    have hlen : w.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.mp h)
    have hl : L.reverse ≠ [] := by
      intro h
      have he := congrArg List.length h
      simp [L, hlen] at he
    have hL := List.norm_prod_le' hl
    have heval : ‖L.reverse.prod‖ ≤ (∏ p, c p) * b x ^ N := by
      simp only [L, List.map_reverse, List.prod_reverse, List.map_ofFn,
        List.prod_ofFn, Function.comp_apply] at hL
      refine hL.trans ?_
      rw [show (∏ p : Fin w.length, c p) * b x ^ N = ∏ p : Fin w.length, c p * b x by
        simp [N, Finset.prod_mul_distrib]]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hbound x p)
    change ‖photonDensities P x • L.reverse.prod‖ ≤ _
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left heval (norm_nonneg _)).trans_eq ?_
    simp only [photonDensities, norm_prod, b, mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]
    ring
  have hint (i : U) : Integrable (fun x => ‖photonDensity (P i) x‖ * m x ^ N) := by
    simp_rw [(integrable_photonDensity_mul_aspect_pow D (P i) (hP i)).2.1, mul_assoc]
    exact ((integrable_photonDensity_mul_aspect_pow D (P i) (hP i)).2.2 N).const_mul _
  have hI := (Integrable.fintype_prod hint).const_mul ((∏ p, c p) * base ^ N)
  exact hI.mono' (continuous_weightedHalf T hcont P hP hw U x₀ V r).aestronglyMeasurable
    (ae_of_all _ hnorm)

end HalfIntegrability
section Coordinates

/-- The crossing photons are not among the photons with both ends in one half. -/
private theorem disjoint_sidePhotons_union (Z : Finset Photon) (h g : List (Point 4)) :
    Disjoint Z (sidePhotons Z h ∪ sidePhotons Z g) := by
  refine Finset.disjoint_left.mpr fun i hz hi => ?_
  rcases Finset.mem_union.mp hi with hi | hi <;> exact (Finset.mem_sdiff.mp hi).2 hz

/-- A photon of the word crosses the external vertex, or it belongs to exactly one half. -/
private def photonsEquiv {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g)) ≃ wordPhotons (joinHalves h g) :=
  ((Equiv.sumCongr (Equiv.refl Z) (Equiv.Finset.union _ _ hd)).trans
    (Equiv.Finset.union _ _ (disjoint_sidePhotons_union Z h g))).trans
      (Equiv.subtypeEquivRight fun i => by rw [wordPhotons_joinHalves hh])

/-- This equivalence does not change the photon. -/
private theorem photonsEquiv_val {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g))
    (i : Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g))) :
    (photonsEquiv hh hd i).val =
      Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) i := by
  rcases i with i | i | i <;> rfl

/-- Values for the crossing photons, for the photons of the first half and for those of the second
half. -/
private abbrev HalfCoordinates (E : Type) (Z : Finset Photon) (h g : List (Point 4)) :=
  (Z → E) × ((sidePhotons Z h → E) × (sidePhotons Z g → E))

/-- Values for all photons of the word. -/
private def joinCoordinates {E : Type} [MeasurableSpace E] {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    HalfCoordinates E Z h g ≃ᵐ (wordPhotons (joinHalves h g) → E) :=
  (((MeasurableEquiv.refl (Z → E)).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (sidePhotons Z h) ⊕ (sidePhotons Z g) =>
      E)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g)) => E)).symm).trans
        (MeasurableEquiv.piCongrLeft (fun _ => E) (photonsEquiv hh hd))

/-- These coordinates preserve the measure. -/
private theorem measurePreserving_joinCoordinates {E : Type} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {Z : Finset Photon} {h g : List (Point 4)}
    (hh : IsHalfWordOn Z h) (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    MeasurePreserving (joinCoordinates (E := E) hh hd) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ => E) (photonsEquiv hh hd)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm _).comp
      ((MeasurePreserving.id volume).prod (volume_measurePreserving_sumPiEquivProdPi_symm _)))

/-- The value of a photon in these coordinates. -/
private theorem joinCoordinates_photonsEquiv {E : Type} [MeasurableSpace E] {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (u : HalfCoordinates E Z h g)
    (i : Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g))) :
    joinCoordinates hh hd u (photonsEquiv hh hd i) = Sum.elim u.1 (Sum.elim u.2.1 u.2.2) i := by
  unfold joinCoordinates
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rcases i with i | i | i <;> rfl

/-- The densities of all photons as a product of three factors. -/
private theorem photonDensities_joinCoordinates {D : ℕ} [NeZero D] (P : Photon → ScaledPhoton)
    {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g))
    (u : HalfCoordinates (RealMomentum D) Z h g) :
    photonDensities P (joinCoordinates hh hd u) =
      photonDensities P u.1 * (photonDensities P u.2.1 * photonDensities P u.2.2) := by
  unfold photonDensities
  rw [← (photonsEquiv hh hd).prod_comp (fun i => photonDensity (P i) (joinCoordinates hh hd u i))]
  simp only [photonsEquiv_val, joinCoordinates_photonsEquiv, Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr]

end Coordinates

section SideIntegrals

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The derivative of a dual number as a continuous linear map. -/
def dualSecond : Dual 𝔄 →L[ℂ] 𝔄 :=
  (show Dual 𝔄 →ₗ[ℂ] 𝔄 from
    ⟨⟨TrivSqZeroExt.snd, fun _ _ => rfl⟩, fun _ _ => rfl⟩).mkContinuous 1
      (fun x => by
        rw [one_mul, TrivSqZeroExt.norm_def]
        exact le_add_of_nonneg_left (norm_nonneg _))

/-- The value of this map. -/
@[simp] theorem dualSecond_apply (x : Dual 𝔄) : dualSecond x = x.snd := rfl

/-- A function on `U` with the value zero for the other photons. -/
def extendByZero {E : Type} [Zero E] {U : Finset Photon} (x : U → E) (i : Photon) : E :=
  if hi : i ∈ U then x ⟨i, hi⟩ else 0

/-- The data of a half word with the densities of its own photons, for given momenta and indices of
the crossing photons. -/
private def halfKernel (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton) (Z : Finset Photon)
    (w : List (Point 4)) (ν : Z → Fin D) (κ : Z → RealMomentum D)
    (x : sidePhotons Z w → RealMomentum D) (r : sidePhotons Z w → Fin D) : HalfData D 𝔄 :=
  (weightedHalf R.lines P w (sidePhotons Z w) (extendByZero κ) (fun i => R.gamma (extendByZero ν i))
    x r,
    fun a => if a = 0 then 0 else
      (weightedHalf (R.dualLines a) P w (sidePhotons Z w) (extendByZero κ)
        (fun i => .inl (R.gamma (extendByZero ν i))) x r).snd)

/-- The side integral of a half word and its derivatives. -/
private def halfKernelIntegral (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton) (Z : Finset Photon)
    (w : List (Point 4)) (ν : Z → Fin D) (κ : Z → RealMomentum D) : HalfData D 𝔄 :=
  (sideIntegral R.lines (fun i => (P i).time) (fun i => (P i).scale) (extendByZero κ) Z w
    (fun i => R.gamma (extendByZero ν i)),
    fun a => if a = 0 then 0 else
      (sideIntegral (R.dualLines a) (fun i => (P i).time) (fun i => (P i).scale) (extendByZero κ) Z
        w
        (fun i => .inl (R.gamma (extendByZero ν i)))).snd)

/-- The matrix of a half word is integrable for the lines of a regular line algebra. -/
private theorem integrable_weightedHalf_extendByZero (T : LineAlgebra D 𝔄) (hok : T.IsRegular)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {Z : Finset Photon}
    {w : List (Point 4)} (hZ : Z.Nonempty) (hw : IsHalfWordOn Z w) (κ : Z → RealMomentum D)
    (V : Photon → 𝔄) (r : sidePhotons Z w → Fin D) :
    Integrable (fun x => weightedHalf T P w (sidePhotons Z w) (extendByZero κ) V x r) :=
  integrable_weightedHalf T hok (T.line_bounds hok).1 P hP hw.2.2.2.2
    (halfWord_ne_nil hZ hw) (sidePhotons Z w) (extendByZero κ) V r

/-- The data of a half word are integrable. -/
private theorem integrable_halfKernel (hD : Even D)
    (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    {Z : Finset Photon} {w : List (Point 4)} (hZ : Z.Nonempty) (hw : IsHalfWordOn Z w)
    (ν : Z → Fin D) (κ : Z → RealMomentum D) (r : sidePhotons Z w → Fin D) :
    Integrable (fun x => halfKernel R P Z w ν κ x r) := by
  apply Integrable.prodMk (integrable_weightedHalf_extendByZero R.lines (isRegular_lines hD R).1 P
      hP hZ hw κ _ r)
  apply Integrable.of_eval
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · simpa only [halfKernel, ha, ite_false, dualSecond_apply] using
      dualSecond.integrable_comp (integrable_weightedHalf_extendByZero (R.dualLines a)
          ((isRegular_lines hD R).2 a ha) P hP hZ hw κ
        (fun i => .inl (R.gamma (extendByZero ν i))) r)

/-- The integral of the data of a half word, summed over the indices. -/
private theorem integral_halfKernel [CompleteSpace 𝔄] (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {Z : Finset Photon}
    {w : List (Point 4)} (hZ : Z.Nonempty) (hw : IsHalfWordOn Z w) (ν : Z → Fin D)
    (κ : Z → RealMomentum D) :
    (∫ x, ∑ r, halfKernel R P Z w ν κ x r) = halfKernelIntegral R P Z w ν κ := by
  let K (x : sidePhotons Z w → RealMomentum D) := ∑ r, halfKernel R P Z w ν κ x r
  have htr : Integrable K :=
    integrable_finsetSum _ fun r _ => integrable_halfKernel hD R P hP hZ hw ν κ r
  apply Prod.ext
  · rw [fst_integral htr]
    simp only [K, halfKernelIntegral, Prod.fst_sum, halfKernel, sum_weightedHalf, sideIntegral,
        skeletonIntegral]
  · funext a
    let L : HalfData D 𝔄 →L[ℂ] 𝔄 := (ContinuousLinearMap.proj (φ := fun _ : Fin D => 𝔄) a).comp
      (ContinuousLinearMap.snd ℂ 𝔄 (Fin D → 𝔄))
    have he := (L.integral_comp_comm htr).symm
    change (∫ x, K x).2 a = ∫ x, (K x).2 a at he
    change (∫ x, K x).2 a = _
    rw [he]
    simp only [K, halfKernelIntegral, Prod.snd_sum, Finset.sum_apply, halfKernel]
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, ite_false, ← dualSecond_apply, ← map_sum]
      have hd (r : sidePhotons Z w → Fin D) :=
        integrable_weightedHalf_extendByZero (R.dualLines a) ((isRegular_lines hD R).2 a ha) P hP hZ
            hw κ
          (fun i => .inl (R.gamma (extendByZero ν i))) r
      rw [dualSecond.integral_comp_comm (integrable_finsetSum _ fun r _ => hd r)]
      simp only [sum_weightedHalf, sideIntegral, skeletonIntegral]
      rfl

/-- A trace with a component of each half is bilinear in the two halves. -/
def traceBilinear (R : GammaRep D 𝔄) (F M : 𝔄)
    (Y : HalfData D 𝔄ᵐᵒᵖ →ₗ[ℂ] 𝔄ᵐᵒᵖ) (X : HalfData D 𝔄 →ₗ[ℂ] 𝔄) :
    HalfData D 𝔄ᵐᵒᵖ →ₗ[ℂ] HalfData D 𝔄 →ₗ[ℂ] ℂ where
  toFun y := R.trace.comp ((LinearMap.mulLeft ℂ (F * (Y y).unop * M)).comp X)
  map_add' y y' := by
    apply LinearMap.ext
    intro x
    change R.trace (F * (Y (y + y')).unop * M * X x) =
      R.trace (F * (Y y).unop * M * X x) + R.trace (F * (Y y').unop * M * X x)
    simp only [map_add, MulOpposite.unop_add, mul_add, add_mul]
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    change R.trace (F * (Y (c • y)).unop * M * X x) =
      c • R.trace (F * (Y y).unop * M * X x)
    simp only [map_smul, MulOpposite.unop_smul, mul_smul_comm, smul_mul_assoc]

/-- The derivative in the direction `a`. -/
def derivativeComponent (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] (a : Fin D) :
    HalfData D A →ₗ[ℂ] A :=
  (LinearMap.proj a).comp (LinearMap.snd ℂ A (Fin D → A))

/-- The projection on the magnetic moment as a bilinear form of the two halves. -/
def momentBilinear (R : GammaRep D 𝔄) : HalfData D 𝔄ᵐᵒᵖ →ₗ[ℂ] HalfData D 𝔄 →ₗ[ℂ] ℂ :=
  ∑ μ, (traceBilinear R (R.restFactor μ) (R.gamma μ) (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _) +
    (1 / 2 : ℂ) • ∑ a with a ≠ 0,
      (traceBilinear R (R.transferFactor a μ) (R.gamma μ) (derivativeComponent _ a)
      (LinearMap.fst ℂ _ _) -
        traceBilinear R (R.transferFactor a μ) (R.gamma μ) (LinearMap.fst ℂ _ _)
            (derivativeComponent _ a)))

/-- The value of this form. -/
private theorem momentBilinear_apply (R : GammaRep D 𝔄)
    (Y : HalfData D 𝔄ᵐᵒᵖ) (X : HalfData D 𝔄) :
    momentBilinear R Y X = R.momentTrace Y.1.unop X.1 (fun j => (Y.2 j).unop) X.2 := by
  simp only [momentBilinear, GammaRep.momentTrace, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, traceBilinear, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.fst_apply, derivativeComponent,
    LinearMap.snd_apply, LinearMap.proj_apply, smul_eq_mul, mul_sub, map_sub, mul_assoc]

/-- The projection on the magnetic moment or on the charge as a bilinear form of the two halves. -/
def projectionBilinear (R : GammaRep D 𝔄) (mag : Bool) :
    HalfData D 𝔄ᵐᵒᵖ →ₗ[ℂ] HalfData D 𝔄 →ₗ[ℂ] ℂ :=
  if mag then (1 / (8 * ((D : ℂ) - 1) * (D - 2))) • momentBilinear R
  else (-1 / 4 : ℂ) •
    traceBilinear R R.lines.shellProj (Complex.I •
        R.gamma 0) (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _)

/-- The value of this form is the projection of the two halves. -/
theorem projectionBilinear_apply (R : GammaRep D 𝔄) (mag : Bool)
    (Y : HalfData D 𝔄ᵐᵒᵖ) (X : HalfData D 𝔄) :
    projectionBilinear R mag Y X = projection R mag Y.1.unop X.1 (fun j => (Y.2 j).unop) X.2 := by
  cases mag
  · simp [projectionBilinear, projection, traceBilinear]
  · simp [projectionBilinear, projection, momentBilinear_apply]

/-- The same form as a continuous linear map. -/
private def projectionCLM [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool) :
    HalfData D 𝔄ᵐᵒᵖ →L[ℂ] HalfData D 𝔄 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (projectionBilinear R mag))

/-- The value of this map. -/
@[simp] private theorem projectionCLM_apply [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool)
    (Y : HalfData D 𝔄ᵐᵒᵖ) (X : HalfData D 𝔄) :
    projectionCLM R mag Y X = projectionOfHalves R mag Y X := by
  exact projectionBilinear_apply R mag Y X

end SideIntegrals

section CrossingIntegral

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

omit [NeZero D] [NormedAlgebra ℂ 𝔄] in
/-- The matrix of a half word depends only on the momenta and the matrices of its photons. -/
private theorem halfProduct_congr (T : LineAlgebra D 𝔄) (w : List (Point 4))
    {ξ ξ' : Photon → Momentum D} {V V' : Photon → 𝔄} (hξ : ∀ i ∈ wordPhotons w, ξ i = ξ' i)
    (hV : ∀ i ∈ wordPhotons w, V i = V' i) :
    halfProduct T w ξ V = halfProduct T w ξ' V' := by
  unfold halfProduct
  refine (orderedProduct_congr_lines w _ _ _ ?_).trans (orderedProduct_congr_points w _ ?_)
  · intro e _
    apply congrArg T.line
    exact Finset.sum_congr rfl fun i hi => hξ i (photonsOver_subset_wordPhotons w e hi)
  · intro p hp
    cases p with
    | photon i => exact hV i (mem_wordPhotons.mpr hp)
    | external | transfer | unit => rfl

/-- The data of the crossing photons and of the own photons of a half word together. -/
private theorem overrideOn_eq {E F : Type} [Zero E] {Z : Finset Photon} {w : List (Point 4)}
    (f : Photon → E → F) (v : Photon → F) (x : Z → E) (y : sidePhotons Z w → E)
    (hx : ∀ i : Z, v i = f i (x i)) (hy : ∀ i : sidePhotons Z w, v i = f i (y i))
    {i : Photon} (hi : i ∈ wordPhotons w) :
    f i (overrideOn (sidePhotons Z w) (extendByZero x) y i) = v i := by
  by_cases hz : i ∈ Z
  · have hl : i ∉ sidePhotons Z w := by simp [sidePhotons, hz]
    simpa only [overrideOn, extendByZero, hl, hz, dite_false, dite_true] using (hx ⟨i, hz⟩).symm
  · have hl : i ∈ sidePhotons Z w := Finset.mem_sdiff.mpr ⟨hi, hz⟩
    simpa only [overrideOn, hl, dite_true] using (hy ⟨i, hl⟩).symm

/-- The matrix of a half word at given momenta of all its photons. -/
private theorem weightedHalf_eq_smul (T : LineAlgebra D 𝔄) (P : Photon → ScaledPhoton)
    {Z : Finset Photon} {w : List (Point 4)} (ν : Z → Fin D) (κ : Z → RealMomentum D)
    (x : sidePhotons Z w → RealMomentum D) (r : sidePhotons Z w → Fin D) (ξ : Photon → Momentum D)
    (j : Photon → Fin D) (hκ : ∀ i : Z, ξ i = scaledMomentum (P i).scale (κ i))
    (hν : ∀ i : Z, j i = ν i) (hm : ∀ i : sidePhotons Z w, ξ i = scaledMomentum (P i).scale (x i))
    (hj : ∀ i : sidePhotons Z w, j i = r i) :
    weightedHalf T P w (sidePhotons Z w) (extendByZero κ) (fun i => T.gamma (extendByZero ν i)) x
        r =
      photonDensities P x • halfProduct T w ξ (fun i => T.gamma (j i)) := by
  apply congrArg (fun a : 𝔄 => photonDensities P x • a)
  apply halfProduct_congr T w
  · intro i hi
    exact overrideOn_eq (fun i => scaledMomentum (P i).scale) ξ κ x hκ hm hi
  · intro i hi
    rw [← overrideOn_eq (fun _ k => k) j ν r hν hj hi]
    unfold overrideOn
    split <;> rfl

/-- The data of a half word at given momenta of all its photons. -/
private theorem halfKernel_eq_smul (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    {Z : Finset Photon} {w : List (Point 4)} (ν : Z → Fin D) (κ : Z → RealMomentum D)
    (x : sidePhotons Z w → RealMomentum D) (r : sidePhotons Z w → Fin D) (ξ : Photon → Momentum D)
    (j : Photon → Fin D) (hκ : ∀ i : Z, ξ i = scaledMomentum (P i).scale (κ i))
    (hν : ∀ i : Z, j i = ν i) (hm : ∀ i : sidePhotons Z w, ξ i = scaledMomentum (P i).scale (x i))
    (hj : ∀ i : sidePhotons Z w, j i = r i) :
    halfKernel R P Z w ν κ x r = photonDensities P x • halfData R w ξ j := by
  apply Prod.ext
  · exact weightedHalf_eq_smul R.lines P ν κ x r ξ j hκ hν hm hj
  · funext a
    by_cases ha : a = 0
    · simp [halfKernel, halfData, ha]
    · change (if a = 0 then 0 else
          (weightedHalf (R.dualLines a) P w (sidePhotons Z w) (extendByZero κ)
            (fun i => (R.dualLines a).gamma (extendByZero ν i)) x r).snd) =
        photonDensities P x • (if a = 0 then 0 else (halfDual R w ξ j a).snd)
      simp only [ha, ite_false]
      rw [weightedHalf_eq_smul (R.dualLines a) P ν κ x r ξ j hκ hν hm hj, TrivSqZeroExt.snd_smul]
      rfl

/-- The momentum of a photon in the coordinates of the two halves. -/
private theorem scaledMomenta_joinCoordinates (P : Photon → ScaledPhoton) {Z : Finset Photon}
    {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (u : HalfCoordinates (RealMomentum D) Z h g)
    (i : Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g))) :
    scaledMomenta P (joinCoordinates hh hd u) (photonsEquiv hh hd i).val =
      scaledMomentum (P (photonsEquiv hh hd i)).scale (Sum.elim u.1 (Sum.elim u.2.1 u.2.2) i) := by
  rw [scaledMomenta, dite_eq_left (photonsEquiv hh hd i).property]
  exact congrArg (scaledMomentum (P (photonsEquiv hh hd i)).scale)
      (joinCoordinates_photonsEquiv hh hd u i)

/-- The index of a photon in the coordinates of the two halves. -/
private theorem photonIndex_joinCoordinates {Z : Finset Photon} {h g : List (Point 4)}
    (hh : IsHalfWordOn Z h) (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g))
    (u : HalfCoordinates (Fin D) Z h g) (i : Z ⊕ ((sidePhotons Z h) ⊕ (sidePhotons Z g))) :
    photonIndex (joinCoordinates hh hd u) (photonsEquiv hh hd i).val =
      Sum.elim u.1 (Sum.elim u.2.1 u.2.2) i := by
  rw [photonIndex, dite_eq_left (photonsEquiv hh hd i).property]
  exact joinCoordinates_photonsEquiv hh hd u i

/-- The integrand of a word in the coordinates of the two halves. -/
private def separatedKernel [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool)
    (P : Photon → ScaledPhoton) (Z : Finset Photon) (h g : List (Point 4))
    (u : HalfCoordinates (RealMomentum D) Z h g) : ℂ :=
  photonDensities P u.1 * ∑ ν : Z → Fin D, projectionCLM R mag
    (∑ r, halfKernel R.opposite P Z g ν u.1 u.2.2 r) (∑ r, halfKernel R P Z h ν u.1 u.2.1 r)

/-- One term of the integrand: the projection of the data of the two halves. -/
private theorem projectionCLM_halfKernel [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool)
    (P : Photon → ScaledPhoton) {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (u : HalfCoordinates (RealMomentum D) Z h g)
    (j : HalfCoordinates (Fin D) Z h g) :
    let ξ := scaledMomenta P (joinCoordinates hh hd u)
    let r := photonIndex (joinCoordinates hh hd j)
    projectionCLM R mag (halfKernel R.opposite P Z g j.1 u.1 u.2.2 j.2.2)
        (halfKernel R P Z h j.1 u.1 u.2.1 j.2.1) =
      (photonDensities P u.2.1 * photonDensities P u.2.2) *
        projectionOfHalves R mag (halfData R.opposite g ξ r) (halfData R h ξ r) := by
  let ξ := scaledMomenta P (joinCoordinates hh hd u)
  let r := photonIndex (joinCoordinates hh hd j)
  have hκ (i : Z) : ξ i = scaledMomentum (P i).scale (u.1 i) :=
      scaledMomenta_joinCoordinates P hh hd u (.inl i)
  have hν (i : Z) : r i = j.1 i := photonIndex_joinCoordinates hh hd j (.inl i)
  have hleft := halfKernel_eq_smul R P j.1 u.1 u.2.1 j.2.1 ξ r hκ hν
    (fun i => scaledMomenta_joinCoordinates P hh hd u (.inr (.inl i)))
    (fun i => photonIndex_joinCoordinates hh hd j (.inr (.inl i)))
  have hright := halfKernel_eq_smul R.opposite P j.1 u.1 u.2.2 j.2.2 ξ r hκ hν
    (fun i => scaledMomenta_joinCoordinates P hh hd u (.inr (.inr i)))
    (fun i => photonIndex_joinCoordinates hh hd j (.inr (.inr i)))
  dsimp only
  rw [hleft, hright]
  simp only [map_smul, smul_apply, projectionCLM_apply, smul_eq_mul]
  ring

/-- The projection of two finite sums. -/
private theorem projectionCLM_sum_sum [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool)
    {J K : Type} [Fintype J] [Fintype K] (Y : K → HalfData D 𝔄ᵐᵒᵖ) (X : J → HalfData D 𝔄) :
    projectionCLM R mag (∑ s, Y s) (∑ r, X r) = ∑ r, ∑ s, projectionCLM R mag (Y s) (X r) := by
  simp only [map_sum, sum_apply]

/-- The integrand of a word is the separated one in the coordinates of the two halves. -/
private theorem wordKernel_joinCoordinates [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄) (mag : Bool)
    (P : Photon → ScaledPhoton) {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g))
    (u : HalfCoordinates (RealMomentum D) Z h g) :
    wordKernel R mag P h g (joinCoordinates hh hd u) = separatedKernel R mag P Z h g u := by
  let E := joinCoordinates (E := Fin D) hh hd
  unfold wordKernel separatedKernel
  rw [photonDensities_joinCoordinates P hh hd]
  rw [← E.toEquiv.sum_comp (fun j => projectionOfHalves R mag
    (halfData R.opposite g (scaledMomenta P (joinCoordinates hh hd u)) (photonIndex j))
    (halfData R h (scaledMomenta P (joinCoordinates hh hd u)) (photonIndex j)))]
  simp only [Fintype.sum_prod_type, projectionCLM_sum_sum, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
  have hE : E.toEquiv (ν, r, s) = joinCoordinates hh hd (ν, r, s) := rfl
  rw [hE, ← mul_assoc]
  exact (projectionCLM_halfKernel R mag P hh hd u (ν, r, s)).symm

/-- The integrand over the crossing photons: the projection of the integrals of the two halves. -/
private def crossingKernel (R : GammaRep D 𝔄) (mag : Bool) (P : Photon → ScaledPhoton)
    (Z : Finset Photon) (h g : List (Point 4)) (κ : Z → RealMomentum D) : ℂ :=
  photonDensities P κ * ∑ ν : Z → Fin D,
    projectionOfHalves R mag (halfKernelIntegral R.opposite P Z g ν κ)
    (halfKernelIntegral R P Z h ν κ)

/-- A bilinear form of two integrable functions of different variables is integrable. -/
private theorem integrable_bilinear_prod {E F X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [MeasureSpace X] [MeasureSpace Y]
    (B : E →L[ℂ] F →L[ℂ] ℂ) {f : X → E} {g : Y → F}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : X × Y => B (f p.1) (g p.2)) := by
  obtain ⟨C, _, hC⟩ := B.isBoundedBilinearMap.bound
  rw [Measure.volume_eq_prod]
  exact hf.op_fst_snd (op := fun a b => B a b) B.isBoundedBilinearMap.continuous ⟨C, hC⟩ hg

/-- The integrals over the photons of the two halves go through the projection. -/
private theorem integral_separatedKernel [FiniteDimensional ℂ 𝔄] [CompleteSpace 𝔄] (hD : Even D)
    (R : GammaRep D 𝔄) (mag : Bool) (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    {Z : Finset Photon} {h g : List (Point 4)} (hZ : Z.Nonempty) (hh : IsHalfWordOn Z h)
    (hg : IsHalfWordOn Z g) (κ : Z → RealMomentum D) :
    (∫ x : (sidePhotons Z h → RealMomentum D) × (sidePhotons Z g → RealMomentum D),
      separatedKernel R mag P Z h g (κ, x)) = crossingKernel R mag P Z h g κ := by
  let X (ν : Z → Fin D) (x : sidePhotons Z h → RealMomentum D) := ∑ r, halfKernel R P Z h ν κ x r
  let Y (ν : Z → Fin D) (x : sidePhotons Z g → RealMomentum D) :=
    ∑ r, halfKernel R.opposite P Z g ν κ x r
  have hx (ν : Z → Fin D) : Integrable (X ν) :=
    integrable_finsetSum _ fun r _ => integrable_halfKernel hD R P hP hZ hh ν κ r
  have hy (ν : Z → Fin D) : Integrable (Y ν) :=
    integrable_finsetSum _ fun r _ => integrable_halfKernel hD R.opposite P hP hZ hg ν κ r
  have hxy (ν : Z → Fin D) : Integrable (fun x : (sidePhotons Z h →
      RealMomentum D) × (sidePhotons Z g → RealMomentum D) =>
      projectionCLM R mag (Y ν x.2) (X ν x.1)) :=
    integrable_bilinear_prod (projectionCLM R mag).flip (hx ν) (hy ν)
  change (∫ x : (sidePhotons Z h → RealMomentum D) × (sidePhotons Z g → RealMomentum D),
      photonDensities P κ * ∑ ν, projectionCLM R mag (Y ν x.2) (X ν x.1)) =
    photonDensities P κ * ∑ ν, projectionOfHalves R mag (halfKernelIntegral R.opposite P Z g ν κ)
        (halfKernelIntegral R P Z h ν κ)
  rw [integral_const_mul, integral_finsetSum _ (fun ν _ => hxy ν)]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  change (∫ x : (sidePhotons Z h → RealMomentum D) × (sidePhotons Z g → RealMomentum D),
    (projectionCLM R mag).flip (X ν x.1) (Y ν x.2)) = _
  rw [Measure.volume_eq_prod, integral_prod_bilin _ (hx ν) (hy ν)]
  change projectionCLM R mag (∫ x, Y ν x) (∫ x, X ν x) = _
  rw [integral_halfKernel hD R P hP hZ hh ν κ, integral_halfKernel hD R.opposite P hP hZ hg ν κ]
  exact projectionCLM_apply R mag _ _

/-- **The integral over all photons** is an integral over the crossing photons only. -/
private theorem integral_wordKernel_eq [FiniteDimensional ℂ 𝔄] [CompleteSpace 𝔄] (hD : Even D)
    (R : GammaRep D 𝔄) (mag : Bool) (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    {Z : Finset Photon} {h g : List (Point 4)} (hZ : Z.Nonempty) (hh : IsHalfWordOn Z h)
    (hg : IsHalfWordOn Z g) (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g))
    (hi : Integrable (wordKernel R mag P h g)) :
    Integrable (crossingKernel R mag P Z h g) ∧
      (∫ x, wordKernel R mag P h g x) = ∫ κ, crossingKernel R mag P Z h g κ := by
  let E := joinCoordinates (E := RealMomentum D) hh hd
  have hE : MeasurePreserving E := measurePreserving_joinCoordinates hh hd
  have hi' := (hE.integrable_comp_emb E.measurableEmbedding).mpr hi
  have hs : Integrable (separatedKernel R mag P Z h g) := by
    simpa only [Function.comp_def, E, wordKernel_joinCoordinates R mag P hh hd] using hi'
  have hf := integral_separatedKernel hD R mag P hP hZ hh hg
  rw [Measure.volume_eq_prod] at hs
  refine ⟨by simpa only [hf] using hs.integral_prod_left, ?_⟩
  rw [← hE.integral_comp' (wordKernel R mag P h g)]
  simp only [E, wordKernel_joinCoordinates R mag P hh hd]
  rw [Measure.volume_eq_prod, integral_prod _ hs]
  simp only [hf]

/-- This integrand is the one of a pair of half words. -/
private theorem crossingKernel_eq_pairIntegrand (R : GammaRep D 𝔄) (mag : Bool) (t u : Times)
    (Z : Finset Photon) (h g : List (Point 4)) (κ : Z → RealMomentum D) :
    crossingKernel R mag (fun i => ⟨u i, t i⟩) Z h g κ = pairIntegrand R mag t u Z h g κ := by
  unfold crossingKernel pairIntegrand
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  cases mag
  · rfl
  · simp only [projectionOfHalves, projection, ite_true, halfKernelIntegral, GammaRep.momentTrace]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [ha', ite_false]
    rfl

end CrossingIntegral

end WordPair
open WordPair

/-- **A word with any number of crossing photons** is an integral over these photons of the
projection of its two halves. -/
theorem GammaRep.word_eq_integral_halves {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄]
    [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄] (hD : Even D) (R : GammaRep D 𝔄) (t : Times)
    (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales) (Z : Finset Photon) (hZ : Z.Nonempty)
    (h g : List (Point 4)) (hh : IsHalfWordOn Z h) (hg : IsHalfWordOn Z g)
    (hhg : Disjoint (sidePhotons Z h) (sidePhotons Z g)) (mag : Bool) :
    let v := h ++ [.external] ++ g.reverse
    let s : Times := fun i => t i / u i ^ 2
    Integrable (pairIntegrand R mag t u Z h g) ∧
    ((∏ i ∈ wordPhotons v, u i ^ (4 - (D : ℝ)) : ℝ) : ℂ) *
      (((∏ i ∈ wordPhotons v, s i) *
        (if mag then pauliReading v D s else chargeReading v D s) : ℝ) : ℂ) =
      ∫ x, pairIntegrand R mag t u Z h g x := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  let P : Photon → ScaledPhoton := fun i => ⟨u i, t i⟩
  have hP (i : Photon) : (P i).IsAdmissible := ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩
  have hr := hasScaledIntegral_wordKernel hD R P hP hh hg hhg mag
  have hf := integral_wordKernel_eq hD R mag P hP hZ hh hg hhg hr.1
  have hpair := funext (crossingKernel_eq_pairIntegrand R mag t u Z h g)
  have hj : joinHalves h g = h ++ [.external] ++ g.reverse := by
    simp [joinHalves, List.append_assoc]
  have he := hr.2.symm.trans hf.2
  rw [← hj]
  change Integrable (pairIntegrand R mag t u Z h g) ∧
    scaleFactor P D (wordPhotons (joinHalves h g)) *
      (((∏ i ∈ wordPhotons (joinHalves h g), scaledTimes P i) *
        (if mag then pauliReading (joinHalves h g) D (scaledTimes P)
          else chargeReading (joinHalves h g) D (scaledTimes P)) : ℝ) : ℂ) =
      ∫ x, pairIntegrand R mag t u Z h g x
  rw [← hpair]
  exact ⟨hf.1, he⟩

end

end QED.FourLoop.GroupV.SoftLimit

end
