/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidParts
import QED.TotalProof.LblWordDirac

/-!
# The model words of the light-by-light term at a Wick point

`partAlgebra`: at fixed Euclidean loop momenta the Pauli projection of the model words of one
orientation and gap is the electron line contracted with the closed loop words of one order of the
photons. The electron mass is general, the loop mass is `1`.

The spin sums become matrix products, the two derivative terms of a slot combine into an insertion
of a gamma matrix, and the metric of the photon indices cancels the factors of the Wick rotation.
-/

public section

open Matrix Complex MvPolynomial
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDWordTrace (sdWordTraceSlot)
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection sdSlotTrace sdSlotGammas sdMatrixWord
  sdWardRows sdSlotMomentum)
open QED.Integration.LoopParam (lineMomentum)
open QED.Integration.LoopWick (wickArg)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl.Word

/-! ### Momenta and denominators -/

/-- The loop momentum of the canonical routing. -/
private def baseL (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2

/-- The loop line in place `i` after the external vertex. -/
private def loopQ (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  baseL o ℓ + loopBase (ℓ 0) (ℓ 0 + ℓ 1) (sdTraceLoopOrder (sigmaOf o g) i)

/-- The direction of the loop momenta in the model. -/
private def dirS (o : Bool) : ℝ := if o then 1 else -1

private def row (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 9 → Fin 4 → ℝ :=
  Fin.addCases (motive := fun _ => _) ![ℓ 0, ℓ 1, ℓ 0 + ℓ 1, -ℓ 0, -(ℓ 0 + ℓ 1)]
    (fun i : Fin 4 => dirS o • loopQ o g ℓ (sdWordTraceSlot g i))

private theorem row_eq (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) (μ : Fin 4) :
    ∑ s, sdParamAlpha o g i s * ℓ s μ = row o g ℓ i μ := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro i
    have hc : sdParamClass g (i.castAdd 4) = (![0, 1, 2, 0, 2] : Fin 5 → Fin 6) i :=
      Fin.addCases_left i
    have hr : row o g ℓ (i.castAdd 4) =
        (![ℓ 0, ℓ 1, ℓ 0 + ℓ 1, -ℓ 0, -(ℓ 0 + ℓ 1)] : Fin 5 → Fin 4 → ℝ) i := Fin.addCases_left i
    rw [hr]
    simp only [sdParamAlpha, sdParamRows, hc]
    cases o <;> fin_cases i <;>
      norm_num [sdWardRows, Fin.sum_univ_three, Fin.castAdd, Fin.ext_iff]
  · intro i
    have hr : row o g ℓ (i.natAdd 5) = dirS o • loopQ o g ℓ (sdWordTraceSlot g i) :=
      Fin.addCases_right i
    have h := congrFun (sd_param_inner_momentum o g 0 0 ℓ i) μ
    have hz : sdParamOffsets g 0 0 (i.natAdd 5) = 0 := by
      simp [sdParamOffsets, Fin.addCases_right]
    rw [lineMomentum, hz, Pi.zero_apply, add_zero] at h
    rw [h, hr]
    cases o <;> fin_cases g <;> fin_cases i <;>
      simp [sdSlotMomentum, sdSlots, dirS, loopQ, baseL, loopBase, sigmaOf, sdWordTraceSlot,
        sdTraceLoopOrder, Fin.add_def] <;> ring

/-- The complex line momenta in Euclidean components. -/
private noncomputable def mom (o : Bool) (g : Fin 3) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    Fin 9 → Fin 4 → ℂ :=
  fun i => (![0, 0, 0, restE m, restE m, 0, 0, 0, 0] : Fin 9 → Fin 4 → ℂ) i + castE (row o g ℓ i)

private theorem line_eq (o : Bool) (g : Fin 3) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    sdComplexLine (sdParamAlpha o g) (sdParamOffsets g (restMomentum m) 0) (wickArg ℓ) i =
      wick (mom o g m ℓ i) := by
  funext μ
  have hz (s : Fin 3) : wickArg ℓ (s, μ) = phase μ * (ℓ s μ : ℂ) := by
    by_cases h : μ = 0 <;> simp [wickArg, phase, h]
  have hs : (∑ s, (sdParamAlpha o g i s : ℂ) * wickArg ℓ (s, μ)) =
      phase μ * (row o g ℓ i μ : ℂ) := by
    rw [← row_eq, ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hz, ofReal_mul]; ring
  have hp : (sdParamOffsets g (restMomentum m) 0 i μ : ℂ) =
      phase μ * (![0, 0, 0, restE m, restE m, 0, 0, 0, 0] : Fin 9 → Fin 4 → ℂ) i μ := by
    have h : sdParamOffsets g (restMomentum m) 0 i =
        (![0, 0, 0, restMomentum m, restMomentum m, 0, 0, 0, 0] : Fin 9 → Fin 4 → ℝ) i := by
      fin_cases i <;> simp [sdParamOffsets, Fin.addCases, Fin.castLT]
    have hr : (restMomentum m μ : ℂ) = phase μ * restE m μ := by
      have : I * (I * (m : ℂ)) = -m := by rw [← mul_assoc, I_mul_I, neg_one_mul]
      fin_cases μ <;> simp [restMomentum, restE, phase, this]
    rw [h]
    fin_cases i <;> first | exact hr | simp
  rw [sdComplexLine, hs, hp, wick, mom, Pi.add_apply, castE]
  ring

/-- The nine denominators at a Wick point. -/
private noncomputable def den (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) : ℂ :=
  lineE (sdParamAlpha o g) (![0, 0, 0, m, m, 0, 0, 0, 0] : Fin 9 → ℝ) (sdParamMasses γ m 1) i ℓ

private theorem den_row (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 9) : den o g γ m ℓ i =
      (sqE (row o g ℓ i) + sdParamMasses γ m 1 i ^ 2 -
        (![0, 0, 0, m, m, 0, 0, 0, 0] : Fin 9 → ℝ) i ^ 2 : ℝ) -
      2 * I * ((![0, 0, 0, m, m, 0, 0, 0, 0] : Fin 9 → ℝ) i : ℝ) * (row o g ℓ i 0 : ℝ) := by
  have h : (fun μ => ∑ s, sdParamAlpha o g i s * ℓ s μ) = row o g ℓ i := funext (row_eq o g ℓ i)
  rw [den, lineE, h, row_eq]

private theorem sqE_neg (v : Fin 4 → ℝ) : sqE (-v) = sqE v := by simp [sqE]

private theorem den_open (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    den o g γ m ℓ 0 = (sqE (ℓ 0) + γ 0 ^ 2 : ℝ) ∧ den o g γ m ℓ 1 = (sqE (ℓ 1) + γ 1 ^ 2 : ℝ) ∧
    den o g γ m ℓ 2 = (sqE (ℓ 0 + ℓ 1) + γ 2 ^ 2 : ℝ) ∧
    den o g γ m ℓ 3 = electronDen m (ℓ 0) ∧ den o g γ m ℓ 4 = electronDen m (ℓ 0 + ℓ 1) := by
  have h₀ : row o g ℓ 0 = ℓ 0 := rfl
  have h₁ : row o g ℓ 1 = ℓ 1 := rfl
  have h₂ : row o g ℓ 2 = ℓ 0 + ℓ 1 := rfl
  have h₃ : row o g ℓ 3 = -ℓ 0 := rfl
  have h₄ : row o g ℓ 4 = -(ℓ 0 + ℓ 1) := rfl
  simp only [den_row, h₀, h₁, h₂, h₃, h₄, sqE_neg, electronDen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sdParamMasses]
  ring

private theorem den_loop (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 4) :
    den o g γ m ℓ (i.natAdd 5) = (1 + sqE (loopQ o g ℓ (sdWordTraceSlot g i)) : ℝ) := by
  have h : row o g ℓ (i.natAdd 5) = dirS o • loopQ o g ℓ (sdWordTraceSlot g i) :=
    Fin.addCases_right i
  have hs (v : Fin 4 → ℝ) : sqE (dirS o • v) = sqE v := by cases o <;> simp [dirS, sqE]
  have hM : sdParamMasses γ m 1 (i.natAdd 5) = 1 := by fin_cases i <;> rfl
  have he : (![0, 0, 0, m, m, 0, 0, 0, 0] : Fin 9 → ℝ) (i.natAdd 5) = 0 := by fin_cases i <;> rfl
  rw [den_row, h, hs, hM, he]
  push_cast
  ring

/-! ### Matrix words -/

/-- The matrix of a line of the word, with its denominators. -/
private noncomputable def wordV (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) : Spin :=
  ((den o g γ m ℓ i)⁻¹ * if i = j.natAdd 5 ∧ bump = true then (den o g γ m ℓ i)⁻¹ else 1) •
    Matrix.of fun r s => eval (wick (mom o g m ℓ i))
      (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some bump) j (fun _ => (r, s)) i)

private theorem vec_local {T : Type*} (x : T) (F : Fin 4 × Fin 4 → T)
    (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 5) :
    (![x, x, x, F (rs (i.castAdd 4)), F (rs (i.castAdd 4))] : Fin 5 → T) i =
      (![x, x, x, F (rs 3), F (rs 4)] : Fin 5 → T) i := by
  fin_cases i <;> rfl

private theorem wordPoly_local (m : ℝ) (ρ : Fin 4) (g : Fin 3) (mode : Option Bool) (j : Fin 4)
    (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) :
    sdParamWordPoly m 1 (sdRaisedDirection ρ) false g mode j (fun _ => rs i) i =
      sdParamWordPoly m 1 (sdRaisedDirection ρ) false g mode j rs i := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro i
    simp only [sdParamWordPoly, Fin.addCases_left]
    exact vec_local 1 (fun q => sdElectronPoly m q.1 q.2) rs i
  · intro i
    simp only [sdParamWordPoly, Fin.addCases_right]

private theorem wordE_eq (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    wordE o g γ m ρ bump j rs K ℓ =
      eval (wickArg ℓ) (sdProductPoly (sdParamAlpha o g) (sdParamOffsets g (restMomentum m) 0)
        (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some bump) j rs) K) *
      (∏ i, (den o g γ m ℓ i)⁻¹) *
      (if bump then (den o g γ m ℓ (j.natAdd 5))⁻¹ else 1) := rfl

private theorem wordE_prod (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    wordE o g γ m ρ bump j rs K ℓ =
      K * ∏ i, wordV o g γ m ρ bump j ℓ i (rs i).1 (rs i).2 := by
  have hw : (∏ i : Fin 9, if i = j.natAdd 5 ∧ bump = true then (den o g γ m ℓ i)⁻¹ else 1) =
      if bump then (den o g γ m ℓ (j.natAdd 5))⁻¹ else 1 := by
    cases bump <;> simp
  have hV (i : Fin 9) : wordV o g γ m ρ bump j ℓ i (rs i).1 (rs i).2 =
      ((den o g γ m ℓ i)⁻¹ * if i = j.natAdd 5 ∧ bump = true then (den o g γ m ℓ i)⁻¹ else 1) *
        eval (wick (mom o g m ℓ i))
          (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some bump) j rs i) := by
    rw [← wordPoly_local]
    rfl
  rw [wordE_eq, sd_productPoly_eval]
  simp only [hV, Finset.prod_mul_distrib, hw, line_eq]
  ring

private theorem sum_words (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (G : Fin 3 → Spin) (H : Fin 4 → Spin)
    (α β : Fin 4) (K : ℂ) :
    ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, wordE o g γ m ρ bump j (sdParamSpinPairs a b)
        (K * sdParamSpinCoeff G H α β a b) ℓ =
      sdMatrixWord G H α β K (wordV o g γ m ρ bump j ℓ) := by
  rw [sd_matrixWord_eq_sumSpin]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => wordE_prod ..

private theorem matrixWord_eq (G : Fin 3 → Spin) (H : Fin 4 → Spin) (α β : Fin 4) (K : ℂ)
    (V : Fin 9 → Spin) : sdMatrixWord G H α β K V =
      K * V 0 0 0 * V 1 0 0 * V 2 0 0 * (G 0 * V 3 * G 1 * V 4 * G 2) α β *
        sdSlotTrace H (fun i => V (i.natAdd 5)) := rfl

private theorem wordV_photon (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 3) :
    wordV o g γ m ρ bump j ℓ (i.castLE (by decide)) 0 0 =
      (den o g γ m ℓ (i.castLE (by decide)))⁻¹ := by
  have h : (i.castLE (by decide) : Fin 9) ≠ j.natAdd 5 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hp : sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some bump) j (fun _ => (0, 0))
      (i.castLE (by decide)) = 1 := by fin_cases i <;> rfl
  simp [wordV, h, hp]

private theorem wordV_open (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    wordV o g γ m ρ bump j ℓ 3 = (electronDen m (ℓ 0))⁻¹ • numE m (restE m - castE (ℓ 0)) ∧
    wordV o g γ m ρ bump j ℓ 4 =
      (electronDen m (ℓ 0 + ℓ 1))⁻¹ • numE m (restE m - castE (ℓ 0 + ℓ 1)) := by
  have hc (v : Fin 4 → ℝ) : restE m + castE (-v) = restE m - castE v := by
    funext μ; simp [castE, sub_eq_add_neg]
  have h₃ : (3 : Fin 9) ≠ j.natAdd 5 := by fin_cases j <;> decide
  have h₄ : (4 : Fin 9) ≠ j.natAdd 5 := by fin_cases j <;> decide
  have m₃ : mom o g m ℓ 3 = restE m - castE (ℓ 0) := hc (ℓ 0)
  have m₄ : mom o g m ℓ 4 = restE m - castE (ℓ 0 + ℓ 1) := hc (ℓ 0 + ℓ 1)
  obtain ⟨-, -, -, d₃, d₄⟩ := den_open o g γ m ℓ
  constructor
  · rw [wordV, d₃, m₃]
    simp only [h₃, false_and, ite_false, mul_one]
    congr 1
    ext r s
    exact eval_electronPoly m _ r s
  · rw [wordV, d₄, m₄]
    simp only [h₄, false_and, ite_false, mul_one]
    congr 1
    ext r s
    exact eval_electronPoly m _ r s

/-- The numerator of a loop line in the direction of the model. -/
private noncomputable def slotN (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) : Spin :=
  numE 1 (castE (dirS o • loopQ o g ℓ i))

private theorem natAdd_inj (i j : Fin 4) : (i.natAdd 5 : Fin 9) = j.natAdd 5 ↔ i = j :=
  ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg _⟩

private theorem mom_loop (o : Bool) (g : Fin 3) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 4) :
    mom o g m ℓ (i.natAdd 5) = castE (dirS o • loopQ o g ℓ (sdWordTraceSlot g i)) := by
  have h : row o g ℓ (i.natAdd 5) = dirS o • loopQ o g ℓ (sdWordTraceSlot g i) :=
    Fin.addCases_right i
  have he : (![0, 0, 0, restE m, restE m, 0, 0, 0, 0] : Fin 9 → Fin 4 → ℂ) (i.natAdd 5) = 0 := by
    fin_cases i <;> rfl
  rw [mom, h, he, zero_add]

private theorem wordV_other (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (bump : Bool) (j i : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (h : i ≠ j) :
    wordV o g γ m ρ bump j ℓ (i.natAdd 5) =
      (den o g γ m ℓ (i.natAdd 5))⁻¹ • slotN o g ℓ (sdWordTraceSlot g i) := by
  simp only [wordV, natAdd_inj, h, false_and, ite_false, mul_one, mom_loop]
  congr 1
  ext r s
  simp only [Matrix.of_apply, sdParamWordPoly, Fin.addCases_right, sdParamSlotPoly, h, ite_false,
    sdParamMask, Bool.false_and, sdUnchangedSlotPoly, Bool.false_eq_true, eval_electronPoly, slotN]

/-- The two terms of the derivative at a slot add up to an insertion. -/
private theorem wordV_insert (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4)
    (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    let d := (den o g γ m ℓ (j.natAdd 5))⁻¹
    let N := slotN o g ℓ (sdWordTraceSlot g j)
    wordV o g γ m ρ false j ℓ (j.natAdd 5) + wordV o g γ m ρ true j ℓ (j.natAdd 5) =
      (d * (-phase ρ * d)) • (N * gammaE ρ * N) := by
  intro d N
  let v := castE (dirS o • loopQ o g ℓ (sdWordTraceSlot g j))
  have hf : wordV o g γ m ρ false j ℓ (j.natAdd 5) = d • (-(phase ρ • gammaE ρ)) := by
    simp only [wordV, Bool.false_eq_true, and_false, ite_false, mul_one]
    congr 1
    ext r s
    simp only [Matrix.of_apply, sdParamWordPoly, Fin.addCases_right, sdParamSlotPoly, ite_true,
      sdParamMask, Bool.false_and, Bool.false_eq_true, ite_false, eval_C,
      QED.ChainProof.SetDNest.sd_slash_raisedDirection, gamma_eq, Matrix.neg_apply]
  have ht : wordV o g γ m ρ true j ℓ (j.natAdd 5) = (d * d) • ((-2 * (phase ρ * v ρ)) • N) := by
    simp only [wordV, and_self, ite_true, mom_loop]
    congr 1
    ext r s
    simp only [Matrix.of_apply, sdParamWordPoly, Fin.addCases_right, sdParamSlotPoly, ite_true,
      sdParamMask, Bool.false_and, sdUnchangedSlotPoly, Bool.false_eq_true, ite_false, map_mul,
      eval_C, eval_dotPoly, eval_electronPoly, Matrix.smul_apply, smul_eq_mul, N, v, slotN]
  have hD : (1 : ℂ) + ∑ μ, v μ ^ 2 = den o g γ m ℓ (j.natAdd 5) := by
    have hs (w : Fin 4 → ℝ) : sqE (dirS o • w) = sqE w := by cases o <;> simp [dirS, sqE]
    rw [den_loop, ← hs]
    simp [v, castE, sqE]
  have hd : d * den o g γ m ℓ (j.natAdd 5) = 1 := by
    refine inv_mul_cancel₀ ?_
    rw [den_loop]
    refine ofReal_ne_zero.mpr (ne_of_gt ?_)
    have : 0 ≤ sqE (loopQ o g ℓ (sdWordTraceSlot g j)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  rw [hf, ht, show N * gammaE ρ * N = _ from numE_sandwich v ρ, hD, smul_add, smul_smul, smul_smul,
    smul_smul, smul_neg, ← neg_smul, smul_smul]
  change _ + _ = _ + (d * (-phase ρ * d) * (2 * v ρ)) • N
  congr 1
  · congr 1
    linear_combination -(-phase ρ * d) * hd
  · congr 1
    ring

/-- The closed trace of the model at one slot. -/
private theorem closed_bumps (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (a : Fin 3 → Fin 4)
    (μ ρ j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ∑ bump : Bool, sdSlotTrace (sdParamGammas o g a (gamma μ))
        (fun i => wordV o g γ m ρ bump j ℓ (i.natAdd 5)) =
      phase μ * phase ρ * (∏ i, phase (a i)) * (sdTraceRouteSign (sigmaOf o g) *
        loopRaw (sigmaOf o g) (sdWordTraceSlot g j) (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ) := by
  let H := sdParamGammas o g a (gamma μ)
  let d (i : Fin 4) := (den o g γ m ℓ (i.natAdd 5))⁻¹
  let N (i : Fin 4) := slotN o g ℓ (sdWordTraceSlot g i)
  let F (bump : Bool) (i : Fin 4) := wordV o g γ m ρ bump j ℓ (i.natAdd 5)
  let S (i : Fin 4) := d i • N i
  have hF (bump : Bool) : F bump = Function.update S j (F bump j) := by
    funext i
    by_cases h : i = j
    · simp [h]
    · rw [Function.update_of_ne h]
      exact wordV_other o g γ m ρ bump j i ℓ h
  let A (i : Fin 4) := if i = j then N i * gammaE ρ * N i else N i
  let z (i : Fin 4) := d i * (if i = j then -phase ρ * d j else 1)
  have hA : Function.update S j (F false j + F true j) = fun i => z i • A i := by
    funext i
    by_cases h : i = j
    · subst i
      rw [Function.update_self, show F false j + F true j = _ from wordV_insert o g γ m ρ j ℓ]
      simp only [z, A, ite_true, d, N]
    · simp [z, A, S, h]
  have hz : (∏ i, z i) = -phase ρ * ((∏ i, d i) * d j) := by
    simp only [z, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring
  change (∑ bump : Bool, sdSlotTrace H (F bump)) = _
  rw [Fintype.sum_bool, add_comm, hF false, hF true, slotTrace_add, hA, slotTrace_smul, hz,
    show sdSlotTrace H A = _ from slotTrace_closedE o g a μ ρ j (slotN o g ℓ)]
  let V : Fin 4 → Spin := fun i => numE 1 (castE (loopQ o g ℓ i))
  let a' : Fin 4 → Fin 4 := ![μ, a (sdTracePhotonOrder (sigmaOf o g) 0),
    a (sdTracePhotonOrder (sigmaOf o g) 1), a (sdTracePhotonOrder (sigmaOf o g) 2)]
  have ha : ![gammaE μ, gammaE (a (sdTracePhotonOrder (sigmaOf o g) 0)),
      gammaE (a (sdTracePhotonOrder (sigmaOf o g) 1)),
      gammaE (a (sdTracePhotonOrder (sigmaOf o g) 2))] = fun i => gammaE (a' i) := by
    funext i; fin_cases i <;> rfl
  have hflip : closedE (slotN o g ℓ) (fun i => gammaE (a' i)) (gammaE ρ) (sdWordTraceSlot g j) =
      -sdTraceRouteSign (sigmaOf o g) *
        closedE V (fun i => gammaE (a' i)) (gammaE ρ) (sdWordTraceSlot g j) := by
    cases o
    · have hs : sdTraceRouteSign (sigmaOf false g) = 1 := by
        fin_cases g <;> simp [sigmaOf, sdTraceRouteSign]
      have hN : slotN false g ℓ = fun i => numE 1 (-castE (loopQ false g ℓ i)) := by
        funext i
        rw [slotN]
        congr 1
        funext ν
        simp [castE, dirS]
      rw [hs, hN, closedE_neg, neg_one_mul]
    · have hs : sdTraceRouteSign (sigmaOf true g) = -1 := by
        fin_cases g <;> simp [sigmaOf, sdTraceRouteSign]
      have hN : slotN true g ℓ = V := by
        funext i
        simp [slotN, dirS, V]
      rw [hs, hN, neg_neg, one_mul]
  have hden : (((∏ i, (1 + sqE (baseL o ℓ + loopBase (ℓ 0) (ℓ 0 + ℓ 1)
      (loopLine (sigmaOf o g) (sdWordTraceSlot g j) i))) : ℝ) : ℂ))⁻¹ = (∏ i, d i) * d j := by
    let f (i : Fin 4) : ℂ := ((1 + sqE (loopQ o g ℓ i) : ℝ) : ℂ)⁻¹
    have hd (i : Fin 4) : d i = f (sdWordTraceSlot g i) := by simp only [d, f, den_loop]
    have hb : Function.Bijective (sdWordTraceSlot g) := by
      unfold sdWordTraceSlot
      exact (Equiv.addRight _).bijective
    have h₅ (k : Fin 4) : (∏ i : Fin 5, f (k.predAbove i)) = (∏ i, f i) * f k := by
      fin_cases k <;> simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      · change f 0 * (f 0 * (f 1 * (f 2 * f 3))) = f 0 * (f 1 * (f 2 * f 3)) * f 0
        ring
      · change f 0 * (f 1 * (f 1 * (f 2 * f 3))) = f 0 * (f 1 * (f 2 * f 3)) * f 1
        ring
      · change f 0 * (f 1 * (f 2 * (f 2 * f 3))) = f 0 * (f 1 * (f 2 * f 3)) * f 2
        ring
      · change f 0 * (f 1 * (f 2 * (f 3 * f 3))) = f 0 * (f 1 * (f 2 * f 3)) * f 3
        ring
    simp only [hd]
    rw [hb.prod_comp f, ← h₅, ofReal_prod, ← Finset.prod_inv_distrib]
    rfl
  have hraw : loopRaw (sigmaOf o g) (sdWordTraceSlot g j) (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ =
      closedE V (fun i => gammaE (a' i)) (gammaE ρ) (sdWordTraceSlot g j) *
        ((∏ i, d i) * d j) := by
    rw [loopRaw, hden, loopWord_eq (sigmaOf o g) (sdWordTraceSlot g j) a μ ρ
      (fun q => numE 1 (castE (baseL o ℓ + loopBase (ℓ 0) (ℓ 0 + ℓ 1) q))), ha]
    rfl
  rw [ha, hflip, hraw]
  ring

/-! ### The projection -/

/-- The electron word with Euclidean vertices. -/
private noncomputable def openE (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (a : Fin 3 → Fin 4) : Spin :=
  gammaE (a 0) * numE m (restE m - castE (ℓ 0)) * gammaE (a 1) *
    numE m (restE m - castE (ℓ 0 + ℓ 1)) * gammaE (a 2)

private noncomputable def photons (γ : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ((1 / ((sqE (ℓ 0) + γ 0 ^ 2) * (sqE (ℓ 1) + γ 1 ^ 2) *
    (sqE (ℓ 0 + ℓ 1) + γ 2 ^ 2)) : ℝ) : ℂ)

private theorem word_entry (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (a : Fin 3 → Fin 4)
    (μ ρ j α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ∑ bump : Bool, ∑ s : SdOpenSpin, ∑ t : SdClosedSpin,
        wordE o g γ m ρ bump j (sdParamSpinPairs s t)
          ((∏ i, sdParamPhotonFactor a i false) *
            sdParamSpinCoeff (fun i => gamma (a i)) (sdParamGammas o g a (gamma μ)) α β s t) ℓ =
      phase μ * phase ρ * (photons γ ℓ * (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹ *
        openE m ℓ a α β * (sdTraceRouteSign (sigmaOf o g) *
        loopRaw (sigmaOf o g) (sdWordTraceSlot g j) (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ)) := by
  simp only [sum_words]
  let P := ∏ i, phase (a i)
  let K := ∏ i, sdParamPhotonFactor a i false
  have hK : K * P * P = 1 := by
    simp only [K, P, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [sdParamPhotonFactor, Bool.false_eq_true, ite_false, mul_one]
    exact metric_phase (a i)
  have hG : gamma (a 0) * numE m (restE m - castE (ℓ 0)) * gamma (a 1) *
      numE m (restE m - castE (ℓ 0 + ℓ 1)) * gamma (a 2) = P • openE m ℓ a := by
    simp only [gamma_eq, openE, P, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Fin.prod_univ_three]
    congr 1
    ring
  have hw (bump : Bool) : sdMatrixWord (fun i => gamma (a i)) (sdParamGammas o g a (gamma μ)) α β K
      (wordV o g γ m ρ bump j ℓ) =
      K * P * photons γ ℓ * (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹ *
        openE m ℓ a α β * sdSlotTrace (sdParamGammas o g a (gamma μ))
          (fun i => wordV o g γ m ρ bump j ℓ (i.natAdd 5)) := by
    obtain ⟨d₀, d₁, d₂, -, -⟩ := den_open o g γ m ℓ
    obtain ⟨v₃, v₄⟩ := wordV_open o g γ m ρ bump j ℓ
    have v₀ : wordV o g γ m ρ bump j ℓ 0 0 0 = _ := wordV_photon o g γ m ρ bump j ℓ 0
    have v₁ : wordV o g γ m ρ bump j ℓ 1 0 0 = _ := wordV_photon o g γ m ρ bump j ℓ 1
    have v₂ : wordV o g γ m ρ bump j ℓ 2 0 0 = _ := wordV_photon o g γ m ρ bump j ℓ 2
    have e₀ : wordV o g γ m ρ bump j ℓ 0 0 0 = ((sqE (ℓ 0) + γ 0 ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [v₀, ← d₀]; rfl
    have e₁ : wordV o g γ m ρ bump j ℓ 1 0 0 = ((sqE (ℓ 1) + γ 1 ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [v₁, ← d₁]; rfl
    have e₂ : wordV o g γ m ρ bump j ℓ 2 0 0 = ((sqE (ℓ 0 + ℓ 1) + γ 2 ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [v₂, ← d₂]; rfl
    rw [matrixWord_eq]
    generalize sdSlotTrace _ _ = T
    rw [e₀, e₁, e₂, v₃, v₄]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hG, Matrix.smul_apply, smul_eq_mul, photons]
    push_cast
    simp only [one_div, mul_inv]
    ring
  rw [Finset.sum_congr rfl fun bump _ => hw bump, ← Finset.mul_sum, closed_bumps]
  change K * P * _ * _ * _ * (_ * P * _) = _
  linear_combination (phase μ * phase ρ * (photons γ ℓ *
    (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹ * openE m ℓ a α β *
    (sdTraceRouteSign (sigmaOf o g) * loopRaw (sigmaOf o g) (sdWordTraceSlot g j) (ℓ 0)
      (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ))) * hK

private theorem active_sum (o : Bool) (g : Fin 3) (f : Fin 4 → ℂ) :
    (∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), f (sdWordTraceSlot g j)) =
      ((sdTraceActiveSlots (sigmaOf o g)).map f).sum := by
  cases o <;> fin_cases g <;>
    norm_num [Finset.sum_filter, Fin.sum_univ_four, sdSlots, sdWordTraceSlot, sigmaOf,
      sdTraceActiveSlots, Fin.add_def, add_assoc]

private theorem sum_photon_indices (f : (Fin 3 → Fin 4) → ℂ) :
    ∑ u₁, ∑ u₀, ∑ u₂, f ![u₀, u₁, u₂] = ∑ a, f a := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ (Fin 3 → Fin 4) :=
    { toFun := fun u => ![u.2.1, u.1, u.2.2]
      invFun := fun a => (a 1, a 0, a 2)
      left_inv := fun _ => rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_rotate (f : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ) :
    ∑ u, ∑ ρ, ∑ a, f a u ρ = ∑ a, ∑ u, ∑ ρ, f a u ρ := by
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3 → Fin 4))]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

end QED.TotalProof.Lbl.Word

namespace QED.TotalProof.Lbl

open Word in
/-- The projected model words of one orientation and gap at a Wick point. -/
theorem partAlgebra : PartAlgebra := by
  intro o g γ m ℓ hm _ _ _
  let R (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ := sdTraceRouteSign (sigmaOf o g) *
    ((sdTraceActiveSlots (sigmaOf o g)).map fun j =>
      loopRaw (sigmaOf o g) j (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a u ρ).sum
  let c : ℂ := photons γ ℓ * (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹
  let W (μ ρ : Fin 4) : Spin := ∑ a, (c * R a μ ρ) • openE m ℓ a
  have hW : (fun μ ρ => Matrix.of fun α β =>
      ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
            wordE o g γ m ρ bump j (sdParamSpinPairs a b)
              ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
                sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                  (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b) ℓ) =
      fun μ ρ => (phase μ * phase ρ) • W μ ρ := by
    funext μ ρ
    ext α β
    simp only [Matrix.of_apply, word_entry]
    rw [sum_photon_indices (fun a => ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2),
      phase μ * phase ρ * (photons γ ℓ * (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹ *
        openE m ℓ a α β * (sdTraceRouteSign (sigmaOf o g) *
        loopRaw (sigmaOf o g) (sdWordTraceSlot g j) (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ)))]
    simp only [W, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [active_sum o g fun j => loopRaw (sigmaOf o g) j (ℓ 0) (ℓ 0 + ℓ 1) (baseL o ℓ) a μ ρ]
    ring
  rw [hW, covariantPauliValue_wick hm.ne']
  change _ = 1 / (48 * (m : ℂ)) * photons γ ℓ * ∑ a, ∑ u, ∑ ρ,
    electronLine m (ℓ 0) (ℓ 0 + ℓ 1) a u ρ * R a u ρ
  have hL (a : Fin 3 → Fin 4) (u ρ : Fin 4) : (openE m ℓ a * pauliE m u ρ).trace *
      (electronDen m (ℓ 0) * electronDen m (ℓ 0 + ℓ 1))⁻¹ =
      electronLine m (ℓ 0) (ℓ 0 + ℓ 1) a u ρ := by
    rw [electronLine, div_eq_mul_inv, openE]
  rw [mul_assoc]
  congr 1
  simp only [W, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum, ← hL]
  rw [sum_rotate fun a u ρ => c * R a u ρ * (openE m ℓ a * pauliE m u ρ).trace]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  ring

end QED.TotalProof.Lbl

end
