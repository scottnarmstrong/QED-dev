/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestDiagonal
public import QED.ChainProof.SetDWardPower
public import QED.ChainProof.SetDWardWordIntegral
public import QED.ChainProof.SetDWardSlots
import QED.GradedProof.X0NsTerm

/-! # Integrability after attaching the open-line and photon factors -/

public section

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.TwoLoop.Bridge (electronNumerator propDenom photonPropagator_eq_mul)
open QED.OneLoop (electronPropagator photonPropagator)

private def sdWordOuterClass : Fin 5 → Fin 6 := ![0, 1, 2, 0, 2]

private def sdWordOuterRows : Fin 5 → Fin 3 → ℤ :=
  ![![-1, 0, 0], ![0, -1, 0], ![1, 1, 0], ![-1, 0, 0], ![-1, -1, 0]]

private def sdWordOuterOffsets (p q : Fin 4 → ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![0, 0, -q, p + q, p + q]

private def sdWordOuterMasses (P : Params) (m : ℝ) : Fin 5 → List ℝ :=
  ![[P.mγ, P.Λ], [P.mγ, P.Λ], [P.mγ, P.Λ], [m], [m]]

private def sdWordOuterDegrees : Fin 5 → ℕ := ![0, 0, 0, 1, 1]

private noncomputable def sdWordOuterNumerators (P : Params) (m : ℝ) (u : Fin 3 → Fin 4) :
    Fin 5 → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ :=
  let D j := Matrix.of fun _ _ =>
    ((Minkowski.metric (u j) (u j) * (P.Λ ^ 2 - P.mγ ^ 2) : ℝ) : ℂ)
  ![fun _ => D 0, fun _ => D 1, fun _ => D 2, electronNumerator m, electronNumerator m]

private def sdAppend {X : Type*} (F : Fin 5 → X) (G : Fin 4 → X) (i : Fin 9) : X :=
  Fin.addCases (motive := fun _ => X) F G i

private theorem sdWordOuter_rows (o : Bool) (i : Fin 5) :
    sdWordOuterRows i = sdWardRows o (sdWordOuterClass i) ∨
      sdWordOuterRows i = -sdWardRows o (sdWordOuterClass i) := by
  cases o <;> fin_cases i <;> decide +kernel

private theorem sdWordOuter_count (P : Params) (m : ℝ) (c : Fin 6) :
    (∑ i : Fin 5, if sdWordOuterClass i = c then
      2 * (sdWordOuterMasses P m i).length - sdWordOuterDegrees i else 0) =
      (![5, 4, 5, 0, 0, 0] : Fin 6 → ℕ) c := by
  fin_cases c <;> rfl

/-- Attaching the outer factors to a four-slot word reduces integrability to the merged
exponents of the three internal slots and the fixed exterior exponents. -/
theorem sd_joint_exterior_word (P : Params) (hε : 0 < P.ε) (m : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (K : ℂ)
    (o : Bool) (slot : Fin 4 → Fin 3) (off : Fin 4 → Fin 4 → ℝ)
    (ms : Fin 4 → List ℝ) (d : Fin 4 → ℕ) (H : Fin 4 → SetDSpinMatrix)
    (N : Fin 4 → (Fin 4 → ℝ) → SetDSpinMatrix)
    (hN : ∀ i r s, AffPoly (d i) (fun k => N i k r s))
    (hd : ∀ i, d i ≤ 2 * (ms i).length)
    (hc : BasisCrit (sdWardRows o) (fun c =>
      (![5, 4, 5, 0, 0, 0] : Fin 6 → ℕ) c +
        ∑ i : Fin 4, if (slot i).natAdd 3 = c then 2 * (ms i).length - d i else 0) 5) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3 fun ℓ =>
      K * sdExterior P m p q ℓ u α β *
        sdSlotTrace H (fun i =>
          let k := rowMom3 (sdWardRows o ((slot i).natAdd 3)) (off i) ℓ
          dProd P.ε (ms i) k • N i k) := by
  let cls : Fin 9 → Fin 6 := sdAppend sdWordOuterClass (fun i => (slot i).natAdd 3)
  let rows : Fin 9 → Fin 3 → ℤ :=
    sdAppend sdWordOuterRows (fun i => sdWardRows o ((slot i).natAdd 3))
  let offsets : Fin 9 → Fin 4 → ℝ := sdAppend (sdWordOuterOffsets p q) off
  let masses : Fin 9 → List ℝ := sdAppend (sdWordOuterMasses P m) ms
  let degree : Fin 9 → ℕ := sdAppend sdWordOuterDegrees d
  let numer : Fin 9 → (Fin 4 → ℝ) → SetDSpinMatrix :=
    sdAppend (sdWordOuterNumerators P m u) N
  have hr (i : Fin 9) : rows i = sdWardRows o (cls i) ∨ rows i = -sdWardRows o (cls i) := by
    refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
    · intro i
      simpa only [rows, cls, sdAppend, Fin.addCases_left] using sdWordOuter_rows o i
    · intro i
      simp only [rows, cls, sdAppend, Fin.addCases_right, true_or]
  have hn (i : Fin 9) (r s : Fin 4) :
      AffPoly (degree i) (fun k => numer i k r s) := by
    revert r s
    refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
    · intro i r s
      fin_cases i
      · exact AffPoly.const _
      · exact AffPoly.const _
      · exact AffPoly.const _
      · exact affPoly_of_affine (electronNumerator_affine m r s)
      · exact affPoly_of_affine (electronNumerator_affine m r s)
    · intro i r s
      simpa only [degree, numer, sdAppend, Fin.addCases_right] using hN i r s
  have hdeg (i : Fin 9) : degree i ≤ 2 * (masses i).length := by
    refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
    · intro i
      simp only [degree, masses, sdAppend, Fin.addCases_left]
      fin_cases i <;> simp [sdWordOuterDegrees, sdWordOuterMasses]
    · intro i
      simpa only [degree, masses, sdAppend, Fin.addCases_right] using hd i
  have hc' : BasisCrit (sdWardRows o)
      (fun c => ∑ i ∈ Finset.univ.filter (fun i => cls i = c),
        (2 * (masses i).length - degree i)) 5 := by
    convert hc using 2
    rename_i c
    rw [Finset.sum_filter]
    rw [Fin.sum_univ_add (a := 5) (b := 4)]
    simp only [cls, masses, degree, sdAppend, Fin.addCases_left, Fin.addCases_right,
      sdWordOuter_count]
  have h := sd_joint_matrixWord (fun i => Dirac.gamma (u i)) H α β K (sdWardRows o)
    cls rows hr offsets masses degree numer hn hdeg hc' hε
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  have he (r : Fin 5) :
      rowMom3 (rows (r.castAdd 4)) (offsets (r.castAdd 4)) ℓ =
        (![-ℓ 0, -ℓ 1, -(sdAbsorbed q ℓ 2), p + q - ℓ 0, p + sdAbsorbed q ℓ 2] :
          Fin 5 → _) r := by
    simp only [rows, offsets, sdAppend, Fin.addCases_left]
    fin_cases r <;> simp [sdWordOuterRows, sdWordOuterOffsets, rowMom3,
      Fin.sum_univ_three, sdAbsorbed] <;> abel
  let V (i : Fin 9) :=
    let k := rowMom3 (rows i) (offsets i) ℓ
    dProd P.ε (masses i) k • numer i k
  change sdMatrixWord (fun i => Dirac.gamma (u i)) H α β K V = _
  have hp (j : Fin 3) : V ((j.castLE (by decide : 3 ≤ 5)).castAdd 4) 0 0 =
      photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ j) (u j) (u j) := by
    simp only [V, he, masses, numer, sdAppend, Fin.addCases_left]
    fin_cases j <;> simp [sdWordOuterMasses, sdWordOuterNumerators, sdAbsorbed,
      dProd_cons, dProd_nil, photonPropagator_eq_mul _ _ hε.ne', Matrix.smul_apply,
      smul_eq_mul, mul_comm, mul_assoc]
  have h3 : V (3 : Fin 9) = electronPropagator m P.ε (p + q - ℓ 0) := by
    change V ((3 : Fin 5).castAdd 4) = _
    simp only [V, he, masses, numer, sdAppend, Fin.addCases_left]
    simp [sdWordOuterMasses, sdWordOuterNumerators, electronPropagator, electronNumerator,
      propDenom, dProd_cons, dProd_nil]
  have h4 : V (4 : Fin 9) = electronPropagator m P.ε (p + sdAbsorbed q ℓ 2) := by
    change V ((4 : Fin 5).castAdd 4) = _
    simp only [V, he, masses, numer, sdAppend, Fin.addCases_left]
    simp [sdWordOuterMasses, sdWordOuterNumerators, electronPropagator, electronNumerator,
      propDenom, dProd_cons, dProd_nil]
  have h₀ : V 0 0 0 = photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ 0) (u 0) (u 0) := hp 0
  have h₁ : V 1 0 0 = photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ 1) (u 1) (u 1) := hp 1
  have h₂ : V 2 0 0 = photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ 2) (u 2) (u 2) := hp 2
  have hC (i : Fin 4) :
      V (i.natAdd 5) =
        let k := rowMom3 (sdWardRows o ((slot i).natAdd 3)) (off i) ℓ
        dProd P.ε (ms i) k • N i k := by
    simp only [V, rows, offsets, masses, numer, sdAppend, Fin.addCases_right]
  unfold sdMatrixWord sdExterior sdSlotTrace
  rw [h₀, h₁, h₂, h3, h4, Fin.prod_univ_three]
  change _ * (H 0 * V ((0 : Fin 4).natAdd 5) * H 1 * V ((1 : Fin 4).natAdd 5) *
    H 2 * V ((2 : Fin 4).natAdd 5) * H 3 * V ((3 : Fin 4).natAdd 5)).trace = _
  rw [hC, hC, hC, hC]
  ring

end QED.ChainProof.SetDNest

end
