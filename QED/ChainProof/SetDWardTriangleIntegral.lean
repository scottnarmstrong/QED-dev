/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardExteriorIntegral
public import QED.ChainProof.SetALinkInt
import QED.GradedProof.X0BlockGen
import QED.GradedProof.VP2VPin

/-! # The subtracted triangle primitives in the anchored Ward identity -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.TwoLoop.Bridge (propDenom electronNumerator)
open QED.GradedProof.VP2 (tr3 p3E0 p3E2 tr3_eq isOddG_gamma)
open QED.ChainProof.SetALink (IntHypA)
open QED.OneLoop (electronPropagator)

/-- The momentum in each of the triangle's three slots, starting at its origin. -/
@[expose] def sdTriangleMomentum (o : Bool) (q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 3) : Fin 4 → ℝ :=
  (![ℓ 2, ℓ 2 - ℓ (if o then 1 else 0), ℓ 2 - ℓ 0 - ℓ 1] : Fin 3 → _) i + q

theorem sd_triangle_rowMomentum (o : Bool) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 3) :
    rowMom3 (sdWardRows o (i.natAdd 3)) q ℓ = sdTriangleMomentum o q ℓ i := by
  cases o <;> fin_cases i <;>
    simp [sdWardRows, sdTriangleMomentum, rowMom3, Fin.sum_univ_three] <;> abel

/-- Attach the exterior and arbitrary rational factors to the three slots of a triangle. -/
theorem sd_joint_triangle_word (P : Params) (hε : 0 < P.ε) (m : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (K : ℂ) (o : Bool) (A B C : SetDSpinMatrix)
    (ms : Fin 3 → List ℝ) (d : Fin 3 → ℕ) (N : Fin 3 → (Fin 4 → ℝ) → SetDSpinMatrix)
    (hN : ∀ i r s, AffPoly (d i) (fun k => N i k r s))
    (hd : ∀ i, d i ≤ 2 * (ms i).length)
    (hc : BasisCrit (sdWardRows o)
      (![5, 4, 5, 2 * (ms 0).length - d 0, 2 * (ms 1).length - d 1, 2 * (ms 2).length - d 2] :
        Fin 6 → ℕ) 5) :
    jointEnergyFirstIntegrable 3 fun ℓ => K * (sdExterior P m p q ℓ u α β *
      (sdTriangleWord A B C (N 0 (sdTriangleMomentum o q ℓ 0))
        (N 1 (sdTriangleMomentum o q ℓ 1)) (N 2 (sdTriangleMomentum o q ℓ 2)) *
        ∏ i : Fin 3, dProd P.ε (ms i) (sdTriangleMomentum o q ℓ i))) := by
  let ms₄ : Fin 4 → List ℝ := ![ms 2, ms 1, ms 0, []]
  let d₄ : Fin 4 → ℕ := ![d 2, d 1, d 0, 0]
  let N₄ : Fin 4 → (Fin 4 → ℝ) → SetDSpinMatrix := ![N 2, N 1, N 0, fun _ => 1]
  let slot : Fin 4 → Fin 3 := ![2, 1, 0, 0]
  have hN₄ (i r s : Fin 4) : AffPoly (d₄ i) (fun k => N₄ i k r s) := by
    fin_cases i
    · exact hN 2 r s
    · exact hN 1 r s
    · exact hN 0 r s
    · exact AffPoly.const _
  have hd₄ (i : Fin 4) : d₄ i ≤ 2 * (ms₄ i).length := by
    fin_cases i
    · exact hd 2
    · exact hd 1
    · exact hd 0
    · exact Nat.zero_le _
  have hc' : BasisCrit (sdWardRows o) (fun c =>
      (![5, 4, 5, 0, 0, 0] : Fin 6 → ℕ) c +
        ∑ i : Fin 4, if (slot i).natAdd 3 = c then 2 * (ms₄ i).length - d₄ i else 0) 5 := by
    convert hc using 2
    rename_i c
    fin_cases c <;> simp [slot, ms₄, d₄, Fin.sum_univ_four]
  have h := sd_joint_exterior_word P hε m p q u α β K o slot (fun _ => q)
    ms₄ d₄ ![C, B, A, 1] N₄ hN₄ hd₄ hc'
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  have h0 : rowMom3 (sdWardRows o 3) q ℓ = sdTriangleMomentum o q ℓ 0 :=
    sd_triangle_rowMomentum o q ℓ 0
  have h1 : rowMom3 (sdWardRows o 4) q ℓ = sdTriangleMomentum o q ℓ 1 :=
    sd_triangle_rowMomentum o q ℓ 1
  have h2 : rowMom3 (sdWardRows o 5) q ℓ = sdTriangleMomentum o q ℓ 2 :=
    sd_triangle_rowMomentum o q ℓ 2
  simp [sdSlotTrace, slot, ms₄, N₄, sdTriangleWord, dProd_nil,
    Matrix.trace_smul, smul_eq_mul, Fin.prod_univ_three]
  rw [h0, h1, h2]
  ring

private noncomputable def sdTriangleNum (j : Option (Fin 3))
    (i : Fin 3) (k : Fin 4 → ℝ) : SetDSpinMatrix :=
  match j with
  | none => electronNumerator 0 k
  | some l => if i = l then electronNumerator 0 k else 1

private theorem sd_triangle_num_affPoly (j : Option (Fin 3)) (i : Fin 3) (r s : Fin 4) :
    AffPoly 1 (fun k => sdTriangleNum j i k r s) := by
  cases j with
  | none => exact affPoly_of_affine (electronNumerator_affine 0 _ _)
  | some l =>
    by_cases h : i = l
    · simpa [sdTriangleNum, h] using affPoly_of_affine (electronNumerator_affine 0 r s)
    · simpa [sdTriangleNum, h] using AffPoly.const' 1 ((1 : SetDSpinMatrix) r s)

private theorem sd_joint_triangle_poly (P : Params) (hε : 0 < P.ε) (m : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (K : ℂ) (o : Bool) (A B C : SetDSpinMatrix)
    (ms : Fin 3 → List ℝ) (j : Option (Fin 3)) (hs : ∀ i, 1 ≤ (ms i).length)
    (hc : BasisCrit (sdWardRows o)
      (![5, 4, 5, 2 * (ms 0).length - 1, 2 * (ms 1).length - 1, 2 * (ms 2).length - 1] :
        Fin 6 → ℕ) 5) :
    jointEnergyFirstIntegrable 3 fun ℓ => K * (sdExterior P m p q ℓ u α β *
      (sdTriangleWord A B C (sdTriangleNum j 0 (sdTriangleMomentum o q ℓ 0))
        (sdTriangleNum j 1 (sdTriangleMomentum o q ℓ 1))
        (sdTriangleNum j 2 (sdTriangleMomentum o q ℓ 2)) *
        ∏ i : Fin 3, dProd P.ε (ms i) (sdTriangleMomentum o q ℓ i))) :=
  sd_joint_triangle_word P hε m p q u α β K o A B C ms (fun _ => 1)
    (sdTriangleNum j) (fun i r s => sd_triangle_num_affPoly j i r s)
    (fun i => by have := hs i; omega) hc

private theorem sd_triangle_p3E2 (A B C : SetDSpinMatrix) (y : Fin 3 → Fin 4 → ℝ) :
    p3E2 ![C, B, A] ![y 2, y 1, y 0] =
      ∑ j : Fin 3, sdTriangleWord A B C (sdTriangleNum (some j) 0 (y 0))
        (sdTriangleNum (some j) 1 (y 1)) (sdTriangleNum (some j) 2 (y 2)) := by
  simp [p3E2, sdTriangleWord, sdTriangleNum, Fin.sum_univ_three, Matrix.mul_assoc]

private theorem sd_triangle_basis_one {ms : Fin 3 → List ℝ} (o : Bool) (j : Fin 3)
    (hLen : ∀ i, 1 + (if i = j then 1 else 0) ≤ (ms i).length) :
    BasisCrit (sdWardRows o)
      (![5, 4, 5, 2 * (ms 0).length - 1, 2 * (ms 1).length - 1, 2 * (ms 2).length - 1] :
        Fin 6 → ℕ) 5 := by
  have hv : sdWardBase + sdWardAdd j 1 + sdWardAdd j 1 =
      (![5, 4, 5, 1 + (if (0 : Fin 3) = j then 2 else 0),
        1 + (if (1 : Fin 3) = j then 2 else 0), 1 + (if (2 : Fin 3) = j then 2 else 0)] :
        Fin 6 → ℕ) := by
    funext c
    fin_cases j <;> fin_cases c <;> rfl
  have hc := sd_basis_derivative o j j
  rw [hv] at hc
  refine hc.mono_e fun i => ?_
  have h0 := hLen 0
  have h1 := hLen 1
  have h2 := hLen 2
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢ <;> omega

private theorem sd_joint_triangle_pattern (P : Params) (hε : 0 < P.ε) (m : ℝ)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (K : ℂ) (o : Bool)
    (A B C : SetDSpinMatrix) (ms : Fin 3 → List ℝ) (j : Fin 3)
    (hLen : ∀ i, 1 + (if i = j then 1 else 0) ≤ (ms i).length) (e : Bool) :
    jointEnergyFirstIntegrable 3 fun ℓ => K * (sdExterior P m p q ℓ u α β *
      ((if e then p3E2 else p3E0) ![C, B, A]
        ![sdTriangleMomentum o q ℓ 2, sdTriangleMomentum o q ℓ 1, sdTriangleMomentum o q ℓ 0]) *
      ∏ i : Fin 3, dProd P.ε (ms i) (sdTriangleMomentum o q ℓ i)) := by
  have h (t : Option (Fin 3)) := sd_joint_triangle_poly P hε m p q u α β K o A B C ms t
    (fun i => by have := hLen i; omega) (sd_triangle_basis_one o j hLen)
  cases e
  · simpa [p3E0, sdTriangleWord, sdTriangleNum, Matrix.mul_assoc, mul_assoc] using h none
  · simp only [ite_true, sd_triangle_p3E2, Finset.mul_sum, Finset.sum_mul]
    exact jointEnergyFirstIntegrable_sum' Finset.univ fun i _ => by
      simpa only [mul_assoc] using h (some i)

private theorem sd_prod_single_bump (A B : Fin 3 → ℂ) (j : Fin 3) :
    (∏ i, A i * (if i = j then B i else 1)) = (∏ i, A i) * B j := by
  rw [Finset.prod_mul_distrib]
  simp

/-- At fixed regulators, the flavour-summed triangle primitive has two integrable stages. -/
theorem sd_joint_PV_triangle (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) (hH : IntHypA P Φ D rep)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool)
    (a b c : Fin 4) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P (Φ.mass Φ.openLine) p q ℓ u α β *
      ∑ f, (Φ.coeff f : ℂ) * sdTriangleWord (Dirac.gamma a) (Dirac.gamma b) (Dirac.gamma c)
        (electronPropagator (Φ.mass f) P.ε (sdTriangleMomentum o q ℓ 0))
        (electronPropagator (Φ.mass f) P.ε (sdTriangleMomentum o q ℓ 1))
        (electronPropagator (Φ.mass f) P.ε (sdTriangleMomentum o q ℓ 2)) := by
  let k := fun i ℓ => sdTriangleMomentum o q ℓ i
  let G := ![Dirac.gamma c, Dirac.gamma b, Dirac.gamma a]
  let O := fun ℓ => sdExterior P (Φ.mass Φ.openLine) p q ℓ u α β
  let E₀ (_ : F) ℓ := O ℓ * p3E0 G ![k 2 ℓ, k 1 ℓ, k 0 ℓ]
  let E₁ (_ : F) ℓ := O ℓ * p3E2 G ![k 2 ℓ, k 1 ℓ, k 0 ℓ]
  let E₂ (_ : F) (_ : Fin 3 → Fin 4 → ℝ) : ℂ := 0
  have hCore (ms : Fin 3 → List ℝ) (j : Fin 3)
      (hm : ∀ i, 1 + (if i = j then 1 else 0) ≤ (ms i).length)
      (E : F → (Fin 3 → Fin 4 → ℝ) → ℂ) (hE : E ∈ [E₀, E₁]) (ff : F) (K : ℂ) :
      jointEnergyFirstIntegrable 3 fun ℓ =>
        K * (E ff ℓ * ∏ i : Fin 3, dProd P.ε (ms i) (k i ℓ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl
    · exact sd_joint_triangle_pattern P hH.hε (Φ.mass Φ.openLine) p q u α β K o
        (Dirac.gamma a) (Dirac.gamma b) (Dirac.gamma c) ms j hm false
    · exact sd_joint_triangle_pattern P hH.hε (Φ.mass Φ.openLine) p q u α β K o
        (Dirac.gamma a) (Dirac.gamma b) (Dirac.gamma c) ms j hm true
  have hs := jointEnergyFirstIntegrable_blockSumGen Φ rep hH.hrep hH.hPV₁ hH.hPV₂ k hH.hε
    E₀ E₁ E₂ ?_ ?_ ?_ ?_
  · refine (congrArg _ (funext fun ℓ => ?_)).mp hs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hG (i : Fin 3) : QED.GradedProof.VP2.IsOddG (G i) := by
      fin_cases i <;> exact isOddG_gamma _
    rw [show sdTriangleWord (Dirac.gamma a) (Dirac.gamma b) (Dirac.gamma c)
        (electronPropagator (Φ.mass f) P.ε (k 0 ℓ))
        (electronPropagator (Φ.mass f) P.ε (k 1 ℓ))
        (electronPropagator (Φ.mass f) P.ε (k 2 ℓ)) =
      tr3 G (fun i => electronNumerator (Φ.mass f) (![k 2 ℓ, k 1 ℓ, k 0 ℓ] i)) *
        ∏ i, (propDenom (Φ.mass f) P.ε (k i ℓ))⁻¹ by
          simp [sdTriangleWord, tr3, G, electronPropagator, electronNumerator, propDenom,
            Fin.prod_univ_three, Matrix.trace_smul,
            smul_eq_mul]
          ring, tr3_eq hG]
    simp only [E₀, E₁, E₂, mul_zero, add_zero, O]
    ring
  · intro b M z
    simp only [E₂, zero_mul, mul_zero]
    exact ⟨fun _ => MeasureTheory.integrable_zero _ _ _, by
      simp only [MeasureTheory.integral_zero]; exact MeasureTheory.integrable_zero _ _ _⟩
  · intro b z j
    let ms (i : Fin 3) : List ℝ := if i = j then [0, 0] else [0]
    have hLen i : 1 + (if i = j then 1 else 0) ≤ (ms i).length := by
      by_cases h : i = j <;> simp [ms, h]
    have h : E₁ ∈ [E₀, E₁] := List.mem_cons_of_mem _ List.mem_cons_self
    have hJ := hCore ms j hLen E₁ h b z
    refine (congrArg _ (funext fun ℓ => ?_)).mp hJ
    have H (i : Fin 3) : dProd P.ε (ms i) (k i ℓ) =
        (propDenom 0 P.ε (k i ℓ))⁻¹ *
          (if i = j then (propDenom 0 P.ε (k i ℓ))⁻¹ else 1) := by
      by_cases hi : i = j <;> simp [ms, hi, dProd_cons, dProd_nil]
    simp only [H, sd_prod_single_bump]
  · intro E hE b M z j
    let ms (i : Fin 3) : List ℝ := if i = j then [0, 0, M] else [0]
    have hLen i : 1 + (if i = j then 1 else 0) + (if i = j then 1 else 0) ≤ (ms i).length := by
      by_cases h : i = j <;> simp [ms, h]
    have hJ := hCore ms j (fun i => by have := hLen i; omega) E hE b z
    refine (congrArg _ (funext fun ℓ => ?_)).mp hJ
    have H (i : Fin 3) : dProd P.ε (ms i) (k i ℓ) =
        (propDenom 0 P.ε (k i ℓ))⁻¹ *
          (if i = j then (propDenom 0 P.ε (k i ℓ))⁻¹ * (propDenom M P.ε (k i ℓ))⁻¹ else 1) := by
      by_cases hi : i = j <;> simp [ms, hi, dProd_cons, dProd_nil]
    simp only [H, sd_prod_single_bump, mul_assoc]
  · intro E hE b M z S hS
    let ms (i : Fin 3) : List ℝ := if i ∈ S then [0, M] else [0]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hLen i : 1 + (if i = j then 1 else 0) ≤ (ms i).length := by
      by_cases h : i = j
      · subst i; simp [ms, hj]
      · by_cases hi : i ∈ S <;> simp [ms, h, hi]
    have hJ := hCore ms j hLen E hE b z
    refine (congrArg _ (funext fun ℓ => ?_)).mp hJ
    have H (i : Fin 3) :
        dProd P.ε (ms i) (k i ℓ) =
          (propDenom 0 P.ε (k i ℓ))⁻¹ * if i ∈ S then (propDenom M P.ε (k i ℓ))⁻¹ else 1 := by
      by_cases hi : i ∈ S <;> simp [ms, hi, dProd_cons, dProd_nil]
    simp only [H, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [show (Finset.univ.filter (fun i => i ∈ S)) = S by simp]

end QED.ChainProof.SetDNest

end
