/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
import QED.ChainProof.SetDWardParamPolynomials
import QED.TwoLoop.MassScalingBasic
import QED.TotalProof.LeptonDLink

/-!
# The massless-photon set (d) value depends on the mass ratio only

`QED.ChainProof.SetDPauli.Ainf` is dimensionless. Under `m, M ↦ tm, tM` every parametric word
value scales as `t⁻¹` (twelve loop integrations, a numerator of weight five or seven, nine or ten
lines), and the Pauli projection scales as `t`. Hence `Ainf (m := m) M = Ainf (m := 1) (M / m)`.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.ChainProof.SetDPauli
open QED.TwoLoop.PauliZero
open QED.Dirac (slash)

namespace QED.TotalProof.LeptonD

section PvL

variable {L n : ℕ}

private theorem scale_loopParamShift (α : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    loopParamShift α (t • p) x = t • loopParamShift α p x := by
  have hc (k : Fin 4) : coefVec α (simplexPoint x) (fun i => t * p i k) =
      t • coefVec α (simplexPoint x) (fun i => p i k) := by
    funext s
    simp only [coefVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext s μ
  simp only [loopParamShift, loopMomenta, Pi.smul_apply, smul_eq_mul]
  induction μ using Fin.cases with
  | zero => simp only [Fin.cons_zero, energyShift, hc, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  | succ c => simp only [Fin.cons_succ, spatialShift, hc, mulVec_smul, Pi.smul_apply, smul_eq_mul]

private theorem scale_dot (t : ℝ) (x y : Fin 4 → ℝ) :
    Minkowski.dot (t • x) (t • y) = t ^ 2 * Minkowski.dot x y := by
  simp only [Minkowski.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

private theorem scale_symanzikV (α : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (t : ℝ) (z : Fin (n + 1) → ℝ) :
    symanzikV α (t • p) (t • M) z = t ^ 2 * symanzikV α p M z := by
  have hv (s : Fin L) : symanzikVector α (t • p) z s = t • symanzikVector α p z s := by
    funext μ
    simp only [symanzikVector, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [symanzikV, hv, scale_dot, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

private theorem scale_euclQuad (A : Matrix (Fin L) (Fin L) ℝ) (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A (t • ℓ) = t ^ 2 * euclQuad A ℓ := by
  simp only [euclQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun μ _ => by ring

private theorem scale_wickArg (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ) (j : Fin L × Fin 4) :
    wickArg (t • ℓ) j = (t : ℂ) * wickArg ℓ j := by
  simp only [wickArg, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  split
  · ring
  · rfl

/-- Homogeneity of the regulator-free parametric value in the momenta and masses. -/
private theorem pvL_scale (α : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P P' : MvPolynomial (Fin L × Fin 4) ℂ) {t : ℝ} (ht : 0 < t) (d : ℕ)
    (hP : ∀ z : Fin L × Fin 4 → ℂ, eval (fun j => (t : ℂ) * z j) P' = (t : ℂ) ^ d * eval z P) :
    pvL α (t • p) (t • M) P' =
      (t : ℂ) ^ (L * 4 + d) / (t : ℂ) ^ (2 * (n + 1)) * pvL α p M P := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hker (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
      euclNumeratorKernelLoopParam α (t • p) (t • M) P' 0 x (t • ℓ) =
        (t : ℂ) ^ d / (t : ℂ) ^ (2 * (n + 1)) *
          euclNumeratorKernelLoopParam α p M P 0 x ℓ := by
    have hnum : (fun j : Fin L × Fin 4 => wickArg (t • ℓ) j -
        (loopParamShift α (t • p) x j.1 j.2 : ℂ)) =
        fun j => (t : ℂ) * (wickArg ℓ j - (loopParamShift α p x j.1 j.2 : ℂ)) := by
      funext j
      rw [scale_wickArg, scale_loopParamShift]
      simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]
      ring
    have hden : (euclQuad (symanzikMatrix α (simplexPoint x)) (t • ℓ) : ℂ) +
        (symanzikV α (t • p) (t • M) (simplexPoint x) : ℂ) - ((0 : ℝ) : ℂ) * I =
        (t : ℂ) ^ 2 * ((euclQuad (symanzikMatrix α (simplexPoint x)) ℓ : ℂ) +
          (symanzikV α p M (simplexPoint x) : ℂ) - ((0 : ℝ) : ℂ) * I) := by
      rw [scale_euclQuad, scale_symanzikV]
      push_cast
      ring
    unfold euclNumeratorKernelLoopParam
    rw [hnum, hP, hden, mul_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
    ring
  have hint (x : Fin n → ℝ) :
      ∫ ℓ, euclNumeratorKernelLoopParam α (t • p) (t • M) P' 0 x ℓ =
        (t : ℂ) ^ (L * 4 + d) / (t : ℂ) ^ (2 * (n + 1)) *
          ∫ ℓ, euclNumeratorKernelLoopParam α p M P 0 x ℓ := by
    have h := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (Fin L → Fin 4 → ℝ))
      (euclNumeratorKernelLoopParam α (t • p) (t • M) P' 0 x) t (hR := ht.le)
    have hrank : Module.finrank ℝ (Fin L → Fin 4 → ℝ) = L * 4 := by
      simp [Module.finrank_pi_fintype]
    simp only [hker, integral_const_mul, hrank, real_smul, ofReal_inv, ofReal_pow] at h
    have h' := congrArg (fun z => (t : ℂ) ^ (L * 4) * z) h
    simp only [mul_inv_cancel_left₀ (pow_ne_zero (L * 4) htC)] at h'
    rw [← h', pow_add]
    ring
  simp only [pvL, hint, mul_left_comm (I ^ L), integral_const_mul]
  ring

private theorem scale_productPoly_eval {N : ℕ} (a : Fin N → Fin L → ℝ) (p : Fin N → Fin 4 → ℝ)
    (Q Q' : Fin N → MvPolynomial (Fin 4) ℂ) (K : ℂ) (t : ℝ) (w : Fin N → ℕ)
    (hQ : ∀ i, ∀ z : Fin 4 → ℂ, eval (fun μ => (t : ℂ) * z μ) (Q' i) =
      (t : ℂ) ^ w i * eval z (Q i)) (z : Fin L × Fin 4 → ℂ) :
    eval (fun j => (t : ℂ) * z j) (sdProductPoly a (t • p) Q' K) =
      (t : ℂ) ^ (∑ i, w i) * eval z (sdProductPoly a p Q K) := by
  have hline (i : Fin N) : sdComplexLine a (t • p) (fun j => (t : ℂ) * z j) i =
      fun μ => (t : ℂ) * sdComplexLine a p z i μ := by
    funext μ
    simp only [sdComplexLine, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [sd_productPoly_eval, hline, hQ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

end PvL

private theorem scale_electronPoly_eval (t m : ℝ) (r s : Fin 4) (z : Fin 4 → ℂ) :
    eval (fun μ => (t : ℂ) * z μ) (sdElectronPoly (t * m) r s) =
      (t : ℂ) * eval z (sdElectronPoly m r s) := by
  have hm : (if r = s then ((t * m : ℝ) : ℂ) else 0) =
      (t : ℂ) * (if r = s then (m : ℂ) else 0) := by
    split <;> simp
  simp only [sdElectronPoly, map_sub, map_sum, map_mul, eval_C, eval_X, hm, mul_sub,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

private theorem scale_dotPoly_eval (t : ℝ) (v : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    eval (fun μ => (t : ℂ) * z μ) (sdDotPoly v) = (t : ℂ) * eval z (sdDotPoly v) := by
  simp only [sdDotPoly, map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

private theorem scale_slotPoly_eval (t M : ℝ) (v : Fin 4 → ℝ) (g : Fin 3) (b : Bool)
    (j i : Fin 4) (r s : Fin 4) (z : Fin 4 → ℂ) :
    eval (fun μ => (t : ℂ) * z μ) (sdParamSlotPoly (t * M) v false g (some b) j i r s) =
      (t : ℂ) ^ sdParamSlotDegree false g (some b) j i *
        eval z (sdParamSlotPoly M v false g (some b) j i r s) := by
  have hmask : sdParamMask false g i = false := rfl
  have hP : eval (fun μ => (t : ℂ) * z μ) (sdUnchangedSlotPoly (t * M) false r s) =
      (t : ℂ) * eval z (sdUnchangedSlotPoly M false r s) := by
    simpa only [sdUnchangedSlotPoly, Bool.false_eq_true, ↓reduceIte] using
      scale_electronPoly_eval t M r s z
  unfold sdParamSlotPoly sdParamSlotDegree
  simp only [hmask, Bool.false_eq_true, ↓reduceIte]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    cases b
    · simp only [eval_C, pow_zero, one_mul]
    · simp only [map_mul, eval_C, hP, scale_dotPoly_eval]
      ring
  · simp only [h, ↓reduceIte, hP, pow_one]

private theorem scale_wordPoly_eval (t m M : ℝ) (v : Fin 4 → ℝ) (g : Fin 3) (b : Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) (z : Fin 4 → ℂ) :
    eval (fun μ => (t : ℂ) * z μ) (sdParamWordPoly (t * m) (t * M) v false g (some b) j rs i) =
      (t : ℂ) ^ sdParamWordDegree false g (some b) j i *
        eval z (sdParamWordPoly m M v false g (some b) j rs i) := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro k
    simp only [sdParamWordPoly, sdParamWordDegree, Fin.addCases_left]
    fin_cases k
    · change eval _ 1 = (t : ℂ) ^ 0 * eval z 1
      simp
    · change eval _ 1 = (t : ℂ) ^ 0 * eval z 1
      simp
    · change eval _ 1 = (t : ℂ) ^ 0 * eval z 1
      simp
    · change eval _ (sdElectronPoly (t * m) _ _) = (t : ℂ) ^ 1 * eval z (sdElectronPoly m _ _)
      rw [pow_one, scale_electronPoly_eval]
    · change eval _ (sdElectronPoly (t * m) _ _) = (t : ℂ) ^ 1 * eval z (sdElectronPoly m _ _)
      rw [pow_one, scale_electronPoly_eval]
  · intro k
    simp only [sdParamWordPoly, sdParamWordDegree, Fin.addCases_right]
    exact scale_slotPoly_eval t M v g b j k _ _ z

private theorem sum_wordDegree (g : Fin 3) (b : Bool) (j : Fin 4) :
    ∑ i, sdParamWordDegree false g (some b) j i = if b then 7 else 5 := by
  revert g b j
  decide

private theorem scale_offsets (g : Fin 3) (p q : Fin 4 → ℝ) (t : ℝ) :
    sdParamOffsets g (t • p) (t • q) = t • sdParamOffsets g p q := by
  funext i
  rw [Pi.smul_apply]
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro k
    simp only [sdParamOffsets, Fin.addCases_left]
    fin_cases k <;> simp [smul_add]
  · intro k
    simp only [sdParamOffsets, Fin.addCases_right]
    split <;> simp

private theorem scale_masses (γ : Fin 3 → ℝ) (m M t : ℝ) :
    sdParamMasses (t • γ) (t * m) (t * M) = t • sdParamMasses γ m M := by
  funext i
  fin_cases i <;> simp [sdParamMasses]

private theorem scale_repeat {X : Type*} [SMul ℝ X] (f : Fin 9 → X) (t : ℝ) (j : Fin 4) :
    sdParamRepeat (t • f) j = t • sdParamRepeat f j := by
  funext i
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last]

/-- Every word value of the massless tensor is homogeneous of degree `-1` in the momenta and
masses. -/
private theorem scale_wordValue {t : ℝ} (ht : 0 < t) (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (b : Bool) (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) :
    sdParamWordValue o g (t • γ) (t * m) (t * M) (t • p) (t • q) v false (some b) j rs K =
      (t : ℂ)⁻¹ * sdParamWordValue o g γ m M p q v false (some b) j rs K := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold sdParamWordValue
  simp only [scale_offsets, scale_masses]
  cases b
  · rw [ite_eq_right (by simp), ite_eq_right (by simp),
      pvL_scale (sdParamAlpha o g) (sdParamOffsets g p q) (sdParamMasses γ m M)
        (sdProductPoly (sdParamAlpha o g) (sdParamOffsets g p q)
          (sdParamWordPoly m M v false g (some false) j rs) K) _ ht
        (∑ i, sdParamWordDegree false g (some false) j i)
        (scale_productPoly_eval _ _ _ _ K t _
          (scale_wordPoly_eval t m M v g false j rs)), sum_wordDegree]
    congr 1
    rw [ite_eq_right (by simp)]
    field_simp
    ring
  · have hQ : ∀ i : Fin 10, ∀ z : Fin 4 → ℂ,
        eval (fun μ => (t : ℂ) * z μ)
          ((Fin.snoc (sdParamWordPoly (t * m) (t * M) v false g (some true) j rs) 1 :
            Fin 10 → MvPolynomial (Fin 4) ℂ) i) =
        (t : ℂ) ^ ((Fin.snoc (sdParamWordDegree false g (some true) j) 0 : Fin 10 → ℕ) i) *
          eval z ((Fin.snoc (sdParamWordPoly m M v false g (some true) j rs) 1 :
            Fin 10 → MvPolynomial (Fin 4) ℂ) i) := by
      intro i z
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last, pow_zero, map_one, mul_one]
      | cast k =>
          simp only [Fin.snoc_castSucc]
          exact scale_wordPoly_eval t m M v g true j rs k z
    have hsum : ∑ i, (Fin.snoc (sdParamWordDegree false g (some true) j) 0 : Fin 10 → ℕ) i = 7 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero, sum_wordDegree, ↓reduceIte]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [scale_repeat]
    rw [pvL_scale (sdParamRepeat (sdParamAlpha o g) j)
        (sdParamRepeat (sdParamOffsets g p q) j) (sdParamRepeat (sdParamMasses γ m M) j)
        (sdProductPoly (sdParamRepeat (sdParamAlpha o g) j)
          (sdParamRepeat (sdParamOffsets g p q) j)
          (Fin.snoc (sdParamWordPoly m M v false g (some true) j rs) 1) K) _ ht _
        (scale_productPoly_eval _ _ _ _ K t _ hQ), hsum]
    congr 1
    field_simp
    ring

private theorem scale_restMomentum (t m : ℝ) : restMomentum (t * m) = t • restMomentum m :=
  QED.TwoLoop.MassScaling.restMomentum_smul t m

/-- The soft tensor with three photon masses is homogeneous of degree `-1` in all masses. -/
theorem physicalSoftTensor_scale {t : ℝ} (ht : 0 < t) (m M : ℝ) (γ : Fin 3 → ℝ) :
    sdPhysicalSoftTensor 1 (t * m) (t * M) (t • γ) = (t : ℂ)⁻¹ • sdPhysicalSoftTensor 1 m M γ := by
  have hw (o : Bool) (g : Fin 3) (ρ : Fin 4) (b : Bool) (j : Fin 4)
      (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) :
      sdParamWordValue o g (t • γ) (t * m) (t * M) (restMomentum (t * m)) 0 (sdRaisedDirection ρ)
          false (some b) j rs K =
        (t : ℂ)⁻¹ * sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ)
          false (some b) j rs K := by
    simpa only [smul_zero, ← scale_restMomentum] using
      scale_wordValue ht o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ) b j rs K
  funext μ ρ
  ext α β
  simp only [sdPhysicalSoftTensor, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, hw, ← Finset.mul_sum, mul_left_comm (sdSoftVertexNorm 1)]

private theorem scale_projectionDir {t m : ℝ} (ht : t ≠ 0) (hm : m ≠ 0) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    derivativePauliValueDir 1 (t * m) u W = (t : ℂ) * derivativePauliValueDir 1 m u W := by
  have hN : QED.TwoLoop.Bridge.electronNumerator (t * m) (restMomentum (t * m)) =
      (t : ℂ) • QED.TwoLoop.Bridge.electronNumerator m (restMomentum m) := by
    rw [scale_restMomentum, QED.TwoLoop.MassScaling.electronNumerator_smul]
  have hl (ρ : Fin 4) : Minkowski.lower (restMomentum (t * m) + restMomentum (t * m)) ρ =
      t * Minkowski.lower (restMomentum m + restMomentum m) ρ := by
    rw [scale_restMomentum, ← smul_add, QED.TwoLoop.MassScaling.lower_smul]
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  unfold derivativePauliValueDir
  dsimp only
  rw [hN]
  simp only [hl]
  set N := QED.TwoLoop.Bridge.electronNumerator m (restMomentum m) with hNdef
  have key (ρ : Fin 4) (X G S : Matrix (Fin 4) (Fin 4) ℂ) (c₁ c₂ c₃ : ℂ) :
      trace (X * (-(((t : ℂ) • N) * (((t : ℂ) ^ 3 * c₁) • G + ((t : ℂ) ^ 3 * c₂) • 1) * S) +
          ((t : ℂ) • N) * (((t : ℂ) ^ 2 * c₃) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
            ((t : ℂ) • N))) =
        (t : ℂ) ^ 4 * trace (X * (-(N * (c₁ • G + c₂ • 1) * S) + N * (c₃ • 1) * N)) := by
    have h : -(((t : ℂ) • N) * (((t : ℂ) ^ 3 * c₁) • G + ((t : ℂ) ^ 3 * c₂) • 1) * S) +
          ((t : ℂ) • N) * (((t : ℂ) ^ 2 * c₃) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
            ((t : ℂ) • N) =
        (t : ℂ) ^ 4 • (-(N * (c₁ • G + c₂ • 1) * S) + N * (c₃ • 1) * N) := by
      have h₁₂ : ((t : ℂ) ^ 3 * c₁) • G + ((t : ℂ) ^ 3 * c₂) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
          (t : ℂ) ^ 3 • (c₁ • G + c₂ • 1) := by
        rw [smul_add, smul_smul, smul_smul]
      rw [h₁₂, mul_smul ((t : ℂ) ^ 2) c₃]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [h, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have h₁ : ((t * m : ℝ) : ℂ) * (4 * ((t * m : ℝ) : ℂ) ^ 2) =
      (t : ℂ) ^ 3 * ((m : ℂ) * (4 * (m : ℂ) ^ 2)) := by
    push_cast
    ring
  have h₂ (x : ℝ) : (-(2 * ((t * m : ℝ) : ℂ) ^ 2) * ((t * x : ℝ) : ℂ)) =
      (t : ℂ) ^ 3 * (-(2 * (m : ℂ) ^ 2) * (x : ℂ)) := by
    push_cast
    ring
  have h₃ (x : ℝ) : (-(2 * ((t * m : ℝ) : ℂ) ^ 2) * (x : ℂ)) =
      (t : ℂ) ^ 2 * (-(2 * (m : ℂ) ^ 2) * (x : ℂ)) := by
    push_cast
    ring
  simp only [h₁, h₂, h₃]
  simp only [key 0, ← Finset.mul_sum]
  push_cast
  field_simp

/-- The Pauli projection is homogeneous of degree `1` in the external mass. -/
theorem covariantPauliValue_scale {t m : ℝ} (ht : t ≠ 0) (hm : m ≠ 0)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue 1 (t * m) W = (t : ℂ) * covariantPauliValue 1 m W := by
  simp only [covariantPauliValue, scale_projectionDir ht hm]
  ring

/-- Simultaneous scaling of the external and loop masses leaves the value unchanged. -/
theorem Ainf_scale {t m : ℝ} (ht : 0 < t) (hm : m ≠ 0) (M : ℝ) :
    Ainf (m := t * m) (t * M) = Ainf (m := m) M := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold Ainf
  have h := physicalSoftTensor_scale ht m M 0
  rw [smul_zero] at h
  rw [h, covariantPauliValue_scale ht.ne' hm, covariantPauliValue_smul,
    mul_inv_cancel_left₀ htC]

/-- The value is a function of the mass ratio. -/
theorem Ainf_eq_ratio {m : ℝ} (hm : 0 < m) (M : ℝ) :
    Ainf (m := m) M = Ainf (m := 1) (M / m) := by
  have h := Ainf_scale (m := 1) hm one_ne_zero (M / m)
  rwa [mul_one, mul_div_cancel₀ _ hm.ne'] at h

end QED.TotalProof.LeptonD
