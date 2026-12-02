/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDCovWord
public import QED.ChainProof.SetDCovParam
public import QED.ChainProof.SetDWardValue

/-! # The polynomial numerator of each differentiated set (d) word -/

public section

open Complex Matrix MvPolynomial
open QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.Integration.LoopParam
open QED.TwoLoop.Bridge (electronNumerator)
open QED.TwoLoop.LimitCovariance
open QED.Dirac (gamma slash)

namespace QED.ChainProof.SetDCov

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private theorem lower_raised (ρ : Fin 4) :
    Minkowski.lower (sdRaisedDirection ρ) = Pi.single ρ 1 := by
  funext j
  rw [Minkowski.lower_eq]
  fin_cases ρ <;> fin_cases j <;> simp [sdRaisedDirection, Minkowski.metric]

private theorem dot_raised (v : Fin 4 → ℝ) (ρ : Fin 4) :
    Minkowski.dot v (sdRaisedDirection ρ) = v ρ := by
  rw [Minkowski.dot_comm, Minkowski.dot_eq_sum_lower, lower_raised]
  simp [Pi.single_apply, ite_mul]

private noncomputable def sdCovSlotDeriv (M : ℝ) (bump : Bool) (ρ : Fin 4)
    (k : Fin 4 → ℝ) : SetDSpinMatrix :=
  if bump then (-((2 * Minkowski.dot k (sdRaisedDirection ρ) : ℝ) : ℂ)) • electronNumerator M k
  else -slash (sdRaisedDirection ρ)

private theorem sdCovSlotDeriv_map (hS : IsSpinLift L S T) (M : ℝ) (bump : Bool) (ρ : Fin 4)
    (k : Fin 4 → ℝ) :
    S * sdCovSlotDeriv M bump ρ (L *ᵥ k) * T =
      ∑ b, (L ρ b : ℂ) • sdCovSlotDeriv M bump b k := by
  cases bump
  · simp only [sdCovSlotDeriv, Bool.false_eq_true, ite_false, sd_slash_raisedDirection,
      Matrix.mul_neg, Matrix.neg_mul, hS.mul_gamma_mul, Finset.sum_neg_distrib, smul_neg]
  · have he : (-((2 * (L *ᵥ k) ρ : ℝ) : ℂ)) =
        ∑ b, (L ρ b : ℂ) * (-((2 * k b : ℝ) : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct, ofReal_mul, ofReal_ofNat, ofReal_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [sdCovSlotDeriv, ite_true, dot_raised, Matrix.mul_smul, Matrix.smul_mul,
      hS.mul_electronNumerator_mul, smul_smul, ← Finset.sum_smul, he]

private noncomputable def sdCovClosedSlots (M : ℝ) (bump : Bool) (j ρ : Fin 4)
    (k : Fin 9 → Fin 4 → ℝ) : Fin 4 → SetDSpinMatrix :=
  Function.update (fun i => electronNumerator M (k (i.natAdd 5))) j
    (sdCovSlotDeriv M bump ρ (k (j.natAdd 5)))

private theorem sdCovClosedSlots_entry (M : ℝ) (bump : Bool) (g : Fin 3) (j ρ : Fin 4)
    (k : Fin 9 → Fin 4 → ℝ) (i : Fin 4) (r s : Fin 4) :
    sdCovClosedSlots M bump j ρ k i r s =
      eval (fun a => (k (i.natAdd 5) a : ℂ))
        (sdParamSlotPoly M (sdRaisedDirection ρ) false g (some bump) j i r s) := by
  rw [sd_paramSlotPoly_eval]
  by_cases hij : i = j
  · subst i
    cases bump <;>
      simp [sdCovClosedSlots, sdCovSlotDeriv, sdParamSlotNumerator, sdParamMask,
        smul_eq_mul]
  · simp [sdCovClosedSlots, sdParamSlotNumerator, sdParamMask, hij]

private noncomputable def sdCovPhysicalWord (o : Bool) (g : Fin 3) (m M : ℝ)
    (bump : Bool) (j μ ρ : Fin 4) (k : Fin 9 → Fin 4 → ℝ) : SetDSpinMatrix :=
  sdCovContractedWord o g (electronNumerator m (k 3)) (electronNumerator m (k 4))
    (sdCovClosedSlots M bump j ρ k) μ

/-- The two free vector indices of a differentiated word transform with the rows of the lift. -/
private theorem sdCovPhysicalWord_map (hS : IsSpinLift L S T) (o : Bool) (g : Fin 3)
    (m M : ℝ) (bump : Bool) (j μ ρ : Fin 4) (k : Fin 9 → Fin 4 → ℝ) :
    S * sdCovPhysicalWord o g m M bump j μ ρ (fun i => L *ᵥ k i) * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • sdCovPhysicalWord o g m M bump j a b k := by
  let N (i : Fin 4) := electronNumerator M (k (i.natAdd 5))
  have hN : (fun i => S * sdCovClosedSlots M bump j ρ (fun i => L *ᵥ k i) i * T) =
      Function.update N j (∑ b, (L ρ b : ℂ) • sdCovSlotDeriv M bump b (k (j.natAdd 5))) := by
    funext i
    by_cases hij : i = j
    · subst i
      simpa only [sdCovClosedSlots, Function.update_self] using
        sdCovSlotDeriv_map hS M bump ρ (k (j.natAdd 5))
    · simp only [sdCovClosedSlots, Function.update_of_ne hij, hS.mul_electronNumerator_mul, N]
  unfold sdCovPhysicalWord
  rw [sdCovContractedWord_map hS, hN]
  simp only [hS.mul_electronNumerator_mul, sdCovContractedWord_update_sum, Finset.smul_sum,
    smul_smul, sdCovClosedSlots, N]

theorem sdCovParamOffsets_map (g : Fin 3) (p q : Fin 4 → ℝ) (i : Fin 9) :
    sdParamOffsets g (L *ᵥ p) (L *ᵥ q) i = L *ᵥ sdParamOffsets g p q i := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro j
    fin_cases j <;> first |
      change (0 : Fin 4 → ℝ) = L *ᵥ (0 : Fin 4 → ℝ); simp only [Matrix.mulVec_zero] |
      change -(L *ᵥ q) = L *ᵥ (-q); rw [Matrix.mulVec_neg] |
      change L *ᵥ p + L *ᵥ q = L *ᵥ (p + q); rw [Matrix.mulVec_add]
  · intro j
    cases h : (sdSlots g j).2 <;> simp [sdParamOffsets, h]

theorem lineMomentum_map_cov {l n : ℕ} (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (k : Fin l → Fin 4 → ℝ) (i : Fin (n + 1)) :
    lineMomentum a (fun i => L *ᵥ p i) i (fun s => L *ᵥ k s) =
      L *ᵥ lineMomentum a p i k := by
  have he (r : Fin (n + 1) → Fin 4 → ℝ) (t : Fin l → Fin 4 → ℝ) :
      lineMomentum a r i t = (∑ s, a i s • t s) + r i := by
    funext μ
    simp only [lineMomentum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [he, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- The scalar polynomial for one assignment of photon and spin labels. -/
@[expose] noncomputable def sdCovAtom (o : Bool) (g : Fin 3) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool)
    (u : Fin 3 → Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  sdProductPoly (sdParamAlpha o g) (sdParamOffsets g p q)
    (sdParamWordPoly m M (sdRaisedDirection ρ) false g (some bump) j (sdParamSpinPairs a b))
    ((∏ i, sdParamPhotonFactor u i (s i)) *
      sdParamSpinCoeff (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β a b)

/-- Sum the spin labels before applying the common parameter integral. -/
@[expose] noncomputable def sdCovNumerator (o : Bool) (g : Fin 3) (m M : ℝ)
    (p q : Fin 4 → ℝ) (bump : Bool) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  ∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdCovAtom o g m M p q bump j μ ρ α β s u a b

private noncomputable def sdCovNumeratorMatrices (m M : ℝ) (bump : Bool) (j ρ : Fin 4)
    (k : Fin 9 → Fin 4 → ℝ) : Fin 9 → SetDSpinMatrix :=
  Fin.addCases (motive := fun _ => _) ![Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 1),
    Matrix.of (fun _ _ => 1), electronNumerator m (k 3), electronNumerator m (k 4)]
    (sdCovClosedSlots M bump j ρ k)

private theorem sdCovNumeratorMatrices_entry (m M : ℝ) (bump : Bool) (g : Fin 3)
    (j ρ : Fin 4) (k : Fin 9 → Fin 4 → ℝ) (rs : Fin 9 → Fin 4 × Fin 4) (i : Fin 9) :
    sdCovNumeratorMatrices m M bump j ρ k i (rs i).1 (rs i).2 =
      eval (fun μ => (k i μ : ℂ))
        (sdParamWordPoly m M (sdRaisedDirection ρ) false g (some bump) j rs i) := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro i
    fin_cases i <;> first
      | change (1 : ℂ) = eval _ (1 : MvPolynomial (Fin 4) ℂ)
        rw [map_one]
      | exact (sd_electronPoly_eval _ _ _ _).symm
  · intro i
    simp only [sdCovNumeratorMatrices, sdParamWordPoly, Fin.addCases_right]
    exact sdCovClosedSlots_entry M bump g j ρ k i _ _

private theorem sdCovPhotonFactor_prod (s : Fin 3 → Bool) (u : Fin 3 → Fin 4) :
    (∏ i, sdParamPhotonFactor u i (s i)) =
      (∏ i : Fin 3, if s i then (-1 : ℂ) else 1) *
        ∏ i, (Minkowski.metric (u i) (u i) : ℂ) := by
  simp only [sdParamPhotonFactor, Finset.prod_mul_distrib]
  exact mul_comm _ _

/-- Polynomial evaluation reassembles the two spin words and the three metric contractions. -/
private theorem sdCovNumerator_eval (o : Bool) (g : Fin 3) (m M : ℝ) (p q : Fin 4 → ℝ)
    (bump : Bool) (j μ ρ α β : Fin 4) (s : Fin 3 → Bool) (k : Fin 3 → Fin 4 → ℝ) :
    loopParamEval (sdCovNumerator o g m M p q bump j μ ρ α β s) k =
      (∏ i : Fin 3, if s i then (-1 : ℂ) else 1) *
        sdCovPhysicalWord o g m M bump j μ ρ
          (fun i => lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) i k) α β := by
  let r := fun i => lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) i k
  let N := sdCovNumeratorMatrices m M bump j ρ r
  let t (u : Fin 3 → Fin 4) := ∏ i, (Minkowski.metric (u i) (u i) : ℂ)
  let c : ℂ := ∏ i : Fin 3, if s i then (-1 : ℂ) else 1
  have he (u : Fin 3 → Fin 4) :
      loopParamEval (∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
        sdCovAtom o g m M p q bump j μ ρ α β s u a b) k =
        sdMatrixWord (fun i => gamma (u i)) (sdParamGammas o g u (gamma μ)) α β (c * t u) N := by
    rw [sd_matrixWord_eq_sumSpin]
    have hm : loopParamEval (∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
        sdCovAtom o g m M p q bump j μ ρ α β s u a b) k =
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
        loopParamEval (sdCovAtom o g m M p q bump j μ ρ α β s u a b) k := by
      simp only [loopParamEval, map_sum]
    rw [hm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [sdCovAtom, sd_productPoly_eval_real, sdCovPhotonFactor_prod, c, t]
    rw [show (∏ i, N i (sdParamSpinPairs a b i).1 (sdParamSpinPairs a b i).2) =
      ∏ i, eval (fun μ => (r i μ : ℂ))
        (sdParamWordPoly m M (sdRaisedDirection ρ) false g (some bump) j
          (sdParamSpinPairs a b) i) from
      Finset.prod_congr rfl fun i _ =>
        sdCovNumeratorMatrices_entry m M bump g j ρ r (sdParamSpinPairs a b) i]
  change loopParamEval (∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdCovAtom o g m M p q bump j μ ρ α β s u a b) k =
      c * sdCovPhysicalWord o g m M bump j μ ρ r α β
  have hs : loopParamEval (∑ u : Fin 3 → Fin 4, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
      sdCovAtom o g m M p q bump j μ ρ α β s u a b) k =
        ∑ u : Fin 3 → Fin 4, loopParamEval (∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
          sdCovAtom o g m M p q bump j μ ρ α β s u a b) k := map_sum _ _ _
  rw [hs]
  simp only [he, sdCovPhysicalWord, sdCovContractedWord, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [sdMatrixWord]
  let O := (gamma (u 0) * electronNumerator m (r 3) * gamma (u 1) *
    electronNumerator m (r 4) * gamma (u 2)) α β
  let Z := sdSlotTrace (sdParamGammas o g u (gamma μ)) (sdCovClosedSlots M bump j ρ r)
  change c * t u * 1 * 1 * 1 * O * Z = c * (t u * (Z * O))
  ring

/-- Real evaluation of the spin-summed polynomial is covariant in the two free indices. -/
theorem sdCovNumerator_eval_map (hS : IsSpinLift L S T) (o : Bool) (g : Fin 3)
    (m M : ℝ) (p q : Fin 4 → ℝ) (bump : Bool) (j μ ρ : Fin 4)
    (s : Fin 3 → Bool) (k : Fin 3 → Fin 4 → ℝ) :
    S * Matrix.of (fun α β => loopParamEval
      (sdCovNumerator o g m M (L *ᵥ p) (L *ᵥ q) bump j μ ρ α β s)
        (fun i => L *ᵥ k i)) * T =
        ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) •
          Matrix.of (fun α β => loopParamEval
            (sdCovNumerator o g m M p q bump j a b α β s) k) := by
  let r := fun i => lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) i k
  let r' := fun i => lineMomentum (sdParamAlpha o g) (sdParamOffsets g (L *ᵥ p) (L *ᵥ q)) i
    (fun s => L *ᵥ k s)
  let c : ℂ := ∏ i : Fin 3, if s i then (-1 : ℂ) else 1
  have hr : r' = fun i => L *ᵥ r i := by
    have hp : sdParamOffsets g (L *ᵥ p) (L *ᵥ q) = fun i => L *ᵥ sdParamOffsets g p q i :=
      funext (sdCovParamOffsets_map g p q)
    funext i
    unfold r' r
    rw [hp, lineMomentum_map_cov]
  have h₁ :
      Matrix.of (fun α β => loopParamEval
        (sdCovNumerator o g m M (L *ᵥ p) (L *ᵥ q) bump j μ ρ α β s)
          (fun i => L *ᵥ k i)) = c • sdCovPhysicalWord o g m M bump j μ ρ r' := by
    ext α β
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c, r'] using
      sdCovNumerator_eval o g m M (L *ᵥ p) (L *ᵥ q) bump j μ ρ α β s (fun i => L *ᵥ k i)
  have h₂ (a b : Fin 4) :
      Matrix.of (fun α β => loopParamEval (sdCovNumerator o g m M p q bump j a b α β s) k) =
        c • sdCovPhysicalWord o g m M bump j a b r := by
    ext α β
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c, r] using
      sdCovNumerator_eval o g m M p q bump j a b α β s k
  simp only [h₁, h₂, hr, Matrix.mul_smul, Matrix.smul_mul, sdCovPhysicalWord_map hS,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _


end QED.ChainProof.SetDCov

end
