module

public import QED.FourLoop.MuonTau.ReduceIb.Match

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine QED.OneLoop
open QED.ChainPilot.Mixed QED.TwoLoop.Insertion
open QED.LeptonFamilies (own share)
open QED.Lepton.Proof.HM
open QED.TwoLoop QED.TwoLoop.NestedVP
open QED.ChainProof.SetANest
open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}

private def bubbleIntegrand (X : Params) (k : Momentum) (a : Duo) (q : Momentum) : ℂ :=
  vacuumPolarizationIntegrand X X.ε k q a.1 a.2

private theorem auxiliary_bubble (h : Physical P H) (i : Fin n)
    (k q : Momentum) (a : Duo) :
    bubbleIntegrand (own P H (some i)) k a q =
      ∑ j, auxiliaryWeight P H i j * bubbleIntegrand (auxiliary P H i j) k a q := by
  let G (M : ℝ) := Matrix.trace (electronPropagator M P.ε (q+k) *
    Dirac.gamma a.1 * electronPropagator M P.ε q * Dirac.gamma a.2)
  have hsplit := sum_auxWeight_loop P (h.pairs i).charge (h.pairs i).mass
    (h.aux_ok.hXm i) (h.aux_ok.hX i) G
  simp only [Complex.real_smul] at hsplit
  let c : ℂ := (-1) * (I * P.e)^2 * (1/I)^2 * (((2 * Real.pi)^4 : ℝ) : ℂ)⁻¹
  change c * (∑ j : Fin 3, (hCoeff (H i) j : ℂ) * G (hMass (H i) j)) = _
  rw [← hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change c * ((auxWeight P (H i) (auxMass (H i)) j : ℂ) *
      ∑ f : Fin 3, ((auxiliary P H i j).loopCoeff f : ℂ) * G ((auxiliary P H i j).mass f)) =
    (auxWeight P (H i) (auxMass (H i)) j : ℂ) *
      (c * ∑ f : Fin 3, ((auxiliary P H i j).loopCoeff f : ℂ) * G ((auxiliary P H i j).mass f))
  ring

private theorem bubble_value (h : Physical P H) (he : 0 < P.ε) (i : Fin n)
    (k : Momentum) (a : Duo) :
    energyFirstIntegral (bubbleIntegrand (own P H (some i)) k a) =
      ∑ j, auxiliaryWeight P H i j * energyFirstIntegral (bubbleIntegrand (auxiliary P H i j) k a) := by
  have hj (j : Fin 3) : IntegrableD (bubbleIntegrand (auxiliary P H i j) k a) :=
    integrableD_vacuumPolarizationIntegrand (P := auxiliary P H i j) h.hm (h.aux_gt.lt_mass i j) (h.aux_gt.lt_X i)
      (auxParams_PV₁ P (H i) (auxMass (H i)) j)
      (auxParams_PV₂ P (H i) j (h.aux_ok.hX i j)) he k a.1 a.2
  rw [show bubbleIntegrand (own P H (some i)) k a =
      fun q => ∑ j, auxiliaryWeight P H i j * bubbleIntegrand (auxiliary P H i j) k a q
        from funext fun q => auxiliary_bubble h i k q a,
    NestedVP.energyFirstIntegral_finsetSum _ _ (fun j _ => (hj j).const_mul _)]
  simp only [NestedVP.energyFirstIntegral_const_mul]

/-- The order-two rows have the full-theory photon tree and one loop of any
complete flavour block. -/
theorem first_input (E : Option (Fin n) → Ct)
    (h : Physical P H) (he : 0 < P.ε) (k : Momentum) (a : Duo) :
    ∑ i, blockInput E P H D (first i) k a =
      gradedPol P H D 1 P.ε (-k) a.1 a.2 := by
  have ht (j : Fin 2) :
      blockInput E P H D (.tree 0 j) k a = (1/I) * ctTerm P (share D none) 0 k a := by
    unfold blockInput
    simp only [pieceCoeff, blockLeg, pieceParams, pieceTerms, Piece.n, ↓reduceIte,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact input_tree P (share D none) k 0 j a
  have hb : blockInput E P H D .bubble k a =
      ∑ b : Option (Fin n), (1/I) * energyFirstIntegral (bubbleIntegrand (own P H b) (-k) a) := by
    simp only [blockInput, blockLeg, pieceParams, pieceTerms, pieceCoeff, Piece.n,
      Nat.one_ne_zero, ↓reduceIte, one_mul]
    exact Finset.sum_congr rfl fun b _ => input_bubble (own P H b) (E b) k a
  rw [Fin.sum_univ_three]
  change blockInput E P H D .bubble k a + blockInput E P H D (.tree 0 0) k a +
    blockInput E P H D (.tree 0 1) k a = _
  rw [hb, ht, ht]
  rw [Fintype.sum_option]
  simp only [← Finset.mul_sum]
  simp_rw [bubble_value h he]
  change (1/I) * energyFirstIntegral (bubbleIntegrand P (-k) a) + _ + _ + _ = _
  let Q := photonParams P D
  unfold gradedPol vacuumPolarizationPart
  rw [show 2 * 1 = 2 from rfl, GradedProof.onePIPart_two_photon]
  change _ = (1/I) * Lepton.onePIFunction₂ Q (Lepton.leptonFlavors Q H) 0 2 2
    ![] ![] ![-k, -(-k)] ![] ![] ![a.1,a.2]
  rw [onePIFunction₂_photon_leptonFlavors_eq Q he h.hm h.electron.first h.electron.second
    h.electron.charge h.electron.mass h.aux_ok h.aux_gt]
  have hread (X : Params) :
      Lepton.onePIFunction₂ X (t1F X) 0 2 2 ![] ![] ![-k, -(-k)] ![] ![] ![a.1,a.2] =
      -I * ((X.δ₃ * (Minkowski.dot k k * Minkowski.metric a.1 a.2 - k a.1 * k a.2) : ℝ) : ℂ) +
        energyFirstIntegral (bubbleIntegrand X (-k) a) := by
    change WickModel.onePIFunction₂ X 0 2 2 ![] ![] ![-k,-(-k)] ![] ![] ![a.1,a.2] = _
    rw [WickModel.onePIFunction₂_eq_onePIFunction _ 0 2 2 (by norm_num),
      onePIFunction_vacuumPolarization]
    simp only [dot_neg, Pi.neg_apply, neg_mul_neg]
    rfl
  simp only [hread]
  have hw (i : Fin n) : (∑ j, auxiliaryWeight P H i j) = 0 := by
    unfold auxiliaryWeight
    rw [← Complex.ofReal_sum, sum_auxWeight P _ (h.pairs i).charge (h.pairs i).mass]
    rfl
  have haux (i : Fin n) :
      (∑ j, (auxWeight Q (H i) (auxMass (H i)) j : ℂ) *
        (-I * ((((auxParams Q (H i) (auxMass (H i)) j).δ₃ *
          (Minkowski.dot k k * Minkowski.metric a.1 a.2 - k a.1 * k a.2)) : ℝ) : ℂ) +
          energyFirstIntegral (bubbleIntegrand (auxParams Q (H i) (auxMass (H i)) j) (-k) a))) =
      ∑ j, auxiliaryWeight P H i j *
        energyFirstIntegral (bubbleIntegrand (auxiliary P H i j) (-k) a) := by
    change (∑ j, auxiliaryWeight P H i j *
      (-I * ((Q.δ₃ * (Minkowski.dot k k * Minkowski.metric a.1 a.2 - k a.1 * k a.2) : ℝ) : ℂ)
        + energyFirstIntegral (bubbleIntegrand (auxiliary P H i j) (-k) a))) = _
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw i, zero_mul, zero_add]
  simp only [haux]
  change _ = (1/I) * (-I * ((Q.δ₃ *
      (Minkowski.dot k k * Minkowski.metric a.1 a.2 - k a.1 * k a.2) : ℝ) : ℂ) +
      energyFirstIntegral (bubbleIntegrand P (-k) a) +
      ∑ i, ∑ j, auxiliaryWeight P H i j *
        energyFirstIntegral (bubbleIntegrand (auxiliary P H i j) (-k) a))
  unfold ctTerm photonCtFactor
  simp only [share, LeptonFamilies.pulled, Nat.zero_add, Nat.mul_one]
  have hQ : Q.δ₃ = P.e ^ 2 * D.d₃ 0 := rfl
  rw [hQ]
  ring

end

end QED.FourLoop.MuonTau

end
