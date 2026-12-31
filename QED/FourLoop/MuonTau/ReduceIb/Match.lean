module

public import QED.FourLoop.MuonTau.ReduceIb.Exchange

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine
open QED.ChainPilot.Mixed
open QED.GradedProof.VP2 QED.LeptonFamilies
open QED.PowerCounting (External)
open QED.TwoLoop.Insertion
open QED.TwoLoop QED.TwoLoop.NestedVP
open QED.ChainProof.SetANest
open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n N : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}
variable {κ : Fin N → Wick.VertexKind}

private theorem share_integrable (h : Physical P H) (hd : Lower P H D) (he : 0 < P.ε)
    (C : Contraction 0 2 κ) (hc : IsOnePI C)
    (hk : gradedOrder κ (0 : Grading κ) ≤ 5) (k : Momentum) (u v : Fin 4)
    (b : Option (Fin n)) :
      jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
        (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
          regulatedAmplitude (own P H b) (flavors (own P H b)) (share D b) C 0
            ![] ![k, -k] (lineMomentum₂ C ![] ![] ![k, -k] ℓ) ![] ![] ![u,v] := by
    have hp := h.own_physical b
    have hp' : Physical (own P H b) noHeavy :=
      ⟨⟨hp.he, hp.hm, fun i => i.elim0, ⟨hp.h₁,hp.h₂,hp.ha,hp.hb⟩,
        fun i => i.elim0⟩, hp.hγ, hp.hL, hp.ht⟩
    exact integrable_below (P := own P H b) (Φ := flavors (own P H b))
      (D := share D b) (rep := leptonRep) (b := 2) hp'.blocks (share_blocked hd.1 b)
      (show 0 < (own P H b).ε by cases b <;> exact he)
      (.of_one hc (by decide)) 0 hk ![] ![] ![k,-k] ![] ![] ![u,v]

private theorem amplitude_split_own (C : Contraction 0 2 κ) (hloop : OnOneLoop C)
    (k : Momentum) (u v : Fin 4) (p : Line C → Momentum) :
    Graded.regulatedAmplitude P (Lepton.leptonFlavors P H) D C 0 ![] ![k,-k] p ![] ![] ![u,v] =
      ∑ b : Option (Fin n), Graded.regulatedAmplitude (own P H b) (flavors (own P H b))
        (share D b) C 0 ![] ![k,-k] p ![] ![] ![u,v] := by
  refine (regulatedAmplitude_split (P := P) (Φ := Lepton.leptonFlavors P H) (D := D)
    (e := sorted) (Ψ := fun b => flavors (own P H b)) hloop mass_sorted coeff_sorted
    0 ![] ![k,-k] p ![] ![] ![u,v]).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b <;> rfl

/-- A single closed cycle with grade zero reads the complete fermion blocks. -/
theorem val0_split (h : Physical P H) (hd : Lower P H D) (he : 0 < P.ε)
    (C : Contraction 0 2 κ) (hc : IsOnePI C) (hloop : OnOneLoop C)
    (hk : gradedOrder κ (0 : Grading κ) ≤ 5) (k : Momentum) (u v : Fin 4) :
    val0 P (Lepton.leptonFlavors P H) D k u v C =
      ∑ b : Option (Fin n), val0 (own P H b) (flavors (own P H b)) (share D b) k u v C := by
  let c : ℂ := (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹
  let L (ℓ : Fin (loopCount C) → Momentum) := lineMomentum₂ C ![] ![] ![k,-k] ℓ
  let G (b : Option (Fin n)) (ℓ : Fin (loopCount C) → Momentum) :=
    c * regulatedAmplitude (own P H b) (flavors (own P H b)) (share D b) C 0
      ![] ![k,-k] (L ℓ) ![] ![] ![u,v]
  have hs := GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ
    (fun _ : Option (Fin n) => (1 : ℂ)) G
    (fun b _ => share_integrable h hd he C hc hk k u v b)
  simp only [one_mul] at hs
  change jointEnergyFirstIntegral (loopCount C) (fun ℓ =>
    c * regulatedAmplitude P (Lepton.leptonFlavors P H) D C 0
      ![] ![k,-k] (L ℓ) ![] ![] ![u,v]) =
    ∑ b, jointEnergyFirstIntegral (loopCount C) (G b)
  refine Eq.trans ?_ hs
  apply congrArg (jointEnergyFirstIntegral (loopCount C))
  funext ℓ
  rw [amplitude_split_own C hloop k u v (L ℓ), Finset.mul_sum]

/-- A grade-zero row without a photon tree is unchanged by replacing its
fermion counterterm data with an agreeing triple. -/
theorem val0_agree (X : Params) {E E' : Ct} (h : ∀ f,
    E.d₁ f 0 = E'.d₁ f 0 ∧ E.d₂ f 0 = E'.d₂ f 0 ∧ E.dm f 0 = E'.dm f 0)
    (C : Contraction 0 2 κ) (hc : ∀ t, κ t ≠ .photonCt) (k : Momentum) (u v : Fin 4) :
    val0 X (flavors X) E k u v C = val0 X (flavors X) E' k u v C := by
  unfold val0 Graded.contractionValue
  apply congrArg (jointEnergyFirstIntegral (loopCount C))
  funext ℓ
  apply congrArg (((((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹) * ·)
  unfold Graded.regulatedAmplitude
  refine Finset.sum_congr rfl fun φ _ => congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  congr 3
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold Wick.vertexFactor
  dsimp only
  split <;> rename_i hh
  · rfl
  · simp [hh, (h _).1]
  · simp [hh, (h _).2.1, (h _).2.2]
  · exact absurd hh (hc t)

/-- The complete sum of the two-loop rows, including the full photon tree. -/
theorem second_input (E : Option (Fin n) → Ct)
    (h : Physical P H) (hd : Lower P H D) (he : 0 < P.ε)
    (hE : ∀ b, OrderNine.lower (own P H b) (E b)) (k : Momentum) (a : Duo) :
    ∑ i, blockInput E P H D (second i) k a =
      gradedPol P H D 2 P.ε (-k) a.1 a.2 := by
  have ht (g : ℕ) (j : Fin 2) :
      blockInput E P H D (.tree g j) k a = (1/I) * ctTerm P (share D none) g k a := by
    unfold blockInput
    simp only [pieceCoeff, blockLeg, pieceParams, pieceTerms, Piece.n, ↓reduceIte,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact input_tree P (share D none) k g j a
  have hf (A : Piece) (hn : A.n = 1) :
      blockInput E P H D A k a = ∑ b, input (own P H b) (E b) k A a := by
    simp only [blockInput, blockLeg, pieceParams, pieceTerms, pieceCoeff, hn,
      Nat.one_ne_zero, ↓reduceIte, one_mul, realLeg, input]
    rfl
  have hv {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ)
      (hc : IsOnePI C) (hloop : OnOneLoop C) (hk : gradedOrder κ (0 : Grading κ) ≤ 5)
      (hct : ∀ t, κ t ≠ .photonCt) :
      (∑ b, val0 (own P H b) (flavors (own P H b)) (E b) (-k) a.1 a.2 C) =
        val0 P (Lepton.leptonFlavors P H) D (-k) a.1 a.2 C := by
    rw [val0_split h hd he C hc hloop hk]
    exact Finset.sum_congr rfl fun b _ =>
      (val0_agree _ (h.own_agree hd b _ (hE b)) C hct (-k) a.1 a.2).symm
  have hh (A : Piece) (hn : A.n = 1) {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 0 2 κ) (hc : IsOnePI C) (hl : OnOneLoop C)
      (hk : gradedOrder κ (0 : Grading κ) ≤ 5) (hct : ∀ t, κ t ≠ .photonCt)
      (hread : ∀ b, input (own P H b) (E b) k A a =
        -1 * ((1/I) * val0 (own P H b) (flavors (own P H b)) (E b) (-k) a.1 a.2 C)) :
      blockInput E P H D A k a =
        -1 * ((1/I) * val0 P (Lepton.leptonFlavors P H) D (-k) a.1 a.2 C) := by
    rw [hf A hn]
    simp only [hread, ← Finset.mul_sum, hv C hc hl hk hct]
  have s9 (f : Piece → ℂ) :
      ∑ i, f (second i) = f .VA + (f .VB + (f .VC + (f .G0 + (f .G1 +
        (f .F0 + (f .F1 + (f (.tree 1 0) + f (.tree 1 1)))))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [s9 (fun A => blockInput E P H D A k a), ht, ht]
  rw [hh .VA rfl repVA isOnePI_repVA (by decide +kernel) (by decide) (by decide)
        (fun b => input_VA _ _ _ (show (own P H b).ε ≠ 0 by cases b <;> exact he.ne') a),
      hh .VB rfl repVB isOnePI_repVB (by decide +kernel) (by decide) (by decide)
        (fun b => input_VB _ _ _ (show (own P H b).ε ≠ 0 by cases b <;> exact he.ne') a),
      hh .VC rfl repVC isOnePI_repVC (by decide +kernel) (by decide) (by decide)
        (fun b => input_VC _ _ _ (show (own P H b).ε ≠ 0 by cases b <;> exact he.ne') a),
      hh .G0 rfl repG0 isOnePI_repG0 (by decide +kernel) (by decide) (by decide)
        (fun b => input_G0 _ _ _ a),
      hh .G1 rfl repG1 isOnePI_repG1 (by decide +kernel) (by decide) (by decide)
        (fun b => input_G1 _ _ _ a),
      hh .F0 rfl repF0 isOnePI_repF0 (by decide +kernel) (by decide) (by decide)
        (fun b => input_F0 _ _ _ a),
      hh .F1 rfl repF1 isOnePI_repF1 (by decide +kernel) (by decide) (by decide)
        (fun b => input_F1 _ _ _ a)]
  change _ = vacuumPolarizationPart P (Lepton.leptonFlavors P H) D 2 (-k) a.1 a.2
  rw [vacuumPolarizationPart_two_eq]
  simp only [ctTerm, photonCtFactor, share, pulled, dot_neg, Pi.neg_apply, neg_mul_neg,
    one_div, Complex.inv_I]
  ring_nf!
  rw [Complex.I_sq]
  ring

end

end QED.FourLoop.MuonTau

end
