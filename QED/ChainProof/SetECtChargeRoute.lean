/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtChargeGraph
public import QED.ChainProof.SetECtProjClass

/-!
# The charge projections of the one- and two-loop routings

The analogues for the charge projection `chP` at zero transfer of `link_two_zero`, `link_one_zero`,
`link_one_insert` (the integrand as a trace) and of `contourValue_two`, `contourValue_one` (the
limit as a contour value in the photon momenta, at the photon energies `σ`).
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (matrixAct matrixAct_apply)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Insertion (photonScalar)
open QED.Integration.TwoLoop (class5LoopMatrix)
open QED.ChainProof.SetECtLine QED.ChainProof.SetESplit
open QED.ChainProof.SetEEnum (seIns1 seIns)

namespace QED.ChainProof.SetECtNumLink

/-! ### The integrands -/

/-- The charge trace of the two-loop skeleton `(s, j)`, with the photon denominators. -/
noncomputable def seCtChTwo (s : Fin 2) (j : Fin 3) (w : Fin 5 → ℂ) (ν : Fin 4 → ℕ) (δ₂ δm : ℂ)
    (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ * seCtCh (seCtOrd2 s) j w
    fun i => seCtSlot δ₂ δm (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) 0 (ν i)

/-- The charge trace of the one-loop vertex, with the photon denominator. -/
noncomputable def seCtChOneV (w : Fin 3 → ℂ) (ν : Fin 2 → ℕ) (δ₂ δm : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  (dotV k k)⁻¹ * seCtCh seCtOrd1 0 w
    fun i => seCtSlot δ₂ δm (seCtCoeff 0 i) (sdUnitRestMomentum - k) 0 (ν i)

theorem linkOneK_neg (Q : Params) (ℓ : Fin 4 → ℝ) : linkOneK Q (-ℓ) = linkOneK Q ℓ := by
  rw [linkOneK, linkOneK, linkPhot, linkPhot, smul_neg, photonScalar_neg, dotV_cx_neg]

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- The two-loop form of `OpenData.chP_eq_seCtCh`. -/
theorem chLink_two {C : Contraction 1 1 κ} {O : OpenData C 2} {row : Line C → Fin 2 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3} {pos : Fin n → Fin 4}
    (R : TwoRoute O row ext s j pos) (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (ℓ : Fin 2 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) (w : Fin 5 → ℂ)
    (ν : Fin 4 → ℕ)
    (h : ∀ μ r, O.dualLine Q (fun i => OpenData.coef (decide (j.val < (pos i).val)))
        (fun i => elTwo s j ℓ (pos i)) 0 μ r =
      ((I * Q.e) ^ 5 * propB Q ^ 4) • seCtLine (seCtOrd2 s) j w
        (fun i => seCtSlot Q.δ₂ Q.δm (seCtCoeff j i) (cx (elTwo s j ℓ i)) 0 (ν i)) r μ) :
    chP (linkIntegrand Q C row ext (fun t => Q.m • ℓ t) (restMomentum Q.m) (restMomentum Q.m)) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtChTwo s j w ν Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  rw [O.chP_eq_seCtCh Q hm hε row ext ℓ (fun i => decide (j.val < (pos i).val))
    (fun i => elTwo s j ℓ (pos i)) (phTwo s j ℓ) R.hside R.hphot (fun i => by rw [R.hrow]; rfl)
    (fun c => by rw [R.hrow']; rfl) (fun i => hD _) (seCtOrd2 s) j w _ _ h,
    Fin.prod_univ_two, twoK_eq Q hm _ _ (hk 0) (hk 1)]
  simp only [seCtChTwo, seCtQ2_phTwo]

/-- **No insertion.** -/
theorem chLink_two_zero {κ : Fin 5 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 2}
    {row : Line C → Fin 2 → ℤ} {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3}
    (R : TwoRoute O row ext s j id) (hx : ∀ i, O.ord i = O.x0.1 ↔ i.val = j.val + 1)
    (ht : ∀ i : Fin 5, i.val ≠ j.val + 1 → O.tag (O.ord i) = seCtOrd2 s (j.succ.predAbove i))
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (ℓ : Fin 2 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) (w : Fin 5 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord i)) (w i)) :
    chP (linkIntegrand Q C row ext (fun t => Q.m • ℓ t) (restMomentum Q.m) (restMomentum Q.m)) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtChTwo s j w 0 Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  refine chLink_two R Q hm hε ℓ hk hD w 0 fun μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord i)) (O.lab μ r (O.ord i)) c q 0 =
      (I * Q.e) • twoVert s j w r μ i := fun i c q => by
    have h := lab_eq O (f := id) hx ht r μ i
    change gamma (O.lab μ r (O.ord i)) = _ at h
    rw [vtxD_of_isWeight (hw i), h]; rfl
  rw [seCtLine_two]
  unfold OpenData.dualLine
  simp only [hG, coef_two]
  change (I * Q.e) • twoVert s j w r μ 4 * (propB Q • seCtProp (seCtCoeff j 3) _ 0) *
    (I * Q.e) • twoVert s j w r μ 3 * (propB Q • seCtProp (seCtCoeff j 2) _ 0) *
    (I * Q.e) • twoVert s j w r μ 2 * (propB Q • seCtProp (seCtCoeff j 1) _ 0) *
    (I * Q.e) • twoVert s j w r μ 1 * (propB Q • seCtProp (seCtCoeff j 0) _ 0) *
      (I * Q.e) • twoVert s j w r μ 0 = _ • (_ * seCtProp (seCtCoeff j 3) _ 0 * _ *
        seCtProp (seCtCoeff j 2) _ 0 * _ * seCtProp (seCtCoeff j 1) _ 0 * _ *
        seCtProp (seCtCoeff j 0) _ 0 * _)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- The one-loop form of `OpenData.chP_eq_seCtCh`. -/
theorem chLink_one {C : Contraction 1 1 κ} {O : OpenData C 1} {row : Line C → Fin 1 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {side : Fin n → Bool} (R : OneRoute O row ext side) (Q : Params)
    (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ) (ν : Fin 2 → ℕ)
    (h : ∀ μ r, O.dualLine Q (fun i => OpenData.coef (side i)) (fun _ => restU + ℓ) 0 μ r =
      ((I * Q.e) ^ 3 * propB Q ^ 2) • seCtLine seCtOrd1 0 w
        (fun i => seCtSlot Q.δ₂ Q.δm (seCtCoeff 0 i) (cx (restU + ℓ)) 0 (ν i)) r μ) :
    chP (linkIntegrand Q C row ext (fun _ => Q.m • ℓ) (restMomentum Q.m) (restMomentum Q.m)) =
      linkOneK Q ℓ * seCtChOneV w ν Q.δ₂ Q.δm (cx (-ℓ)) := by
  have hb := O.chP_eq_seCtCh Q hm hε row ext (fun _ => ℓ) side (fun _ => restU + ℓ)
    (fun _ => row (.inr (O.phot 0)) 0 • ℓ) R.hside
    (fun c => by obtain rfl := Subsingleton.elim c 0; exact R.hphot)
    (fun i => by rw [Fin.sum_univ_one, R.hrow, one_smul])
    (fun c => by obtain rfl := Subsingleton.elim c 0; rw [Fin.sum_univ_one]) (fun _ => hD)
    seCtOrd1 0 w _ _ h
  have hph : photonScalar Q.mγ Q.Λ 0 (Q.m • row (.inr (O.phot 0)) 0 • ℓ) =
      photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ) := by
    rcases R.hrow' with h | h
    · rw [h, one_smul]
    · rw [h, neg_one_smul, smul_neg, photonScalar_neg]
  rw [hb, Fin.prod_univ_one, hph, oneK_eq Q hm ℓ hk]
  simp only [seCtChOneV, cx_neg_mom]

/-- **No insertion.** -/
theorem chLink_one_zero {κ : Fin 3 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 1}
    {row : Line C → Fin 1 → ℤ} {ext : Line C → Fin 2 → ℤ}
    (R : OneRoute O row ext fun i => decide (i = 1)) (hx : ∀ i, O.ord i = O.x0.1 ↔ i = 1)
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord i)) (w i)) :
    chP (linkIntegrand Q C row ext (fun _ => Q.m • ℓ) (restMomentum Q.m) (restMomentum Q.m)) =
      linkOneK Q ℓ * seCtChOneV w 0 Q.δ₂ Q.δm (cx (-ℓ)) := by
  refine chLink_one R Q hm hε ℓ hk hD w 0 fun μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord i)) (O.lab μ r (O.ord i)) c q 0 =
      (I * Q.e) • oneVert w r μ i := fun i c q => by
    rw [vtxD_of_isWeight (hw i), OpenData.lab, oneVert]
    simp only [hx, Subsingleton.elim (O.tag _) 0]
  rw [seCtLine_one]
  unfold OpenData.dualLine
  simp only [hG, coef_eq 0]
  change (I * Q.e) • oneVert w r μ 2 * (propB Q • seCtProp (seCtCoeff 0 1) _ 0) *
    (I * Q.e) • oneVert w r μ 1 * (propB Q • seCtProp (seCtCoeff 0 0) _ 0) *
      (I * Q.e) • oneVert w r μ 0 = _ • (_ * seCtProp (seCtCoeff 0 1) _ 0 * _ *
        seCtProp (seCtCoeff 0 0) _ 0 * _)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **One insertion on the line `l`.** -/
theorem chLink_one_insert {κ : Fin 4 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 1}
    {row : Line C → Fin 1 → ℤ} {ext : Line C → Fin 2 → ℤ} (l : Fin 2)
    (R : OneRoute O row ext fun i => decide (l.predAbove i = 1))
    (hx : ∀ i, O.ord ((seIns1 l).succAbove i) = O.x0.1 ↔ i = 1)
    (hct : κ (O.ord (seIns1 l)) = .fermionCt)
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord ((seIns1 l).succAbove i))) (w i)) :
    chP (linkIntegrand Q C row ext (fun _ => Q.m • ℓ) (restMomentum Q.m) (restMomentum Q.m)) =
      linkOneK Q ℓ * seCtChOneV w (Pi.single l 1) Q.δ₂ Q.δm (cx (-ℓ)) := by
  refine chLink_one R Q hm hε ℓ hk hD w _ fun μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord ((seIns1 l).succAbove i)))
      (O.lab μ r (O.ord ((seIns1 l).succAbove i))) c q 0 =
      (I * Q.e) • oneVert w r μ i := fun i c q => by
    rw [vtxD_of_isWeight (hw i), OpenData.lab, oneVert]
    simp only [hx, Subsingleton.elim (O.tag _) 0]
  have hX : ∀ ν, vtxD Q (κ (O.ord (seIns1 l))) ν
      (OpenData.prev (-1 / 2) (fun i => OpenData.coef (decide (l.predAbove i = 1))) (seIns1 l))
      (OpenData.prev restU (fun _ : Fin 3 => restU + ℓ) (seIns1 l)) 0 =
      (-I * Q.m) • seCtIns Q.δ₂ Q.δm (seCtCoeff 0 l) (cx (restU + ℓ)) 0 := fun ν => by
    rw [hct, mul_smul, ← coef_eq 0]
    fin_cases l <;> rfl
  rw [seCtLine_one]
  refine (dualProd_one_insert l (I * Q.e) (propB Q) (-I * Q.m) (propB_mul hm) _ (oneVert w r μ) _
    (fun i => seCtProp (seCtCoeff 0 i) (cx (restU + ℓ)) 0) _ (fun i => hG i _ _) (hX _)
    fun i => by rw [← coef_eq 0]; rfl).trans ?_
  congr 1
  fin_cases l <;> simp [seCtSlot]

end QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

open QED.ChainProof.SetECtNumLink

/-! ### The contour values -/

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- **Two loops.** Among the electron lines there has to be, for each segment of the skeleton, one
without `fermionCt` at its head (`f`). -/
theorem contourValue_chTwo {C : Contraction 1 1 κ} {O : OpenData C 2} {row : Line C → Fin 2 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3} {pos : Fin n → Fin 4}
    (T : TwoRoute O row ext s j pos) (hpos : Function.Surjective pos) {f : Fin 3 → Fin n}
    (hf : Function.Injective f) (hκ : ∀ i, κ (O.ord (f i).succ) ≠ .fermionCt)
    (hseg : ∀ i, j.predAbove (pos (f i)) = i) {Q : Params} {σ : ℝ} (hσ : Shift Q σ)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ a b, X ε p' p μ a b = jointEnergyFirstIntegral 2 fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ a b)
    {G : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hG : ∀ ℓ : Fin 2 → Fin 4 → ℝ, (∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0) →
      (∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) →
      chP (linkIntegrand { Q with ε := 0 } C row ext (fun t => Q.m • ℓ t) (restMomentum Q.m)
          (restMomentum Q.m)) =
        linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
          G (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1))) :
    ∃ v, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkTwoK Q (k 0) (k 1) * G (cx (k 0)) (cx (k 1))) v ∧
      Tendsto (fun ε => chP (X ε (restMomentum Q.m) (restMomentum Q.m))) (𝓝[>] 0)
        (𝓝 ((Q.m : ℂ) ^ 8 * v)) := by
  have hel : ∀ i, row (.inl (O.line i)) = fun t => ∑ c, segC s (j.predAbove (pos i)) c *
      photN s j c t := fun i => by
    rw [T.hrow]; exact funext (electron_row s j (pos i))
  refine contourValue_charge (N := loopN s j) ⟨T.hside, T.hphot⟩ hσ.hm
    (powerCount_of_pick (isUnit_photN s j).1 T.hrow' hf hκ fun E _ _ ℓ => ?_) (isUnit_photN s j).2
      (fun _ => hσ.pos.ne') ?_ hX fun k hk hD => ?_
  · set p := rowv (photN s j 0) ℓ
    set q := rowv (photN s j 1) ℓ
    have h : ∀ i : Fin 3, rowv (row (.inl (O.line (f i)))) ℓ =
        (segC s i 0 : ℝ) • p + (segC s i 1 : ℝ) • q := fun i => by
      rw [hel, hseg]
      simp only [rowv, p, q, Fin.sum_univ_two]
      push_cast
      module
    simp only [h, Fin.prod_univ_two, Fin.prod_univ_three]
    have h1 : ‖(-1 : ℝ) • p + (0 : ℝ) • q‖ = ‖p‖ := by simp
    have h2 : ‖(0 : ℝ) • p + (-1 : ℝ) • q‖ = ‖q‖ := by simp
    have h3 : ‖q‖ ≤ ‖(-1 : ℝ) • p + (-1 : ℝ) • q‖ + ‖p‖ := by
      have h4 := norm_sub_le (-((-1 : ℝ) • p + (-1 : ℝ) • q)) p
      rw [norm_neg] at h4
      convert h4 using 2
      module
    have h5 := norm_nonneg p
    have h6 := norm_nonneg q
    set x := ‖(-1 : ℝ) • p + (-1 : ℝ) • q‖
    have h7 : 0 ≤ x := norm_nonneg _
    have e1 : ∀ s, segC s 0 = ![-1, 0] ∧ segC s 1 = ![-1, -1] := by decide
    have e2 : ∀ s, segC s 2 = ![0, -1] ∨ segC s 2 = ![-1, 0] := by decide
    have h8 := mul_nonneg h5 h6
    have h9 := mul_nonneg h5 h7
    have h10 := mul_nonneg h7 h6
    rcases e2 s with e2 | e2 <;>
      simp only [(e1 s).1, (e1 s).2, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
        Int.cast_one, Int.cast_zero, h1, h2]
    · change (1 + ‖p‖) * (1 + ‖q‖) ≤ (1 + ‖p‖) * (1 + x) * (1 + ‖q‖)
      nlinarith [mul_nonneg h9 h6]
    · change (1 + ‖p‖) * (1 + ‖q‖) ≤ (1 + ‖p‖) * (1 + x) * (1 + ‖p‖)
      nlinarith [mul_nonneg h9 h5, mul_nonneg h5 h5, mul_nonneg h5 (sub_nonneg.2 h3)]
  · have key : ∀ g : Fin 2 → ℤ, ∑ t, (g t : ℝ) * (Q.m * ∑ r, loopN s j t r * σ) =
        Q.m * (((∑ t, g t * ∑ r, loopN s j t r : ℤ) : ℝ) * σ) := fun g => by
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    rintro (i | ⟨c, b⟩)
    · have h1 : (projLines O Q row fun i => decide (j.val < (pos i).val)).off
          (fun t => Q.m * ∑ r, loopN s j t r * σ) (.inl i) = Q.m * (1 +
            ((∑ t, class5LoopMatrix (innerRep s j) (Fin.castLE (by decide) (pos i)) t *
              ∑ r, loopN s j t r : ℤ) : ℝ) * σ) := by
        simp only [ProjLines.off, projLines, Sum.elim_inl, T.hrow, key, restMomentum_eq]
        simp [restU]
        ring
      rw [h1]
      change _ < Q.m ^ 2
      rcases electron_off s j (pos i) with h | h <;> rw [h]
      · convert hσ.electron (.inl rfl) using 3; push_cast; ring
      · convert hσ.electron (.inr rfl) using 3; push_cast; ring
    · have h1 : (projLines O Q row fun i => decide (j.val < (pos i).val)).off
          (fun t => Q.m * ∑ r, loopN s j t r * σ) (.inr (c, b)) = Q.m * σ := by
        simp only [ProjLines.off, projLines, Sum.elim_inr, T.hrow', key, Pi.zero_apply, add_zero]
        rw [show (∑ t, class5LoopMatrix (innerRep s j) (![4, 5] c) t * ∑ r, loopN s j t r) = 1 from
          photon_off s j c, Int.cast_one, one_mul]
      rw [h1]
      exact hσ.photon b
  · have h1 := hG (matrixAct (Fin 4 → ℝ) (loopN s j) k) (fun c => by
      rw [phTwo_loopN]; exact hk c) fun i => by
        obtain ⟨i', rfl⟩ := hpos i
        have h2 := hD (.inl i')
        rw [den_electron, T.hrow] at h2
        exact right_ne_zero_of_mul h2
    rwa [phTwo_loopN, phTwo_loopN] at h1

/-- **One loop**, with the photon momentum `k` and the loop momentum `-k` along the electron
line. -/
theorem contourValue_chOne {C : Contraction 1 1 κ} {O : OpenData C 1} {row : Line C → Fin 1 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {side : Fin n → Bool} (T : OneRoute O row ext side) (i₀ : Fin n)
    (hκ : κ (O.ord i₀.succ) ≠ .fermionCt) {Q : Params} {σ : ℝ} (hσ : Shift Q σ)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ a b, X ε p' p μ a b = jointEnergyFirstIntegral 1 fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ a b)
    {G : (Fin 4 → ℂ) → ℂ}
    (hG : ∀ ℓ : Fin 4 → ℝ, dotV (cx ℓ) (cx ℓ) ≠ 0 →
      dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0 →
      chP (linkIntegrand { Q with ε := 0 } C row ext (fun _ => Q.m • ℓ) (restMomentum Q.m)
          (restMomentum Q.m)) =
        linkOneK Q ℓ * G (cx (-ℓ))) :
    ∃ v, ContourValue (L := 1) (fun _ => σ) (fun k => linkOneK Q (k 0) * G (cx (k 0))) v ∧
      Tendsto (fun ε => chP (X ε (restMomentum Q.m) (restMomentum Q.m))) (𝓝[>] 0)
        (𝓝 ((Q.m : ℂ) ^ 4 * v)) := by
  have hrow : ∀ i, row (.inl (O.line i)) = fun _ => 1 := fun i => funext fun t => by
    obtain rfl := Subsingleton.elim t 0; exact T.hrow i
  have hN : IsUnit (Matrix.of fun _ : Fin 1 => row (.inr (O.phot 0))).det := by
    rw [Matrix.det_fin_one, Matrix.of_apply, Int.isUnit_iff]; exact T.hrow'
  have h1 : ∀ k : Fin 1 → Fin 4 → ℝ, matrixAct (Fin 4 → ℝ) (-1) k = fun _ => -k 0 := fun k => by
    funext s
    obtain rfl := Subsingleton.elim s 0
    simp [matrixAct_apply]
  refine contourValue_charge (N := -1) ⟨T.hside, fun c => by
      obtain rfl := Subsingleton.elim c 0; exact T.hphot⟩ hσ.hm
    (powerCount_of_pick (f := fun _ : Fin 1 => i₀) hN (fun c => by
      obtain rfl := Subsingleton.elim c 0; rfl) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => hκ) fun E _ _ ℓ => ?_) (by simp) (fun _ => hσ.pos.ne') ?_ hX
      fun k hk hD => ?_
  · simp only [Fin.prod_univ_one, hrow, rowv, Fin.sum_univ_one, Matrix.of_apply]
    rcases T.hrow' with h | h <;> simp [h]
  · rintro (i | ⟨c, b⟩)
    · have h : (projLines O Q row side).off (fun s => Q.m *
          ∑ r, (-1 : Matrix (Fin 1) (Fin 1) ℤ) s r * σ) (.inl i) = Q.m * (1 - 1 * σ) := by
        simp [ProjLines.off, projLines, hrow, restMomentum_eq, restU]
        ring
      rw [h]
      exact hσ.electron (.inl rfl)
    · obtain rfl := Subsingleton.elim c 0
      have h : (projLines O Q row side).off (fun s => Q.m *
          ∑ r, (-1 : Matrix (Fin 1) (Fin 1) ℤ) s r * σ) (.inr (0, b)) ^ 2 = (Q.m * σ) ^ 2 := by
        rcases T.hrow' with h | h <;> simp [ProjLines.off, projLines, h]
      rw [h]
      exact hσ.photon b
  · simp only [h1] at hD ⊢
    have h2 := hD (.inl i₀)
    rw [den_electron (fun _ => -k 0), hrow] at h2
    have h3 := hG (-k 0) (by rw [dotV_cx_neg]; exact hk 0)
      (by simpa using right_ne_zero_of_mul h2)
    rwa [neg_neg, linkOneK_neg] at h3

end QED.ChainProof.SetECtProj

end
