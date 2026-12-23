/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecayBasic
public import QED.ChainProof.SetDPhotonLim
public import QED.ChainProof.RegDecouple
import QED.ChainProof.SetDDecayTerm
import QED.ChainProof.SetDPhotonLimWord
import QED.ChainProof.SetDWardParamWordBounds
import all QED.ChainProof.SetDPhotonLim
import all QED.ChainProof.SetDPhotonLimProjector

/-! # Heavy-loop decoupling of the massless-photon Pauli value

The value at closed-loop mass `M` and its scaled mass derivative tend to zero. This is the
decay input of the regulator-removal theorem for the set (d) value.
-/

public section

open Complex Filter MeasureTheory
open scoped Topology
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDPauli

open QED.ChainProof.SetDDecay

private theorem heavyDecay_nine (w : SdSoftWord) (hb : w.bump = false)
    (hm : 0 < w.m) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    HeavyDecay (fun M => sdParamWordValue w.o w.g 0 w.m M (restMomentum w.m) 0
      (sdRaisedDirection w.ρ) false (some false) w.j w.rs K) := by
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  let c := sdSoftClass w.g
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softClass_rows w.g w.j
  have hT := HeavyDecay.sum (s := terms) fun T hT =>
    heavyDecay_choiceIntegral (by decide : 0 < 8) c (sd_softClass_surjective w.g) w hm hslot hc
      hFlip T (Finset.mem_filter.mp hT).2
  refine ((hT.const_mul K).const_mul (((8).factorial : ℂ) * I ^ 3)).congr (R := w.m)
    fun M hM => ?_
  have hMp : 0 < M := hm.trans hM
  let v := withMass w M
  let a := sdParamAlpha w.o w.g
  let p := sdParamOffsets w.g (restMomentum w.m) 0
  let P := sdProductPoly a p
    (sdParamWordPoly w.m M (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs) K
  have hd : P.totalDegree + 4 * 3 < 2 * (8 + 1) :=
    (Nat.add_le_add_right
      (sd_productPoly_degree_le a p _ K _ fun i =>
        sd_paramWordPoly_degree w.m M _ false w.g (some false) w.j w.rs i) _).trans_lt
      (sd_paramWordDegree_num_total false w.g w.j)
  have hh := sd_pvL_eq_integral_evenWick a p (sdParamMasses 0 w.m M) P
    (sd_paramAlpha_span w.o w.g) (sd_zero_photon_remainder_ae w.o w.g hMp) hd
    (sd_integrable_soft_nine v hb hm hM.le hρ hslot hFlip K)
  have hval : sdParamWordValue w.o w.g 0 w.m M (restMomentum w.m) 0
      (sdRaisedDirection w.ρ) false (some false) w.j w.rs K =
        pvL a p (sdParamMasses 0 w.m M) P := by
    simp only [sdParamWordValue, Option.some.injEq, Bool.false_eq_true, ite_false, P, a, p]
  rw [hval, hh]
  congr 1
  rw [← integral_finsetSum terms fun T hT =>
    sd_integrable_softChoiceKernel (by decide : 0 < 8) c (sd_softClass_surjective w.g)
      v hm hM.le hslot hc hFlip T (Finset.mem_filter.mp hT).2, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    sd_evenWickKernel_nine_expand v hb hρ K z.1 z.2)

private theorem heavyDecay_ten (w : SdSoftWord) (hb : w.bump = true)
    (hm : 0 < w.m) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    HeavyDecay (fun M => sdParamWordValue w.o w.g 0 w.m M (restMomentum w.m) 0
      (sdRaisedDirection w.ρ) false (some true) w.j w.rs K) := by
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  let c := sdSoftRepeatClass w.g w.j
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softRepeatClass_rows w.g w.j
  have hT := HeavyDecay.sum (s := terms) fun T hT =>
    heavyDecay_choiceIntegral (by decide : 0 < 9) c (sd_softRepeatClass_surjective w.g w.j)
      w hm hslot hc hFlip T (Finset.mem_filter.mp hT).2
  refine ((hT.const_mul K).const_mul (((9).factorial : ℂ) * I ^ 3)).congr (R := w.m)
    fun M hM => ?_
  have hMp : 0 < M := hm.trans hM
  let v := withMass w M
  let a := sdParamRepeat (sdParamAlpha w.o w.g) w.j
  let p := sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j
  let R : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc
    (sdParamWordPoly w.m M (sdRaisedDirection w.ρ) false w.g (some true) w.j w.rs) 1
  let P := sdProductPoly a p R K
  let d : Fin 10 → ℕ := Fin.snoc (sdParamWordDegree false w.g (some true) w.j) 0
  have hD (i : Fin 10) : (R i).totalDegree ≤ d i := by
    induction i using Fin.lastCases with
    | last => simp only [R, d, Fin.snoc_last, MvPolynomial.totalDegree_one, le_refl]
    | cast i =>
      simpa only [R, d, Fin.snoc_castSucc] using
        sd_paramWordPoly_degree w.m M (sdRaisedDirection w.ρ) false w.g (some true) w.j w.rs i
  have hd : P.totalDegree + 4 * 3 < 2 * (9 + 1) :=
    (Nat.add_le_add_right (sd_productPoly_degree_le a p R K d hD) _).trans_lt
      (sd_paramWordDegree_den_total false w.g w.j)
  have hspan (y : Fin 3 → ℝ) (h : ∀ i, ∑ k, a i k * y k = 0) : y = 0 :=
    sd_paramAlpha_span w.o w.g y fun i => by
      simpa only [a, sdParamRepeat, Fin.snoc_castSucc] using h i.castSucc
  have hh := sd_pvL_eq_integral_evenWick a p (sdParamRepeat (sdParamMasses 0 w.m M) w.j) P
    hspan (sd_zero_photon_repeat_remainder_ae w.o w.g w.j hMp) hd
    (sd_integrable_soft_ten v hb hm hM.le hρ hslot hFlip K)
  have hval : sdParamWordValue w.o w.g 0 w.m M (restMomentum w.m) 0
      (sdRaisedDirection w.ρ) false (some true) w.j w.rs K =
        pvL a p (sdParamRepeat (sdParamMasses 0 w.m M) w.j) P := by
    simp only [sdParamWordValue, ↓reduceIte, P, R, a, p]
  rw [hval, hh]
  congr 1
  rw [← integral_finsetSum terms fun T hT =>
    sd_integrable_softChoiceKernel (by decide : 0 < 9) c (sd_softRepeatClass_surjective w.g w.j)
      v hm hM.le hslot hc hFlip T (Finset.mem_filter.mp hT).2, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    sd_evenWickKernel_ten_expand v hb hρ K z.1 z.2)

private theorem heavyDecay_word {m : ℝ} (hm : 0 < m)
    (o : Bool) (g : Fin 3) (j : Fin 4) (hj : (sdSlots g j).2 = true)
    (bump : Bool) (ρ : Fin 4) (hρ : ρ ≠ 0) (u : Fin 3 → Fin 4) (μ α β : Fin 4)
    (a : SdOpenSpin) (b : SdClosedSpin) :
    HeavyDecay (fun M => sdParamWordValue o g 0 m M (restMomentum m) 0 (sdRaisedDirection ρ)
      false (some bump) j (sdParamSpinPairs a b)
        (sdPhotonSpinCoeff o g u (fun _ => false) μ α β a b)) := by
  set K := sdPhotonSpinCoeff o g u (fun _ => false) μ α β a b with hKdef
  by_cases hK : K = 0
  · simp only [hK, sd_zeroCoeff_wordValue]
    exact heavyDecay_zero
  have hCoeff : sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b ≠ 0 := by
    intro hz
    exact hK (by simp only [hKdef, sdPhotonSpinCoeff, hz, mul_zero])
  let w : SdSoftWord := ⟨o, g, j, bump, ρ, m, m, sdParamSpinPairs a b⟩
  have hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0 := by
    simpa only [w, SdSoftWord.flip, SdSoftWord.closedPair, bne_iff_ne] using
      sd_closed_spin_flip_even o g u μ α β a b hCoeff
  cases hb : bump
  · exact heavyDecay_nine w hb hm hρ hj hFlip K
  · exact heavyDecay_ten w hb hm hρ hj hFlip K

/-- The massless-photon Pauli value and its scaled closed-mass derivative decay. -/
theorem heavyDecay_Ainf {m : ℝ} (hm : 0 < m) : HeavyDecay (Ainf (m := m)) := by
  have hentry (μ ρ : Fin 4) (hρ : ρ ≠ 0) (α β : Fin 4) :
      HeavyDecay (fun M => sdPhysicalSoftTensor 1 m M 0 μ ρ α β) := by
    simp only [sdPhysicalSoftTensor, Matrix.of_apply]
    refine HeavyDecay.const_mul ?_ _
    refine .sum fun u₁ _ => .sum fun u₀ _ => .sum fun u₂ _ => .sum fun o _ => .sum fun g _ =>
      .sum fun j hj => .sum fun bump _ => .sum fun a _ => .sum fun b _ => ?_
    exact heavyDecay_word hm o g j (Finset.mem_filter.mp hj).2 bump ρ hρ ![u₀, u₁, u₂] μ α β a b
  unfold Ainf
  have hproj : HeavyDecay (fun M => covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m M 0)) := by
    simp_rw [sd_covariantPauliValue_spatial_sum 1 m hm.ne', div_eq_mul_inv]
    refine ((HeavyDecay.const_mul ?_ _).mul_const _).mul_const _
    exact .sum fun a _ => .sum fun ρ hρ => .sum fun α _ => .sum fun β _ =>
      (hentry a ρ (Finset.mem_erase.mp hρ).1 α β).mul_const _
  exact hproj.re.clm (ContinuousLinearMap.mul ℝ ℝ (64 * Real.pi ^ 6))

theorem tendsto_Ainf_atTop {m : ℝ} (hm : 0 < m) : Tendsto (Ainf (m := m)) atTop (𝓝 0) :=
  (heavyDecay_Ainf hm).1

theorem eventually_differentiableAt_Ainf {m : ℝ} (hm : 0 < m) :
    ∀ᶠ M in atTop, DifferentiableAt ℝ (Ainf (m := m)) M :=
  (heavyDecay_Ainf hm).eventually_differentiableAt

theorem tendsto_mul_deriv_Ainf_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun M => M * deriv (Ainf (m := m)) M) atTop (𝓝 0) :=
  (heavyDecay_Ainf hm).tendsto_mul_deriv

/-- Heavy-loop decay in the log-Lipschitz form used to remove the regulator masses. -/
theorem ainf_logLipschitz_decay {m : ℝ} (hm : 0 < m) : ∃ (ω : ℝ → ℝ) (M₀ : ℝ),
    Tendsto (Ainf (m := m)) atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
    ∀ M₁ M₂, M₀ < M₁ → M₁ ≤ M₂ →
      |Ainf (m := m) M₂ - Ainf (m := m) M₁| ≤ ω M₁ * Real.log (M₂ / M₁) := by
  obtain ⟨ω, M₀, hω, hL⟩ := (heavyDecay_Ainf hm).exists_logLipschitz
  exact ⟨ω, M₀, tendsto_Ainf_atTop hm, hω, hL⟩

/-- The regulator limit of the set (d) value at nonzero charge is the massless-photon value
with the closed loop at the external mass. -/
theorem regLimitPV_sdPauliValue {e m : ℝ} (hm : 0 < m) (he : e ≠ 0) :
    RegLink.RegLimitPV (Ainf (m := m) m) (sdPauliValue e m) :=
  RegDecouple.regLimitPV_pvValue (fun _ hM => tendsto_sdPauliFlavour hm hM he) rfl
    (tendsto_Ainf_atTop hm) (eventually_differentiableAt_Ainf hm)
    (tendsto_mul_deriv_Ainf_atTop hm)

end QED.ChainProof.SetDPauli

end
