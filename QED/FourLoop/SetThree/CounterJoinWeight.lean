/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ShareLevels
public import QED.ChainProof.SetECtFacTwo
public import QED.ThreeLoopE.SetECtDensOneInt

/-!
# The counterterm density with three photon weights

The factors of the counterterm density `ctDens 4` are integrable against all photon weights of the
class `PhotonWeight c` with `c ≤ 1` (`integrable_one`, `integrable_two`), because every such weight
is bounded by a multiple of one plain regulator (`exists_le_ctReg`). So the integral of `ctDens 4`
against a product of three weights is a polynomial in the integrals `oneW`, `twoW` of the factors
(`integral_ctDens_weights`).
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed QED.ChainProof.SetEThree
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)

namespace QED.FourLoop.SetThree

/-! ### Comparison with a plain regulator -/

theorem ctReg_pos' {μ M a : ℝ} (hμ : 0 < μ) (hM : μ < M) (ha : 0 < a) : 0 < ctReg μ M a := by
  unfold ctReg
  have := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hM hμ.le two_ne_zero) ha
  exact sub_pos.2 (Real.exp_lt_exp.2 (by linarith))

/-- A photon weight is bounded by a multiple of the regulator with the masses `√c / 2` and `√c`. -/
theorem exists_le_ctReg {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) :
    ∃ C, ∀ a, 0 < a → |w a| ≤ C * ctReg (√c / 2) √c a := by
  obtain ⟨C, hC, hw⟩ := h.exists_bound
  have hc := h.pos
  refine ⟨C * (4 / (3 * c)), fun a ha => (hw a ha).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hs : √c ^ 2 = c := Real.sq_sqrt hc.le
  have h1 : Real.exp (-((√c / 2) ^ 2 * a)) =
      Real.exp (-(c * a)) * Real.exp (3 * c / 4 * a) := by
    rw [← Real.exp_add, div_pow, hs]; congr 1; ring
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3 * c / 4 * a))
    (Real.exp_pos (-(c * a))).le
  rw [ctReg, h1, hs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The quotient by the regulator is measurable and bounded on the half line. -/
private theorem ratio {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) :
    AEStronglyMeasurable (fun a => ((w a / ctReg (√c / 2) √c a : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) ∧ ∃ C, ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
        ‖((w a / ctReg (√c / 2) √c a : ℝ) : ℂ)‖ ≤ C := by
  have hs := Real.sqrt_pos.2 h.pos
  obtain ⟨C, hC⟩ := exists_le_ctReg h
  constructor
  · have hm : Measurable (ctReg (√c / 2) √c) := by unfold ctReg; fun_prop
    refine (Complex.measurable_ofReal.comp (h.meas.div hm)).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha => ?_)
    simp [indicator_of_mem ha]
  · refine ⟨C, (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha => ?_)⟩
    have hp := ctReg_pos' (half_pos hs) (half_lt_self hs) ha
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hC a ha

/-- Integrability of a one-loop factor against the weight `w`. -/
def OneInt (w : ℝ → ℝ) (g : ℝ → ℂ) : Prop := IntegrableOn (fun a => (w a : ℂ) * g a) (Ioi 0)

/-- Integrability of a two-loop factor against the weights `w`, `v`. -/
def TwoInt (w v : ℝ → ℝ) (g : ℝ → ℝ → ℂ) : Prop :=
  IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * g p.1 p.2) (Ioi 0 ×ˢ Ioi 0)

private theorem oneInt_of {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) {g : ℝ → ℂ}
    (hg : CtOneInt (√c / 2) √c g) : OneInt w g := by
  have hs := Real.sqrt_pos.2 h.pos
  obtain ⟨hm, C, hC⟩ := ratio h
  refine (Integrable.bdd_mul hg hm hC).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha => ?_))
  have hp : (ctReg (√c / 2) √c a : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (ctReg_pos' (half_pos hs) (half_lt_self hs) ha).ne'
  push_cast
  field_simp

private theorem twoInt_of {c : ℝ} {w v : ℝ → ℝ} (h : PhotonWeight c w) (h' : PhotonWeight c v)
    {g : ℝ → ℝ → ℂ} (hg : CtTwoInt (√c / 2) √c g) : TwoInt w v g := by
  have hs := Real.sqrt_pos.2 h.pos
  obtain ⟨hm, C, hC⟩ := ratio h
  obtain ⟨hm', C', hC'⟩ := ratio h'
  have e : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  unfold CtTwoInt at hg
  unfold TwoInt
  rw [IntegrableOn, e] at hg ⊢
  have h1 := Integrable.bdd_mul hg hm.comp_fst (Measure.quasiMeasurePreserving_fst.ae hC)
  have h2 := Integrable.bdd_mul h1 hm'.comp_snd (Measure.quasiMeasurePreserving_snd.ae hC')
  refine h2.congr ?_
  rw [← e]
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2 (.of_forall fun p hp => ?_)
  have hp1 : (ctReg (√c / 2) √c p.1 : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (ctReg_pos' (half_pos hs) (half_lt_self hs) hp.1).ne'
  have hp2 : (ctReg (√c / 2) √c p.2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (ctReg_pos' (half_pos hs) (half_lt_self hs) hp.2).ne'
  push_cast
  field_simp

/-- **The one-loop factors are integrable against every photon weight.** -/
theorem integrable_one {c : ℝ} {w : ℝ → ℝ} (h : PhotonWeight c w) :
    ∀ g ∈ [ctF₁ 4, ctS₁ 4, ctF₁' 4, ctS₁' 4, ctV0One 4, ctV1One 4, ctV2One 4], OneInt w g :=
  have hs := Real.sqrt_pos.2 h.pos
  fun g hg => oneInt_of h (ctOneInt_factors (half_pos hs) (half_lt_self hs) g hg)

/-- **The two-loop factors are integrable against every two photon weights.** -/
theorem integrable_two {c : ℝ} (hc : c ≤ 1) {w v : ℝ → ℝ} (h : PhotonWeight c w)
    (h' : PhotonWeight c v) : ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4], TwoInt w v g := by
  have hs := Real.sqrt_pos.2 h.pos
  have h1 : √c ≤ 1 := Real.sqrt_le_one.2 hc
  have a1 := half_pos hs
  have a2 := half_lt_self hs
  let P₀ : Params :=
    { e := 1, δ₁ := 0, δ₂ := 0, δm := 0, δ₃ := 0, m := 1, mγ := 0, Λ := 0, ε := 0, M₁ := 0,
      M₂ := 0, c₁ := 0, c₂ := 0 }
  have hF := (ctSplitTotal_charge_eq (P₀ := P₀) (one_ne_zero) one_pos a1 a2
    (show √c / 2 < 2 * 1 by linarith)).1
  have hS := ctTwoInt_ctS₂ one_pos a1 a2
  have h0 := ctTwoInt_ctV0Two one_pos a1 a2
  have h1 := ctTwoInt_ctV1Two one_pos a1 a2
  simp only [P₀, div_one] at hF hS h0 h1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨twoInt_of h h' hF, twoInt_of h h' hS, twoInt_of h h' h0, twoInt_of h h' h1⟩

/-! ### Products over the octant -/

private theorem orth_split (i : Fin 3) : orth (Fin 3) =
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
  ext a
  simp only [QED.DimReg.DilVal.mem_orth, mem_preimage, mem_prod, mem_Ioi]
  exact Fin.forall_iff_succAbove i

private theorem orth_two :
    orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi 0) := by
  ext x; simp [QED.DimReg.DilVal.mem_orth, Fin.forall_fin_two]

/-- Integrable on the positive octant, with the integral `v`. -/
private def HasI (f : (Fin 3 → ℝ) → ℂ) (v : ℂ) : Prop :=
  IntegrableOn f (orth (Fin 3)) ∧ ∫ a in orth (Fin 3), f a = v

private theorem HasI.add {f g : (Fin 3 → ℝ) → ℂ} {v w : ℂ} (hf : HasI f v) (hg : HasI g w) :
    HasI (fun a => f a + g a) (v + w) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (congrArg₂ _ hf.2 hg.2)⟩

private theorem HasI.neg {f : (Fin 3 → ℝ) → ℂ} {v : ℂ} (hf : HasI f v) :
    HasI (fun a => -f a) (-v) :=
  ⟨hf.1.neg, (integral_neg _).trans (congrArg _ hf.2)⟩

private theorem split (i : Fin 3) {f : ℝ → ℂ} {g : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0 ×ˢ Ioi 0)) :
    HasI (fun a => f (a i) * g (a (i.succAbove 0), a (i.succAbove 1)))
      ((∫ a in Ioi 0, f a) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p) := by
  have m2 := (volume_preserving_finTwoArrow ℝ)
  have m3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i)
  have hg' : IntegrableOn (fun y : Fin 2 → ℝ => g (y 0, y 1)) (orth (Fin 2)) := by
    rw [orth_two]
    exact (m2.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hg
  have e2 : ∫ y in orth (Fin 2), g (y 0, y 1) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p := by
    rw [orth_two]
    exact m2.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g _
  have h : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 * g (p.2 0, p.2 1))
      (Ioi 0 ×ˢ orth (Fin 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hf hg'
  unfold HasI
  rw [orth_split i]
  refine ⟨(m3.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 h, ?_⟩
  refine (m3.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × (Fin 2 → ℝ) => f p.1 * g (p.2 0, p.2 1)) _).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← e2]
  exact integral_prod_mul f fun y : Fin 2 → ℝ => g (y 0, y 1)

variable {w : Fin 3 → ℝ → ℝ}

private noncomputable def reg (w : Fin 3 → ℝ → ℝ) (a : Fin 3 → ℝ) : ℂ :=
  w 0 (a 0) * w 1 (a 1) * w 2 (a 2)

private theorem right {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hg : OneInt (w 0) g)
    (hh : TwoInt (w 1) (w 2) h) :
    HasI (fun a => reg w a * (g (a 0) * h (a 1) (a 2))) (oneW (w 0) g * twoW (w 1) (w 2) h) := by
  have e : ∀ a : Fin 3 → ℝ, reg w a * (g (a 0) * h (a 1) (a 2)) =
      (w 0 (a 0) * g (a 0)) * ((w 1 (a 1) * w 2 (a 2)) * h (a 1) (a 2)) :=
    fun a => by rw [reg]; ring
  simp only [e]
  exact split 0 hg hh

private theorem left {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hh : TwoInt (w 0) (w 1) h)
    (hg : OneInt (w 2) g) :
    HasI (fun a => reg w a * (h (a 0) (a 1) * g (a 2))) (twoW (w 0) (w 1) h * oneW (w 2) g) := by
  have e : ∀ a : Fin 3 → ℝ, reg w a * (h (a 0) (a 1) * g (a 2)) =
      (w 2 (a 2) * g (a 2)) * ((w 0 (a 0) * w 1 (a 1)) * h (a 0) (a 1)) :=
    fun a => by rw [reg]; ring
  simp only [e, mul_comm (twoW (w 0) (w 1) h)]
  exact split 2 hg hh

private theorem pair {u v : ℝ → ℝ} {g h : ℝ → ℂ} (hg : OneInt u g) (hh : OneInt v h) :
    TwoInt u v (fun x y => g x * h y) ∧ twoW u v (fun x y => g x * h y) = oneW u g * oneW v h := by
  have e : ∀ p : ℝ × ℝ, ((u p.1 : ℂ) * v p.2) * (g p.1 * h p.2) =
      (u p.1 * g p.1) * (v p.2 * h p.2) := fun p => by ring
  simp only [TwoInt, twoW, e]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ⟨Integrable.mul_prod hg hh,
    integral_prod_mul (fun x => (u x : ℂ) * g x) fun x => (v x : ℂ) * h x⟩

private theorem three {f g h : ℝ → ℂ} (hf : OneInt (w 0) f) (hg : OneInt (w 1) g)
    (hh : OneInt (w 2) h) : HasI (fun a => reg w a * (f (a 0) * g (a 1) * h (a 2)))
      (oneW (w 0) f * oneW (w 1) g * oneW (w 2) h) := by
  have := left (pair hf hg).1 hh
  rwa [(pair hf hg).2] at this

/-- The polynomial of the counterterm density in the integrals of its factors, for the weights `u`,
`v`, `w` of the three photons. -/
noncomputable def densW (u v w : ℝ → ℝ) : ℂ :=
  -(oneW u (ctS₁ 4) * twoW v w (ctV1Two 4)) - oneW u (ctF₁ 4) * twoW v w (ctV0Two 4) -
    twoW u v (ctF₂ 4) * oneW w (ctV0One 4) - twoW u v (ctS₂ 4) * oneW w (ctV1One 4) +
    oneW u (ctS₁ 4) * oneW v (ctS₁' 4) * oneW w (ctV1One 4) +
    oneW u (ctS₁ 4) * oneW v (ctS₁ 4) * oneW w (ctV2One 4) +
    oneW u (ctF₁ 4) * oneW v (ctS₁ 4) * oneW w (ctV1One 4) +
    (oneW u (ctF₁ 4) * oneW v (ctF₁ 4) + oneW u (ctS₁ 4) * oneW v (ctF₁' 4)) * oneW w (ctV0One 4)

/-- **The integral of the counterterm density against three photon weights.** -/
theorem integral_ctDens_weights {c : ℝ} (hc : c ≤ 1) (hw : ∀ i, PhotonWeight c (w i)) :
    ∫ a in orth (Fin 3), (photonRegulator Finset.univ w a : ℂ) * ctDens 4 a =
      densW (w 0) (w 1) (w 2) := by
  have a0 := integrable_one (hw 0)
  have a1 := integrable_one (hw 1)
  have a2 := integrable_one (hw 2)
  have b := integrable_two hc (hw 0) (hw 1)
  have d := integrable_two hc (hw 1) (hw 2)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at a0 a1 a2 b d
  obtain ⟨f, s, -⟩ := a0
  obtain ⟨g, t, g', t', -⟩ := a1
  obtain ⟨-, -, -, -, v0, v1, v2⟩ := a2
  have h := (((((((((right s d.2.2.2).neg.add (right f d.2.2.1).neg).add (left b.1 v0).neg).add
    (left b.2.1 v1).neg).add (three s t' v1)).add (three s t v2)).add (three f t v1)).add
      (three f g v0)).add (three s g' v0)).2
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [photonRegulator, Fin.prod_univ_three, ctDens, reg]
    push_cast
    ring
  · rw [densW]
    ring

/-- **The right side of the formula of the counterterm graphs**: one of the three photons has the
weight `metricWeight X`, the others the plain weight. -/
theorem sum_integral_ctDens {X : Params} (h : Physical X) :
    ∑ i : Fin 3, ∫ a in orth (Fin 3), (photonRegulator Finset.univ
        (Function.update (fun _ => plainWeight X) i (metricWeight X)) a : ℂ) * ctDens 4 a =
      densW (metricWeight X) (plainWeight X) (plainWeight X) +
        densW (plainWeight X) (metricWeight X) (plainWeight X) +
        densW (plainWeight X) (plainWeight X) (metricWeight X) := by
  obtain ⟨c, hc, -⟩ := exists_rate_gt h
  have hr : PhotonWeight c (plainWeight X) := photonWeight_plain h hc
  have hW := photonWeight_metric h hc
  have hi : ∀ i j, PhotonWeight c
      (Function.update (fun _ : Fin 3 => plainWeight X) i (metricWeight X) j) := by
    intro i j
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rwa [Function.update_of_ne hj]
  rw [Finset.sum_congr rfl fun i _ => integral_ctDens_weights hc.2.1 (hi i), Fin.sum_univ_three]
  simp

end QED.FourLoop.SetThree

end
