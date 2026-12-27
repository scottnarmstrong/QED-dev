/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRedEval
public import QED.TotalProof.LblPhoton

/-!
# The Euclidean integrand as a function of the five invariants

Given `TraceForm`, the integrand of the Euclidean form at the momenta `(k₁, -k₂)` is a function
`redFun` of the invariants `pairInv (k₁, k₂)`. The sums over the indices are exchanged with the
integral over the Feynman triangle; the loop is continuous on the closed triangle.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace QED.TotalProof.Lbl

/-! ### Continuity of the loop in the Feynman parameters -/

section Loop

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_loopWord (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    {S : X → Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hS : Continuous S) :
    Continuous fun x => loopWord H (S x) := by
  have h (i : Fin 5) : Continuous fun x => S x i := (continuous_apply i).comp hS
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  unfold loopWord
  fun_prop

private theorem continuous_loopNum₂ (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    {S : X → Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hS : Continuous S) :
    Continuous fun x => loopNum₂ H (S x) := by
  unfold loopNum₂
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun ν _ => continuous_loopWord H ?_
  exact (hS.update i continuous_const).update j continuous_const

private theorem continuous_loopNum₄ (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    {S : X → Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hS : Continuous S) :
    Continuous fun x => loopNum₄ H (S x) := by
  unfold loopNum₄
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun l _ => ?_
  split_ifs
  · refine continuous_finsetSum _ fun ν _ => continuous_finsetSum _ fun τ _ =>
      continuous_loopWord H ?_
    exact (((hS.update i continuous_const).update j continuous_const).update h
      continuous_const).update l continuous_const
  · exact continuous_const

end Loop

private theorem sqE_nonneg (k : Fin 4 → ℝ) : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem one_le_loopDen (k₁ k₃ : Fin 4 → ℝ) {p : ℝ × ℝ} (hp : p ∈ redTri) :
    1 ≤ loopDen k₁ k₃ p.1 p.2 := one_le_denA_of_mem (sqE_nonneg _) (sqE_nonneg _) (sqE_nonneg _) hp

private theorem continuous_loopNumerator (k₁ k₃ : Fin 4 → ℝ) (q : Fin 3) :
    Continuous fun p : ℝ × ℝ => loopNumerator k₁ k₃ p.1 p.2 q := by
  unfold loopNumerator numE slashE castE
  refine continuous_const.sub (continuous_finsetSum _ fun μ _ => ?_)
  refine Continuous.smul (Complex.continuous_ofReal.comp ?_) continuous_const
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

private theorem continuousOn_loopTerm (σ : Fin 6) (j : Fin 4) (k₁ k₃ : Fin 4 → ℝ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ContinuousOn (fun p : ℝ × ℝ => loopTerm σ j k₁ k₃ p.1 p.2 a u ρ) redTri := by
  have hS : Continuous fun (p : ℝ × ℝ) (i : Fin 5) =>
      loopNumerator k₁ k₃ p.1 p.2 (loopLine σ j i) :=
    continuous_pi fun i => continuous_loopNumerator k₁ k₃ _
  have hD : Continuous fun p : ℝ × ℝ => (loopDen k₁ k₃ p.1 p.2 : ℂ) := by
    unfold loopDen denA
    fun_prop
  have hne (p : ℝ × ℝ) (hp : p ∈ redTri) : (loopDen k₁ k₃ p.1 p.2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (zero_lt_one.trans_le (one_le_loopDen k₁ k₃ hp)).ne'
  have hw : Continuous fun p : ℝ × ℝ => (loopWeight σ j p.1 p.2 : ℂ) := by
    unfold loopWeight
    refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun q _ => ?_)
    refine Continuous.div_const (Continuous.pow ?_ _) _
    fin_cases q
    · exact (continuous_const.sub continuous_fst).sub continuous_snd
    · exact continuous_fst
    · exact continuous_snd
  unfold loopTerm loopNum₀
  refine hw.continuousOn.mul (((ContinuousOn.div ?_ ?_ ?_).add (ContinuousOn.div ?_ ?_ ?_)).add
    (ContinuousOn.div ?_ ?_ ?_))
  · exact (continuous_const.mul (continuous_loopWord _ hS)).continuousOn
  · exact (hD.pow 3).continuousOn
  · exact fun p hp => pow_ne_zero 3 (hne p hp)
  · exact (continuous_loopNum₂ _ hS).continuousOn
  · exact (continuous_const.mul (hD.pow 2)).continuousOn
  · exact fun p hp => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne p hp))
  · exact (continuous_loopNum₄ _ hS).continuousOn
  · exact (continuous_const.mul hD).continuousOn
  · exact fun p hp => mul_ne_zero (by norm_num) (hne p hp)

private theorem continuousOn_list_sum {X ι : Type*} [TopologicalSpace X] {S : Set X}
    {f : ι → X → ℂ} (hf : ∀ i, ContinuousOn (f i) S) :
    ∀ l : List ι, ContinuousOn (fun x => (l.map fun i => f i x).sum) S
  | [] => by simpa using! continuousOn_const
  | i :: l => by
    simp only [List.map_cons, List.sum_cons]
    exact (hf i).add (continuousOn_list_sum hf l)

/-- The loop is continuous on the closed Feynman triangle. -/
theorem continuousOn_loopParam (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ContinuousOn (fun p : ℝ × ℝ => loopParam k₁ k₃ p.1 p.2 a u ρ) redTri := by
  unfold loopParam
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul ?_
  exact continuousOn_list_sum (fun j => continuousOn_loopTerm σ j k₁ k₃ a u ρ) _

/-- The contraction as an integral over the Feynman triangle. -/
theorem euclidContraction_eq (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) :
    euclidContraction m k₁ k₃ = ∫ p in redTri, ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      electronLine m k₁ k₃ a u ρ * loopParam k₁ k₃ p.1 p.2 a u ρ := by
  have hi (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Integrable (fun p : ℝ × ℝ =>
      electronLine m k₁ k₃ a u ρ * loopParam k₁ k₃ p.1 p.2 a u ρ) (volume.restrict redTri) :=
    ((continuousOn_loopParam k₁ k₃ a u ρ).integrableOn_compact isCompact_redTri).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun u _ =>
    integrable_finsetSum _ fun ρ _ => hi a u ρ, euclidContraction]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun ρ _ => hi a u ρ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun ρ _ => hi a u ρ]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [integral_const_mul, loopTensor, integral_redTri (f := fun p : ℝ × ℝ =>
    loopParam k₁ k₃ p.1 p.2 a u ρ) (continuousOn_loopParam k₁ k₃ a u ρ)]

/-! ### The function of the invariants -/

/-- The powers of the axis components, as a function of the invariants. -/
noncomputable def invPow (m : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) (i j : ℕ) : ℂ :=
  (I * m * c.2.2.2.1) ^ i * (-(I * m * c.2.2.2.2)) ^ j

/-- The square of the third photon momentum. -/
def invThird (c : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := c.1 + 2 * c.2.2.1 + c.2.1

/-- The product of the two electron denominators. -/
noncomputable def invEl (m : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ((c.1 : ℂ) + 2 * I * m * c.2.2.2.1) * ((c.2.1 : ℂ) - 2 * I * m * c.2.2.2.2)

/-- The contracted integrand divided by `-m`, at fixed Feynman parameters `p`. -/
noncomputable def invInt (m : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℂ :=
  startSum (invPow m c) (fun k => (startPoint c.1 c.2.1 (-c.2.2.1) m p.1 p.2 k : ℂ))
    (denA (invThird c) c.1 c.2.1 p.1 p.2 : ℂ) / invEl m c

/-- The three regulated photon propagators. -/
noncomputable def invPhoton (μ Λ : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  photonE μ Λ c.1 * photonE μ Λ (invThird c) * photonE μ Λ c.2.1

/-- The Euclidean integrand with the photon function `G` as a function of the invariants. -/
noncomputable def redWith (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  G c.1 (invThird c) c.2.1 * (-(m : ℂ) * ∫ p in redTri, invInt m c p).re

/-- The Euclidean integrand as a function of the invariants. -/
noncomputable def redFun (m μ Λ : ℝ) (c : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  invPhoton μ Λ c * (-(m : ℂ) * ∫ p in redTri, invInt m c p).re

theorem euclidWith_eq (hT : TraceForm) (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ)
    (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : euclidWith G m (k.1, -k.2) = redWith G m (pairInv k) := by
  have e1 : sqE (-k.2) = sqE k.2 := by simp [sqE]
  have e2 : ∑ μ, k.1 μ * (-k.2) μ = -∑ μ, k.1 μ * k.2 μ := by simp
  have e3 : sqE (-k.2 - k.1) = invThird (pairInv k) := by
    simp only [sqE, invThird, pairInv, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply,
      Pi.neg_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : electronDen m k.1 * electronDen m (-k.2) = invEl m (pairInv k) := by
    rw [electronDen, electronDen, e1]
    simp only [invEl, pairInv, sqE, Pi.neg_apply]
    push_cast
    ring
  have e5 : axisPow m k.1 (-k.2) = invPow m (pairInv k) := by
    funext i j
    simp only [axisPow, invPow, pairInv, Pi.neg_apply]
    push_cast
    ring
  have h (p : ℝ × ℝ) : ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      electronLine m k.1 (-k.2) a u ρ * loopParam k.1 (-k.2) p.1 p.2 a u ρ =
        -(m : ℂ) * invInt m (pairInv k) p := by
    rw [hT, e1, e2, e4, e5, loopDen, e1, e3, mul_div_assoc]
    rfl
  rw [euclidWith, euclidContraction_eq, e1, e3, redWith]
  simp only [h]
  rw [integral_const_mul]
  rfl

theorem euclidIntegrand_eq (hT : TraceForm) (m μ Λ : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    euclidIntegrand m μ Λ (k.1, -k.2) = redFun m μ Λ (pairInv k) :=
  euclidWith_eq hT (fun s₀ s₁ s₂ => photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂) m k

/-! ### Measurability -/

private theorem continuous_invPow (m : ℝ) (i j : ℕ) :
    Continuous fun c : ℝ × ℝ × ℝ × ℝ × ℝ => invPow m c i j := by
  unfold invPow; fun_prop

private theorem continuous_startPoint (m : ℝ) (k : Fin 6) :
    Continuous fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      (startPoint u.1.1 u.1.2.1 (-u.1.2.2.1) m u.2.1 u.2.2 k : ℂ) := by
  refine Complex.continuous_ofReal.comp ?_
  fin_cases k <;> simp only [startPoint] <;> dsimp <;> fun_prop

private theorem continuous_invDen : Continuous fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
    denA (invThird u.1) u.1.1 u.1.2.1 u.2.1 u.2.2 := by
  unfold denA invThird; fun_prop

private theorem continuous_invEl (m : ℝ) : Continuous (invEl m) := by unfold invEl; fun_prop

private theorem continuous_invEval (m : ℝ) (p : QED.ChainProof.SetDModel.DomPoly) :
    Continuous fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => startEval (invPow m u.1)
      (fun k => (startPoint u.1.1 u.1.2.1 (-u.1.2.2.1) m u.2.1 u.2.2 k : ℂ)) p :=
  continuous_startEval (M := fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => invPow m u.1)
    (fun i j => (continuous_invPow m i j).comp continuous_fst) (continuous_startPoint m) p

private theorem measurable_invInt (m : ℝ) :
    Measurable fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => invInt m u.1 u.2 := by
  have hD : Measurable fun u : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      (denA (invThird u.1) u.1.1 u.1.2.1 u.2.1 u.2.2 : ℂ) :=
    (Complex.continuous_ofReal.comp continuous_invDen).measurable
  unfold invInt startSum
  exact ((((continuous_invEval m _).measurable.div (hD.pow_const 3)).add
    ((continuous_invEval m _).measurable.div (hD.pow_const 2))).add
      ((continuous_invEval m _).measurable.div hD)).div
        ((continuous_invEl m).measurable.comp measurable_fst)

theorem stronglyMeasurable_redWith {G : ℝ → ℝ → ℝ → ℝ}
    (hG : Measurable fun s : ℝ × ℝ × ℝ => G s.1 s.2.1 s.2.2) (m : ℝ) :
    StronglyMeasurable (redWith G m) := by
  have h1 : StronglyMeasurable fun c => ∫ p in redTri, invInt m c p :=
    (measurable_invInt m).stronglyMeasurable.integral_prod_right
  have h3 : Measurable fun c : ℝ × ℝ × ℝ × ℝ × ℝ => (c.1, invThird c, c.2.1) := by
    unfold invThird; fun_prop
  have h2 : Measurable fun c : ℝ × ℝ × ℝ × ℝ × ℝ => G c.1 (invThird c) c.2.1 := hG.comp h3
  exact (h2.mul (Complex.measurable_re.comp
    (measurable_const.mul h1.measurable))).stronglyMeasurable

theorem stronglyMeasurable_redFun (m μ Λ : ℝ) : StronglyMeasurable (redFun m μ Λ) :=
  stronglyMeasurable_redWith
    (G := fun s₀ s₁ s₂ => photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂)
    (by unfold photonE; fun_prop) m

/-- Joint continuity on a set where no denominator vanishes. -/
theorem continuousOn_invInt (m : ℝ) {X : Type*} [TopologicalSpace X] {S : Set X}
    {c : X → ℝ × ℝ × ℝ × ℝ × ℝ} {p : X → ℝ × ℝ} (hc : Continuous c) (hp : Continuous p)
    (hD : ∀ x ∈ S, denA (invThird (c x)) (c x).1 (c x).2.1 (p x).1 (p x).2 ≠ 0)
    (hE : ∀ x ∈ S, invEl m (c x) ≠ 0) : ContinuousOn (fun x => invInt m (c x) (p x)) S := by
  have hcp : Continuous fun x => (c x, p x) := hc.prodMk hp
  have h (q : QED.ChainProof.SetDModel.DomPoly) :=
    ((continuous_invEval m q).comp hcp).continuousOn (s := S)
  have hD' : ContinuousOn (fun x =>
      (denA (invThird (c x)) (c x).1 (c x).2.1 (p x).1 (p x).2 : ℂ)) S :=
    (Complex.continuous_ofReal.comp (continuous_invDen.comp hcp)).continuousOn
  have hn (x : X) (hx : x ∈ S) := ofReal_ne_zero.2 (hD x hx)
  unfold invInt startSum
  exact ((((h _).div (hD'.pow 3) fun x hx => pow_ne_zero 3 (hn x hx)).add
    ((h _).div (hD'.pow 2) fun x hx => pow_ne_zero 2 (hn x hx))).add
      ((h _).div hD' hn)).div ((continuous_invEl m).comp hc).continuousOn hE

end QED.TotalProof.Lbl

end
