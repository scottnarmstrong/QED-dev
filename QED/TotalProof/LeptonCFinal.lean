/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonCValue
public import QED.TotalProof.LeptonCShare

import QED.Algebra.FormFactorProjector
import QED.ChainProof.SetCRegDispLim
import QED.LeptonProof.HMAssemblyAux

/-!
# Set (c) with heavy leptons

**`isOrderSevenPauliShareLimit_setC`**: the diagrams of set (c), with the vacuum-polarization share
of the level-one counterterms, contribute `a1SixSetC + ∑ ℓ, setCHeavy (m/m_ℓ)` to the sixth-order
coefficient with `n` heavy leptons.

At fixed regulators the vertex is a combination of electron vertices, each with a pair of regulator
fermions of masses `M_g` and `X`, so the electron's fixed link gives the fixed link with the value
`aC` (`fixedLinkShare_setC`). The regulator limit of `aC` is `regLimitPV_aC`.
-/

@[expose] public section

open Filter Topology
open scoped Real
open QED.WickModel (Params IsOnePI)
open QED.ThreeLoop (IsSetC a1SixSetC)
open QED.GradedProof.RPi4 (regP heavyH)
open QED.TotalProof.LeptonLink (regFlavors FixedLinkShare)
open QED.ChainProof.SetCPauli

namespace QED.TotalProof.LeptonC

variable {n : ℕ}

/-- A combination of form-factor pairs, each within `δ` of its value. -/
theorem formFactor_comb {J : Type} (S : Finset J) (w : J → ℝ) {e m : ℝ} (he : e ≠ 0) (hm : m ≠ 0)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 < Minkowski.dot (p' - p) (p' - p)) {V : J → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {v : J → ℝ} {δ η : ℝ} (hη : (∑ j ∈ S, |w j|) * δ < η)
    (h : ∀ j ∈ S, (∃ F, QED.OneLoop.IsFormFactorPair e m p' p (V j) F) ∧
      ∀ F, QED.OneLoop.IsFormFactorPair e m p' p (V j) F →
        ‖64 * (π : ℂ) ^ 6 * F.2 / (e : ℂ) ^ 6 - ((v j : ℝ) : ℂ)‖ < δ) :
    (∃ F, QED.OneLoop.IsFormFactorPair e m p' p (∑ j ∈ S, (w j : ℂ) • V j) F) ∧
      ∀ F, QED.OneLoop.IsFormFactorPair e m p' p (∑ j ∈ S, (w j : ℂ) • V j) F →
        ‖64 * (π : ℂ) ^ 6 * F.2 / (e : ℂ) ^ 6 - ((∑ j ∈ S, w j * v j : ℝ) : ℂ)‖ < η := by
  have h1 := fun j hj => (h j hj).1
  choose! F hF using h1
  have hsum := QED.Lepton.Proof.HM.isFormFactorPair_sum S fun j hj =>
    QED.Lepton.Proof.HM.isFormFactorPair_smul (w j : ℂ) (hF j hj)
  refine ⟨⟨_, hsum⟩, fun F' hF' => ?_⟩
  have e1 := (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair he hm hp' hp hq hF').trans
    (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair he hm hp' hp hq hsum).symm
  have e2 : 64 * (π : ℂ) ^ 6 * F'.2 / (e : ℂ) ^ 6 - ((∑ j ∈ S, w j * v j : ℝ) : ℂ) =
      ∑ j ∈ S, (w j : ℂ) * (64 * (π : ℂ) ^ 6 * (F j).2 / (e : ℂ) ^ 6 - ((v j : ℝ) : ℂ)) := by
    rw [e1, Prod.snd_sum, Finset.mul_sum, Finset.sum_div, Complex.ofReal_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ((w j : ℂ) • F j).2 = (w j : ℂ) * (F j).2 from rfl, Complex.ofReal_mul]
    ring
  rw [e2]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)).trans_lt
    ((Finset.sum_mul _ _ _).symm.trans_lt hη)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((h j hj).2 _ (hF j hj)).le (abs_nonneg _)

/-- **The fixed link of set (c) with `n` heavy leptons.** -/
theorem fixedLinkShare_setC {P₀ : Params} {mH : Fin n → ℝ} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    FixedLinkShare (fun C g => IsOnePI C ∧ IsSetC C g)
      (fun D s => D.withLevel 1 (fun _ => s) (D.d₃ 1)) P₀ mH (aC P₀ mH) := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hc hc' MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hcH hcH' hmγ hΛ hmΛ hm2 D hD t
    ht η hη
  have hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂ :=
    ⟨hm, hmH, hM₁, hM₂, hc, hc', hMH₁, hMH₂, hcH, hcH'⟩
  set Φ := regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ with hΦ
  have hval : aC P₀ mH mγ Λ M₁ M₂ MH₁ MH₂ = ∑ g ∈ others n, wt Φ P₀.m g *
      setCPauliValue P₀ (bC P₀) mγ Λ (Φ.mass g) (auxX Φ) := by
    obtain ⟨e1, e2⟩ := eq_pvc hm hM₁ hM₂ hc hc'
    obtain rfl : cH₁ = fun ℓ => pvc₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) := funext fun ℓ =>
      (eq_pvc (hm.trans (hmH ℓ)) (hMH₁ ℓ) (hMH₂ ℓ) (hcH ℓ) (hcH' ℓ)).1
    obtain rfl : cH₂ = fun ℓ => pvc₂ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) := funext fun ℓ =>
      (eq_pvc (hm.trans (hmH ℓ)) (hMH₁ ℓ) (hMH₂ ℓ) (hcH ℓ) (hcH' ℓ)).2
    subst e1 e2
    rfl
  have hex : ∀ g ∈ others n, ∃ x : RegCt × (ℝ × ℝ × ℝ), BlockCt P₀ Φ mγ Λ g x.1 x.2 := by
    intro g hg
    obtain ⟨E, s, h⟩ := QED.ChainProof.SetCRegDisp.exists_setCAdm he (hB.lt_mass mγ Λ hg)
      (hB.lt_X mγ Λ) (BlockAdm.pv₁ mγ Λ g) (hB.pv₂ mγ Λ g) hmγ hmΛ hm2
    exact ⟨(E, s), h⟩
  have : Nonempty RegCt := ⟨⟨0, 0, 0, 0⟩⟩
  choose! x hx using hex
  set E : Fl n → RegCt := fun g => (x g).1
  set s : Fl n → ℝ × ℝ × ℝ := fun g => (x g).2
  have hE : ∀ g ∈ others n, BlockCt P₀ Φ mγ Λ g (E g) (s g) := hx
  obtain rfl := share_eq he hB hD hE hmγ hΛ ht
  set W : ℝ := ∑ g ∈ others n, |wt Φ P₀.m g| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ : 0 < η / (W + 1) := by positivity
  have hWδ : W * (η / (W + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hlink := fun g (hg : g ∈ others n) => setCFixedLink_electron he hm (Φ.mass g) (auxX Φ)
    (bc₁ Φ P₀.m g) (bc₂ Φ P₀.m g) mγ Λ (hE g hg).1 (hE g hg).2.1 (hE g hg).2.2.1
    (hE g hg).2.2.2.1 hmγ hΛ hmΛ hm2 (E g) (hE g hg).2.2.2.2.2.2.2.2.1 (s g)
    (hE g hg).2.2.2.2.2.2.2.2.2 _ hδ
  choose! q hq hfix using hlink
  obtain ⟨q₀, hq₀, hle⟩ : ∃ q₀ > 0, ∀ g ∈ others n, q₀ ≤ q g := by
    rcases (others n).eq_empty_or_nonempty with h | hS
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i, hi, hmin⟩ := (others n).exists_min_image q hS
      exact ⟨q i, hq i hi, hmin⟩
  refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq0 hqq => ?_⟩
  have hblock := fun g hg => hfix g hg p' p hp' hp hp0' hp0 hq0 (hqq.trans_le (hle g hg))
  have hVex := fun g hg => (hblock g hg).1
  choose! V hV using hVex
  have hlim : Graded.IsFamilyVertexLimit (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) Φ
      (D.withLevel 1 (fun _ => sumShare P₀ Φ s) (D.d₃ 1)) (fun C g => IsOnePI C ∧ IsSetC C g) 7
      p' p (∑ g ∈ others n, (wt Φ P₀.m g : ℂ) • V g) := by
    intro μ i j
    have h := tendsto_finsetSum (others n) fun g hg =>
      (hV g hg μ i j).const_mul (wt Φ P₀.m g : ℂ)
    refine (h.congr' ?_).trans_eq (congrArg 𝓝 ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [familyVertex_blocks he hB hD hE hε p' p μ, Matrix.sum_apply]
      rfl
    · rw [Finset.sum_apply, Matrix.sum_apply]
      rfl
  refine ⟨⟨_, hlim⟩, fun V' hV' => ?_⟩
  obtain rfl : V' = ∑ g ∈ others n, (wt Φ P₀.m g : ℂ) • V g := by
    funext μ
    ext i j
    exact tendsto_nhds_unique (hV' μ i j) (hlim μ i j)
  rw [hval]
  exact formFactor_comb (others n) (wt Φ P₀.m) he hm.ne' hp' hp hq0 hWδ fun g hg =>
    (hblock g hg).2 (V g) (hV g hg)

/-- **Set (c) with `n` heavy leptons.** The diagrams with one one-loop bubble in a photon line of
the fourth-order vertex contribute `a1SixSetC + ∑ ℓ, setCHeavy (m/m_ℓ)`. -/
theorem isOrderSevenPauliShareLimit_setC {P₀ : Params} {mH : Fin n → ℝ} (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    IsOrderSevenPauliShareLimit P₀ mH (fun C g => IsOnePI C ∧ IsSetC C g)
      (fun D s => D.withLevel 1 (fun _ => s) (D.d₃ 1))
      (a1SixSetC + ∑ ℓ, setCHeavy (P₀.m / mH ℓ)) :=
  LeptonLink.pauliShare_limit_of_links _ _ _ P₀ mH (fixedLinkShare_setC he hm hmH)
    (regLimitPV_aC he hm hmH) he hm hmH

end QED.TotalProof.LeptonC

end
