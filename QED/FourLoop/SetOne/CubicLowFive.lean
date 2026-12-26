/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKCov.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKCov
public import QED.FourLoop.SetOne.CubicLowFactor

/-!
# Symmetry leaves one tadpole at any positive mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex MeasureTheory Set Filter Topology Matrix
open QED.WickModel (Params)
open QED.Dirac (gamma slash reflSpin reflect reflectMatrix vecAct vecAct_smul)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.Bridge (electronNumerator)
open QED.GradedProof.SE2Real (sharp sharp_smul)
section Cov

variable {R : Params} {t x : ℝ} (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ)
  (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1)
include hm hγ hγΛ ht hx

/-- **A doubly pinched value is a covariant, `♯`-fixed piece.** -/
theorem pieceGood_kkQPos {i : Fin 12} {d d' : Fin 4} (hd : d ≠ d') (hok : QOk i d d') :
    PieceGood R.m fun p' p μ => Matrix.of fun a b => kkQ i R p p' t d d' μ a b x := by
  have hK := card_erase_erase_le d d' hd
  have hdisj : Disjoint (kSet .one .one ((Finset.univ.erase d).erase d')) {8, 9} := by
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    simp only [kSet, kSlotS, Finset.union_empty, Finset.mem_image] at hq
    obtain ⟨j, -, rfl⟩ := hq
    revert hq'
    revert j
    decide
  refine pieceGood_kkTPos hm hγ hγΛ ht hx le_rfl hok.1 (fun p p' μ ℓ => Matrix.of fun a b =>
      kNi i R p p' .one .one ((Finset.univ.erase d).erase d') μ ℓ a b *
        elemSq (repBClass i) (repBSlot i) p p' ℓ)
    (fun p p' μ a b => (isLoopPolyMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul
      (isLoopPoly_elemSq _ _ p p'))
    (fun p p' μ a b => (refinedBoundMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul
      (refinedBound_elemSq _ _ p p') hdisj) (fun L S T h p p' μ ℓ => ?_)
    (fun p p' μ ℓ => ?_)
  · simp only [of_mul_scalar]
    rw [elemSq_map h, Matrix.mul_smul, Matrix.smul_mul, kNum_map _ _ _ _ p p' _ _ _ μ h ℓ,
      vecAct_smul]
  · simp only [of_mul_scalar]
    rw [sharp_smul, elemSq, Complex.conj_ofReal, sharp_kNum]

/-- **`X(p₀)` commutes with a spatial reflection.** -/
theorem kkQX_commutePos {K : Fin 4 → ℝ} (hK0 : K 0 = 0) (hKK : Minkowski.dot K K ≠ 0)
    (p' : Fin 4 → ℝ) :
    reflSpin K * kkQX R (restMomentum R.m) p' t x =
      kkQX R (restMomentum R.m) p' t x * reflSpin K := by
  obtain ⟨h, hL0, hLt⟩ := spatial_refl hK0 hKK
  replace hL0 := hL0 R.m
  have hpq := isPairQ_curve' hm half_mem_Ioo_neg_one (by norm_num)
  set p₁ := curveMomentum R.m (1 / 2)
  set p₀ := restMomentum R.m
  obtain ⟨hp₁, hp₀, hp₁0, hp₀0, hq⟩ := hpq
  have hG := (pieceGood_kkQPos hm hγ hγΛ ht hx (i := 4) (by decide : (1 : Fin 4) ≠ 3)
    (by decide +kernel)).1 _ _ _ h p₁ p₀ ⟨hp₁, hp₀, hp₁0, hp₀0, hq⟩ (by rw [hLt]; exact hp₁0)
    (by rw [hLt]; exact hp₀0)
  have hLp₁ : Minkowski.dot (reflectMatrix K *ᵥ p₁) (reflectMatrix K *ᵥ p₁) = -R.m ^ 2 := by
    rw [h.dot_mulVec, hp₁]
  have hLq : 0 ≤ Minkowski.dot (reflectMatrix K *ᵥ p₁ - p₀) (reflectMatrix K *ᵥ p₁ - p₀) := by
    rw [show reflectMatrix K *ᵥ p₁ - p₀ = reflectMatrix K *ᵥ (p₁ - p₀) by
      rw [Matrix.mulVec_sub, hL0], h.dot_mulVec]
    exact hq.le
  have hc : ∀ μ, reflSpin K * (gamma μ * kkQX R p₀ (reflectMatrix K *ᵥ p₁) t x) *
      (((Minkowski.dot K K : ℝ) : ℂ)⁻¹ • reflSpin K) =
        vecAct (reflectMatrix K) (fun ν => gamma ν * kkQX R p₀ p₁ t x) μ := fun μ => by
    have e := hG μ
    beta_reduce at e
    rw [hL0] at e
    have e₁ : (Matrix.of fun a b => kkQ 4 R p₀ (reflectMatrix K *ᵥ p₁) t 1 3 μ a b x) =
        gamma μ * kkQX R p₀ (reflectMatrix K *ᵥ p₁) t x := by
      ext a b
      exact kkQ_four_eqPos hm hγ hγΛ hp₀ hLp₁ hLq ht hx μ a b
    have e₂ : (fun ν => Matrix.of fun a b => kkQ 4 R p₀ p₁ t 1 3 ν a b x) =
        fun ν => gamma ν * kkQX R p₀ p₁ t x := funext fun ν => by
      ext a b
      exact kkQ_four_eqPos hm hγ hγΛ hp₀ hp₁ hq.le ht hx ν a b
    rw [e₁, e₂] at e
    exact e
  have hX := eq_of_cov_gamma_mul h hc
  rw [kkQX_indep R p₀ (reflectMatrix K *ᵥ p₁) p₁] at hX
  rw [kkQX_indep R p₀ p' p₁]
  exact commute_of_conj h hX

/-- **`Y(p₀)` commutes with a spatial reflection.** -/
theorem kkQY_commutePos {K : Fin 4 → ℝ} (hK0 : K 0 = 0) (hKK : Minkowski.dot K K ≠ 0)
    (p : Fin 4 → ℝ) :
    reflSpin K * kkQY R p (restMomentum R.m) t x =
      kkQY R p (restMomentum R.m) t x * reflSpin K := by
  obtain ⟨h, hL0, hLt⟩ := spatial_refl hK0 hKK
  replace hL0 := hL0 R.m
  have hpq := SetCRegDisp.isPairQ_swap (isPairQ_curve' hm half_mem_Ioo_neg_one (by norm_num))
  set p₁ := curveMomentum R.m (1 / 2)
  set p₀ := restMomentum R.m
  obtain ⟨hp₀, hp₁, hp₀0, hp₁0, hq⟩ := hpq
  have hG := (pieceGood_kkQPos hm hγ hγΛ ht hx (i := 9) (by decide : (2 : Fin 4) ≠ 0)
    (by decide +kernel)).1 _ _ _ h p₀ p₁ ⟨hp₀, hp₁, hp₀0, hp₁0, hq⟩ (by rw [hLt]; exact hp₀0)
    (by rw [hLt]; exact hp₁0)
  have hLp₁ : Minkowski.dot (reflectMatrix K *ᵥ p₁) (reflectMatrix K *ᵥ p₁) = -R.m ^ 2 := by
    rw [h.dot_mulVec, hp₁]
  have hLq : 0 ≤ Minkowski.dot (p₀ - reflectMatrix K *ᵥ p₁) (p₀ - reflectMatrix K *ᵥ p₁) := by
    rw [show p₀ - reflectMatrix K *ᵥ p₁ = reflectMatrix K *ᵥ (p₀ - p₁) by
      rw [Matrix.mulVec_sub, hL0], h.dot_mulVec]
    exact hq.le
  have hc : ∀ μ, reflSpin K * (kkQY R (reflectMatrix K *ᵥ p₁) p₀ t x * gamma μ) *
      (((Minkowski.dot K K : ℝ) : ℂ)⁻¹ • reflSpin K) =
        vecAct (reflectMatrix K) (fun ν => kkQY R p₁ p₀ t x * gamma ν) μ := fun μ => by
    have e := hG μ
    beta_reduce at e
    rw [hL0] at e
    have e₁ : (Matrix.of fun a b => kkQ 9 R (reflectMatrix K *ᵥ p₁) p₀ t 2 0 μ a b x) =
        kkQY R (reflectMatrix K *ᵥ p₁) p₀ t x * gamma μ := by
      ext a b
      exact kkQ_nine_eqPos hm hγ hγΛ hLp₁ hp₀ hLq ht hx μ a b
    have e₂ : (fun ν => Matrix.of fun a b => kkQ 9 R p₁ p₀ t 2 0 ν a b x) =
        fun ν => kkQY R p₁ p₀ t x * gamma ν := funext fun ν => by
      ext a b
      exact kkQ_nine_eqPos hm hγ hγΛ hp₁ hp₀ hq.le ht hx ν a b
    rw [e₁, e₂] at e
    exact e
  have hY := eq_of_cov_mul_gamma h hc
  rw [kkQY_indep R (reflectMatrix K *ᵥ p₁) p₁ p₀] at hY
  rw [kkQY_indep R p p₁ p₀]
  exact commute_of_conj h hY

/-- **`X(p₀) A(p₀) = c A(p₀)`.** -/
theorem kkQX_restPos (p' : Fin 4 → ℝ) : ∃ c : ℂ,
    kkQX R (restMomentum R.m) p' t x * electronNumerator R.m (restMomentum R.m) =
      c • electronNumerator R.m (restMomentum R.m) :=
  ⟨_, (mul_rest_of_commute R.m (kkQX_commutePos hm hγ hγΛ ht hx rfl dot_e₁ p')
    (kkQX_commutePos hm hγ hγΛ ht hx rfl dot_e₂ p')
    (kkQX_commutePos hm hγ hγΛ ht hx rfl dot_e₃ p')).1⟩

/-- **`A(p₀) Y(p₀) = c A(p₀)`.** -/
theorem kkQY_restPos (p : Fin 4 → ℝ) : ∃ c : ℂ,
    electronNumerator R.m (restMomentum R.m) * kkQY R p (restMomentum R.m) t x =
      c • electronNumerator R.m (restMomentum R.m) :=
  ⟨_, (mul_rest_of_commute R.m (kkQY_commutePos hm hγ hγΛ ht hx rfl dot_e₁ p)
    (kkQY_commutePos hm hγ hγΛ ht hx rfl dot_e₂ p)
    (kkQY_commutePos hm hγ hγΛ ht hx rfl dot_e₃ p)).2⟩

/-- **`A(p') Y(p') = c A(p')`** at an admissible outgoing momentum `p'` against `p₀`: the
reflection in `p₀ - p'` exchanges the two. -/
theorem kkQY_curvePos {p' : Fin 4 → ℝ} (hpq : IsPairQ R.m p' (restMomentum R.m)) : ∃ c : ℂ,
    electronNumerator R.m p' * kkQY R (restMomentum R.m) p' t x = c • electronNumerator R.m p' := by
  set p₀ := restMomentum R.m
  obtain ⟨hp', hp₀, hp'0, hp₀0, hq⟩ := hpq
  set K := p₀ - p'
  have hKK : Minkowski.dot K K ≠ 0 := by
    rw [show K = -(p' - p₀) from (neg_sub _ _).symm, dot_neg_neg']
    exact hq.ne'
  have h := QED.TwoLoop.ReflCovariance.isSpinLift_reflect hKK
  set S := reflSpin K
  set T := ((Minkowski.dot K K : ℝ) : ℂ)⁻¹ • reflSpin K
  have hL0 : reflectMatrix K *ᵥ p₀ = p' := by
    rw [QED.Dirac.reflectMatrix_mulVec]
    exact QED.GradedProof.SE2.reflect_sub_self (hp₀.trans hp'.symm) hKK
  have hL' : reflectMatrix K *ᵥ p' = p₀ := by
    rw [← hL0, QED.Dirac.reflectMatrix_mulVec, QED.Dirac.reflectMatrix_mulVec,
      QED.Dirac.reflect_reflect hKK]
  have hpq' : IsPairQ R.m p₀ p' := SetCRegDisp.isPairQ_swap ⟨hp', hp₀, hp'0, hp₀0, hq⟩
  have hG := (pieceGood_kkQPos hm hγ hγΛ ht hx (i := 9) (by decide : (2 : Fin 4) ≠ 0)
    (by decide +kernel)).1 _ _ _ h p₀ p' hpq' (by rw [hL0]; exact hp'0)
    (by rw [hL']; exact hp₀0)
  have hc : ∀ μ, S * (kkQY R p₀ p' t x * gamma μ) * T =
      vecAct (reflectMatrix K) (fun ν => kkQY R p' p₀ t x * gamma ν) μ := fun μ => by
    have e := hG μ
    beta_reduce at e
    rw [hL0, hL'] at e
    have e₁ : (Matrix.of fun a b => kkQ 9 R p₀ p' t 2 0 μ a b x) =
        kkQY R p₀ p' t x * gamma μ := by
      ext a b
      exact kkQ_nine_eqPos hm hγ hγΛ hp₀ hp' hq.le ht hx μ a b
    have e₂ : (fun ν => Matrix.of fun a b => kkQ 9 R p' p₀ t 2 0 ν a b x) =
        fun ν => kkQY R p' p₀ t x * gamma ν := funext fun ν => by
      ext a b
      exact kkQ_nine_eqPos hm hγ hγΛ hp' hp₀ hpq'.2.2.2.2.le ht hx ν a b
    rw [e₁, e₂] at e
    exact e
  have hY := eq_of_cov_mul_gamma h hc
  obtain ⟨c, hc₀⟩ := kkQY_restPos hm hγ hγΛ ht hx p'
  refine ⟨c, ?_⟩
  have hA : S * electronNumerator R.m p₀ * T = electronNumerator R.m p' := by
    rw [← h.mul_electronNumerator_mul R.m p', hL']
  have hswap : ∀ Z : Matrix (Fin 4) (Fin 4) ℂ, T * Z * S = S * Z * T := fun Z => by
    simp only [T, Matrix.smul_mul, Matrix.mul_smul]
    rfl
  have hY' : kkQY R p₀ p' t x = S * kkQY R p' p₀ t x * T := by
    rw [← hswap, ← hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one', Matrix.one_mul,
      Matrix.mul_assoc, h.mul_eq_one', Matrix.mul_one]
  rw [hY', ← hA, ← h.mul_mul_mul, hc₀]
  simp only [T, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  rfl

/-! ### Zero Pauli-weighted sums along the curve -/

/-- **`Q(4, 1, 3)` has zero Pauli-weighted sum along the curve.** -/
theorem kkPW_kkQ_fourPos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hu0 : u ≠ 0) :
    kkPW R.m (fun j => kkQ 4 R (restMomentum R.m) (curveMomentum R.m u) t 1 3 j.1 j.2.1 j.2.2 x)
      u = 0 := by
  have hpq := isPairQ_curve' hm hu hu0
  obtain ⟨hp', hp, -, -, hq⟩ := hpq
  obtain ⟨c, hc⟩ := kkQX_restPos hm hγ hγΛ ht hx (curveMomentum R.m u)
  have e : ∀ μ a b, kkQ 4 R (restMomentum R.m) (curveMomentum R.m u) t 1 3 μ a b x =
      (gamma μ * kkQX R (restMomentum R.m) (curveMomentum R.m u) t x) a b := fun μ a b =>
    kkQ_four_eqPos hm hγ hγΛ hp hp' hq.le ht hx μ a b
  simp only [kkPW, e]
  rw [pauliSum_split R.m _ _
    (fun μ => gamma μ * kkQX R (restMomentum R.m) (curveMomentum R.m u) t x)]
  simp only [pauliSum_mul_right _ hc]
  rw [← Finset.mul_sum, ← pauliSum_split (V := fun μ => gamma μ),
    pauliSum_gamma hm.ne' hp' hp hq, mul_zero]

/-- **`Q(9, 2, 0)` has zero Pauli-weighted sum along the curve.** -/
theorem kkPW_kkQ_ninePos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hu0 : u ≠ 0) :
    kkPW R.m (fun j => kkQ 9 R (restMomentum R.m) (curveMomentum R.m u) t 2 0 j.1 j.2.1 j.2.2 x)
      u = 0 := by
  have hpq := isPairQ_curve' hm hu hu0
  obtain ⟨c, hc⟩ := kkQY_curvePos hm hγ hγΛ ht hx hpq
  obtain ⟨hp', hp, -, -, hq⟩ := hpq
  have e : ∀ μ a b, kkQ 9 R (restMomentum R.m) (curveMomentum R.m u) t 2 0 μ a b x =
      (kkQY R (restMomentum R.m) (curveMomentum R.m u) t x * gamma μ) a b := fun μ a b =>
    kkQ_nine_eqPos hm hγ hγΛ hp hp' hq.le ht hx μ a b
  simp only [kkPW, e]
  rw [pauliSum_split R.m _ _
    (fun μ => kkQY R (restMomentum R.m) (curveMomentum R.m u) t x * gamma μ)]
  simp only [pauliSum_mul_left _ hc]
  rw [← Finset.mul_sum, ← pauliSum_split (V := fun μ => gamma μ),
    pauliSum_gamma hm.ne' hp' hp hq, mul_zero]

end Cov
theorem kkQS_eq_kkQ5Pos {R : Params} {t : ℝ} (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ)
    (ht : 0 < t) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hu0 : u ≠ 0) :
    kkQS R t u = kkQ5 R t u := by
  have h4 := kkPW_kkQ_fourPos hm hγ hγΛ ht half_mem_Ioo hu hu0
  have h9 := kkPW_kkQ_ninePos hm hγ hγΛ ht half_mem_Ioo hu hu0
  simp only [kkQS, kkQ5, kkPW, mul_add, Finset.sum_add_distrib] at h4 h9 ⊢
  rw [h4, h9, add_zero, add_zero]

/-- **The sum of the twelve longitudinal Pauli limits is the Pauli limit of `kCst · Q(5, 1, 0)`**
for every spectral mass `T > 0`. -/
theorem tendsto_kkQ_fivePos (P₀ : Params) (hm : 0 < P₀.m) {mγ Λ T : ℝ} (hmγ : 0 < mγ)
    (hΛ : mγ < Λ) (hT : 0 < T) :
    Tendsto (evenQuot fun u => kCst { P₀ with mγ := mγ, Λ := Λ } *
        kkQ5 { P₀ with mγ := mγ, Λ := Λ } (√(P₀.m ^ 2 * T) / 2) u) (𝓝[≠] 0)
      (𝓝 (kkSumP P₀ mγ Λ T)) := by
  refine (tendsto_kkQSPos P₀ hm hmγ hΛ hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with u (hu0 : u ≠ 0) hu
  have ht : 0 < √(P₀.m ^ 2 * T) / 2 := by positivity
  simp only [evenQuot]
  rw [kkQS_eq_kkQ5Pos (R := { P₀ with mγ := mγ, Λ := Λ }) hm hmγ hΛ.le ht hu hu0,
    kkQS_eq_kkQ5Pos (R := { P₀ with mγ := mγ, Λ := Λ }) hm hmγ hΛ.le ht (neg_mem_Ioo_one' hu)
      (neg_ne_zero.2 hu0)]

end QED.ChainPilot.Cubic.Long
end
