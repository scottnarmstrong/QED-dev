/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.BreitZero
public import QED.GradedProof.Lande.LszLow
public import QED.GradedProof.Lande.FixedPauli

/-!
# The magnetic moments of orders `e`, `e³` and `e⁵` at fixed regulators

For the flavours of an electron and `n` heavy leptons at fixed regulators, and every choice of
counterterms renormalized through order `e⁴`:

* `moment_one`: the order-`1` moment is `e / (2m)`;
* `moment_three`: the order-`3` moment is `e B₀ / (2m)`, with `B₀ = pauliB0` the one-loop `F₂(0)`;
* `exists_moment_five`: the order-`5` moment is `e a / (2m)`, with `a` the `q² → 0⁺` limit of the
  form factor `F₂` of the order-`5` LSZ amplitude.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded
open QED.OneLoop QED.OneLoop.VertexLimit

namespace QED.GradedProof.Lande

open QED.GradedProof.X2

/-- The regulators of the electron and of the heavy leptons are admissible. -/
structure Admissible {n : ℕ} (P : Params) (H : Fin n → Lepton.HeavyLepton) : Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  hmγ : 0 < P.mγ
  hmΛ : P.mγ < P.Λ
  hm2 : P.mγ < 2 * P.m
  hM₁ : P.m < P.M₁
  hM₂ : P.m < P.M₂
  pv₁ : 1 + P.c₁ + P.c₂ = 0
  pv₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0
  hH : ∀ ℓ, P.m < (H ℓ).m
  hH₁ : ∀ ℓ, (H ℓ).m < (H ℓ).M₁
  hH₂ : ∀ ℓ, (H ℓ).m < (H ℓ).M₂
  pvH₁ : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0
  pvH₂ : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton}
  {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

section

variable (hA : Admissible P H)
include hA

theorem Admissible.hΛ : 0 < P.Λ := hA.hmγ.trans hA.hmΛ

theorem Admissible.hmass : ∀ g, P.m ≤ (Lepton.leptonFlavors P H).mass g :=
  RPi4.le_leptonFlavors_mass P H hA.hM₁ hA.hM₂ hA.hH hA.hH₁ hA.hH₂

theorem Admissible.t9 (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2) :
    ∀ ε > 0, X1C.T9Hyps { P with ε := ε } (Lepton.leptonFlavors P H) D leptonRep P.m :=
  fun _ hε => X1C.T9Hyps.of_x1 P _ D leptonRep P.m hA.hm hA.hmass hA.hmγ hA.hΛ RPi4.leptonRep_idem
    (RPi4.leptonFlavors_blockPV₁ P H hA.pv₁ hA.pvH₁)
    (RPi4.leptonFlavors_blockPV₂ P H hA.pv₂ hA.pvH₂) hD hε

omit hA in
/-- Near `q = 0` the Breit pairs stay in every neighbourhood of the rest pair. -/
theorem eventually_breit {p : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Prop} {m : ℝ}
    (h : ∀ᶠ x in 𝓝 (breitIn m 0, breitIn m 0), p x) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), p (breitOut m q, breitIn m q) := by
  have hx : Tendsto (fun q => (breitOut m q, breitIn m q)) (𝓝 0)
      (𝓝 (breitIn m 0, breitIn m 0)) := by
    have h := ((continuous_breitOut (m := m)).prodMk (continuous_breitIn (m := m))).tendsto 0
    rwa [breitOut_zero] at h
  exact (hx.eventually h).filter_mono nhdsWithin_le_nhds

omit hA in
/-- For `0 < q` small, `q² < q₀`. -/
theorem eventually_sq_lt {q₀ : ℝ} (hq₀ : 0 < q₀) : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ^ 2 < q₀ := by
  have h : Tendsto (fun q : ℝ => q ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  exact (h.eventually (gt_mem_nhds hq₀)).filter_mono nhdsWithin_le_nhds

/-- **The order-`1` moment is the Dirac moment `e / (2m)`.** -/
theorem moment_one (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2) :
    IsLSZResponseMomentPart P (Lepton.leptonFlavors P H) D 1 (P.e * 1 / (2 * P.m)) := by
  refine isLSZResponseMomentPart_of_tendsto (Φ := Lepton.leptonFlavors P H) (e := P.e) (b := 1)
    hA.hm (G := fun _ => (1, 0))
    (M := fun q s' s μ => Dirac.bar (Dirac.spinor P.m (breitOut P.m q) s') ⬝ᵥ
      (tree P μ *ᵥ Dirac.spinor P.m (breitIn P.m q) s))
    (Eventually.of_forall fun q => isLSZAmplitudePart_one P _ D (hA.t9 hD) _ _)
    (Eventually.of_forall fun q s' s μ => ?_) (by simp)
  exact (dotProduct_tree_mulVec P.e _ _ μ).trans (by simp; exact Or.inl rfl)

/-- The one-loop vertex limit has the form factors `(A + e² d₁, B)`. -/
theorem pair_vertexOne {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -P.m ^ 2)
    (hp : Minkowski.dot p p = -P.m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0)
    {V₁ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV₁ : ∀ μ, Tendsto (fun ε => vertexPart { P with ε := ε } (Lepton.leptonFlavors P H) D
      (Sum.inl 0) 1 p' p μ) (𝓝[>] 0) (𝓝 (V₁ μ))) :
    IsFormFactorPair P.e P.m p' p V₁
      ((formFactorA P.e P.m P.mγ P.Λ p' p : ℂ) + (P.e ^ 2 * D.d₁ (Sum.inl 0) 0 : ℝ),
        (formFactorB P.e P.m P.mγ P.Λ p' p : ℂ)) := by
  have h := isFormFactorPair_add_gamma (isFormFactorPair_vertexOneLoop hA.hm hA.hmγ hA.hΛ hp' hp
    hp0' hp0 (e := P.e)) (P.e ^ 2 * D.d₁ (Sum.inl 0) 0)
  have e : V₁ = fun μ => vertexOneLoop P.e P.m P.mγ P.Λ hA.hm hA.hmγ hA.hΛ p' p hp' hp hp0' hp0 μ +
      ((P.e ^ 2 * D.d₁ (Sum.inl 0) 0 * P.e : ℝ) : ℂ) • Dirac.gamma μ := funext fun μ =>
    tendsto_nhds_unique (hV₁ μ) (tendsto_vertexPart_one P H D hA.hm hA.hmγ hA.hΛ hp' hp hp0' hp0 μ)
  rw [e]
  exact h

/-- The one-loop Pauli form factor tends to `B₀` as `q² → 0⁺`. -/
theorem exists_formFactorB_near {η : ℝ} (hη : 0 < η) :
    ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P.m ^ 2 →
      Minkowski.dot p p = -P.m ^ 2 → 0 < Minkowski.dot (p' - p) (p' - p) →
      Minkowski.dot (p' - p) (p' - p) < q₀ →
      ‖(formFactorB P.e P.m P.mγ P.Λ p' p : ℂ) - (pauliB0 P.e P.m P.mγ P.Λ : ℝ)‖ < η := by
  have he2 : 0 < P.e ^ 2 / (8 * Real.pi ^ 2) := by
    have := hA.he
    positivity
  obtain ⟨δ, hδ, h⟩ := exists_abs_integral_pauliIntegrand_sub_lt hA.hm hA.hmγ hA.hΛ
    (η := η / (P.e ^ 2 / (8 * Real.pi ^ 2))) (by positivity)
  refine ⟨δ, hδ, fun p' p hp' hp hs hsδ => ?_⟩
  rw [formFactorB_eq hp' hp, pauliB0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_pos he2]
  calc _ < P.e ^ 2 / (8 * Real.pi ^ 2) * (η / (P.e ^ 2 / (8 * Real.pi ^ 2))) :=
        mul_lt_mul_of_pos_left (h _ hs hsδ) he2
    _ = η := mul_div_cancel₀ η he2.ne'

/-- **The order-`3` moment is `e B₀ / (2m)`.** -/
theorem moment_three (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2) :
    IsLSZResponseMomentPart P (Lepton.leptonFlavors P H) D 3
      (P.e * pauliB0 P.e P.m P.mγ P.Λ / (2 * P.m)) := by
  set Φ := Lepton.leptonFlavors P H with hΦ
  have hm := hA.hm
  have hPV₁ := RPi4.leptonFlavors_blockPV₁ P H hA.pv₁ hA.pvH₁
  have hPV₂ := RPi4.leptonFlavors_blockPV₂ P H hA.pv₂ hA.pvH₂
  have hr := dot_breitIn (m := P.m) 0
  have hr0 := breitIn_zero_pos hm 0
  obtain ⟨V, hV, hVc⟩ := X1D.exists_vertexPart_one_offShell P Φ D Φ.openLine hm hA.hmγ hA.hΛ
    hr hr hr0 hr0
  have h0 : ∀ (s' s : Fin 2) (μ : Fin 4),
      Dirac.bar (Dirac.spinor P.m (breitIn P.m 0) s') ⬝ᵥ
        (V (breitIn P.m 0, breitIn P.m 0) μ *ᵥ Dirac.spinor P.m (breitIn P.m 0) s) = 0 := by
    intro s' s μ
    have hu := Dirac.slash_mulVec_spinor P.m _ hr s
    have hw := Dirac.bar_vecMul_slash P.m _ _ (Dirac.slash_mulVec_spinor P.m _ hr s')
    have hc : Continuous fun A : Matrix (Fin 4) (Fin 4) ℂ =>
        Dirac.bar (Dirac.spinor P.m (breitIn P.m 0) s') ⬝ᵥ
          (A *ᵥ Dirac.spinor P.m (breitIn P.m 0) s) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact tendsto_nhds_unique ((hc.tendsto _).comp (hV.self_of_nhds μ))
      (((hD.2 1 le_rfl (by norm_num)).1 Φ.openLine rfl).2 _ hr hr0 μ _ _ hu hw)
  refine isLSZResponseMomentPart_of_pauli (Φ := Φ) hA.he hm
    (M := fun q => lszThree P Φ D leptonRep P.m (V (breitOut P.m q, breitIn P.m q))
      (breitOut P.m q) (breitIn P.m q)) ?_ ?_ fun η hη => ?_
  · filter_upwards [eventually_breit hV] with q hq
    exact isLSZAmplitudePart_three P Φ D leptonRep P.m hm hA.hmass hA.hmγ hA.hΛ
      RPi4.leptonRep_idem hPV₁ hPV₂ rfl hD (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) (by rw [dot_breit_sub]; positivity) hq
  · have t1 := tendsto_sandwich_breit hm hVc 0 0 0
    have t2 := tendsto_finsetSum Finset.univ fun ν _ =>
      (tendsto_legLim_breit P Φ D leptonRep P.m hm hA.hmass hA.hmγ hA.hΛ RPi4.leptonRep_idem
        hPV₁ hPV₂ hD (d := 1) (by norm_num) P.m ν 0).mul
      (tendsto_sandwich_breit hm (V := fun _ ν => tree P ν) continuousAt_const 0 0 ν)
    have t := (t1.add t2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [h0, one_ne_zero, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero] at t
    exact t
  · obtain ⟨q₀, hq₀, hB⟩ := exists_formFactorB_near hA hη
    filter_upwards [eventually_breit hV, eventually_sq_lt hq₀, self_mem_nhdsWithin]
      with q hq hqs (hq0 : 0 < q)
    have hs := dot_breit_sub (m := P.m) q
    have hs0 : 0 < Minkowski.dot (breitOut P.m q - breitIn P.m q)
        (breitOut P.m q - breitIn P.m q) := by rw [hs]; positivity
    have hG := pair_vertexOne hA (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) hq
    set s := Minkowski.dot (breitOut P.m q - breitIn P.m q) (breitOut P.m q - breitIn P.m q)
      with hsdef
    set c : ℂ := dprop P.mγ P.Λ s * polOne P Φ D s * (s : ℂ) with hcdef
    set A : ℂ := (formFactorA P.e P.m P.mγ P.Λ (breitOut P.m q) (breitIn P.m q) : ℂ) +
      (P.e ^ 2 * D.d₁ (Sum.inl 0) 0 : ℝ) with hAdef
    have key := isSpinFormFactorPair_iff_shift (e := P.e) (κ := 0) (c := c)
      (M := lszThree P Φ D leptonRep P.m (V (breitOut P.m q, breitIn P.m q)) (breitOut P.m q)
        (breitIn P.m q)) hm (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) (fun s' s μ => by
        rw [zero_mul, add_zero]
        exact lszThree_eq P Φ D leptonRep P.m (dot_breitOut q) (dot_breitIn q) _ s' s μ) hG
      (A + c, (formFactorB P.e P.m P.mγ P.Λ (breitOut P.m q) (breitIn P.m q) : ℂ))
    refine ⟨_, key.2 ?_, hB _ _ (dot_breitOut q) (dot_breitIn q) hs0 (hs.trans_lt hqs)⟩
    simpa using hG

/-- **`F₂` of the order-`5` LSZ amplitude has a real limit as `q² → 0⁺`** at fixed regulators. -/
theorem exists_pauli_five (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2) :
    ∃ a : ℝ, ∀ η > 0, ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P.m ^ 2 →
      Minkowski.dot p p = -P.m ^ 2 → 0 < p' 0 → 0 < p 0 →
      0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
      ∀ M, IsLSZAmplitudePart P (Lepton.leptonFlavors P H) D 5 p' p M →
        ∃ F : ℂ × ℂ, IsSpinFormFactorPair P.e P.m p' p M F ∧ ‖F.2 - a‖ < η := by
  set Φ := Lepton.leptonFlavors P H with hΦ
  have hm := hA.hm
  have hmγ := hA.hmγ
  have hΛ := hA.hΛ
  have hPV₁ := RPi4.leptonFlavors_blockPV₁ P H hA.pv₁ hA.pvH₁
  have hPV₂ := RPi4.leptonFlavors_blockPV₂ P H hA.pv₂ hA.pvH₂
  have hs₁ := RPi4.leptonFlavors_sum_coeff P H hA.pv₁ hA.pvH₁
  have hs₂ := RPi4.leptonFlavors_sum_coeff_mass P H hA.pv₂ hA.pvH₂
  obtain ⟨a, ha⟩ := exists_real_pauli_limit (hmParams P D)
    ⟨hm, hmγ, hA.hmΛ, hA.hm2, hA.hM₁, hA.hM₂, hA.pv₁, hA.pv₂⟩ hA.he
    (Lepton.Proof.HM.auxOK_of hm hA.hH hA.hH₁ hA.hH₂ hA.pvH₁ hA.pvH₂)
    (Lepton.Proof.HM.auxGt_of hm hA.hH hA.hH₁ hA.hH₂)
  refine ⟨a, fun η hη => ?_⟩
  set B : ℝ := |pauliB0 P.e P.m P.mγ P.Λ| + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨q₁, hq₁, hF⟩ := ha (η / 2) (by positivity)
  obtain ⟨q₂, hq₂, hGb⟩ := exists_formFactorB_near hA one_pos
  obtain ⟨δκ, hδκ, hκ⟩ := exists_kappa_small P Φ D hm hA.hmass hmγ hΛ (t := η / (2 * B))
    (by positivity)
  obtain ⟨Pol₂, hPol₂⟩ := exists_piTwoLim_eq P Φ D leptonRep P.m hm hA.hmass hmγ hΛ
    RPi4.leptonRep_idem hPV₁ hPV₂ hD
  refine ⟨min q₁ (min q₂ δκ), lt_min hq₁ (lt_min hq₂ hδκ),
    fun p' p hp' hp hp0' hp0 hs0 hsq M hM => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := by simpa only [lt_min_iff] using hsq
  obtain ⟨W₁, hW₁, -⟩ := X1D.exists_vertexPart_one_offShell P Φ D Φ.openLine hm hmγ hΛ hp hp'
    hp0 hp0'
  obtain ⟨W₂, hW₂, -⟩ := X1D.exists_vertexPart_two_offShell P Φ D Φ.openLine P.m hm hA.hmass hmγ
    hΛ hs₁ hs₂ hp hp' hp0 hp0' hs0.le
  have hV₁ := hW₁.self_of_nhds
  have hV₂ := hW₂.self_of_nhds
  set V₁ := W₁ (p', p)
  set V₂ := W₂ (p', p)
  have hM0 := isLSZAmplitudePart_five_of_dysonFive P Φ D leptonRep P.m hm hA.hmass hmγ hΛ
    RPi4.leptonRep_idem hPV₁ hPV₂ rfl hD hp' hp hp0' hp0 hs0.le
    (X1C.peelV_dysonFive P Φ D leptonRep P.m hm hA.hmass hmγ hΛ RPi4.leptonRep_idem hPV₁ hPV₂
      hD) (V₁ := V₁) (V₂ := V₂) hV₁ hV₂
  obtain rfl := X1.eq_of_isLSZAmplitudePart hm.ne' hp' hp hM hM0
  have hG := pair_vertexOne hA hp' hp hp0' hp0 hV₁
  obtain ⟨FH, hFH, hFHb⟩ := hF p' p hp' hp hp0' hp0 hs0 hs1 _
    (isVertexOrderFiveLimit_of_tendsto P H D hV₂)
  set s := Minkowski.dot (p' - p) (p' - p) with hs
  set κ : ℂ := dprop P.mγ P.Λ s * polOne P Φ D s * (s : ℂ) with hκdef
  set c : ℂ := ((P.e ^ 4 * D.d₁ (Sum.inl 0) 1 : ℝ) : ℂ) +
    (dprop P.mγ P.Λ s * Pol₂ s * (s : ℂ) + κ ^ 2) with hcdef
  set G : ℂ × ℂ := ((formFactorA P.e P.m P.mγ P.Λ p' p : ℂ) + (P.e ^ 2 * D.d₁ (Sum.inl 0) 0 : ℝ),
    (formFactorB P.e P.m P.mγ P.Λ p' p : ℂ)) with hGdef
  have hdec : ∀ s' s₀ μ, lszFive P Φ D leptonRep P.m V₁ V₂ p' p s' s₀ μ =
      Dirac.bar (Dirac.spinor P.m p' s') ⬝ᵥ
          ((fun μ => V₂ μ - ((P.e ^ 4 * D.d₁ (Sum.inl 0) 1 * P.e : ℝ) : ℂ) • Dirac.gamma μ) μ
            *ᵥ Dirac.spinor P.m p s₀) +
        (P.e : ℂ) * c * (Dirac.bar (Dirac.spinor P.m p' s') ⬝ᵥ
          (Dirac.gamma μ *ᵥ Dirac.spinor P.m p s₀)) +
        κ * (Dirac.bar (Dirac.spinor P.m p' s') ⬝ᵥ (V₁ μ *ᵥ Dirac.spinor P.m p s₀)) := by
    intro s' s₀ μ
    rw [lszFive_eq P Φ D leptonRep P.m hp' hp (piOneLim_eq P Φ D (p' - p))
      (fun μ ρ => hPol₂ (p' - p) (by nlinarith [pow_pos hm 2]) μ ρ) hG s' s₀ μ]
    have e2 : Φ.mass Φ.openLine = P.m := rfl
    rw [e2, ← hs]
    simp only [sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [hcdef, hκdef]
    push_cast
    ring
  refine ⟨(FH.1 + c + κ * G.1, FH.2 + κ * G.2),
    (isSpinFormFactorPair_iff_shift hm hp' hp hp0' hp0 hdec hG _).2 ?_, ?_⟩
  · have e : (FH.1 + c + κ * G.1 - c - κ * G.1, FH.2 + κ * G.2 - κ * G.2) = FH :=
      Prod.ext (by ring) (by ring)
    rw [e]
    exact hFH
  · have hG2 : ‖G.2‖ < B := by
      have h : ‖G.2 - ((pauliB0 P.e P.m P.mγ P.Λ : ℝ) : ℂ)‖ < 1 := hGb p' p hp' hp hs0 hs2
      have h2 := norm_sub_norm_le G.2 ((pauliB0 P.e P.m P.mγ P.Λ : ℝ) : ℂ)
      have h3 : ‖((pauliB0 P.e P.m P.mγ P.Λ : ℝ) : ℂ)‖ = |pauliB0 P.e P.m P.mγ P.Λ| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hk := hκ s (by rw [abs_of_pos hs0]; exact hs3)
    have hkG : ‖κ * G.2‖ ≤ η / 2 := by
      rw [norm_mul]
      calc ‖κ‖ * ‖G.2‖ ≤ η / (2 * B) * B := by gcongr
        _ = η / 2 := by field_simp
    calc ‖FH.2 + κ * G.2 - a‖ = ‖(FH.2 - a) + κ * G.2‖ := by ring_nf
      _ ≤ ‖FH.2 - a‖ + ‖κ * G.2‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hFHb hkG
      _ = η := add_halves η

/-- **The order-`5` moment is `e a / (2m)`** if `a` is the limit of `F₂` of `exists_pauli_five`. -/
theorem moment_five (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2)
    {a : ℝ} (ha : ∀ η > 0, ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P.m ^ 2 →
      Minkowski.dot p p = -P.m ^ 2 → 0 < p' 0 → 0 < p 0 →
      0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
      ∀ M, IsLSZAmplitudePart P (Lepton.leptonFlavors P H) D 5 p' p M →
        ∃ F : ℂ × ℂ, IsSpinFormFactorPair P.e P.m p' p M F ∧ ‖F.2 - a‖ < η) :
    IsLSZResponseMomentPart P (Lepton.leptonFlavors P H) D 5 (P.e * a / (2 * P.m)) := by
  set Φ := Lepton.leptonFlavors P H with hΦ
  have hm := hA.hm
  have hPV₁ := RPi4.leptonFlavors_blockPV₁ P H hA.pv₁ hA.pvH₁
  have hPV₂ := RPi4.leptonFlavors_blockPV₂ P H hA.pv₂ hA.pvH₂
  have hr := dot_breitIn (m := P.m) 0
  have hr0 := breitIn_zero_pos hm 0
  obtain ⟨V₁, hV₁, hV₁c⟩ := X1D.exists_vertexPart_one_offShell P Φ D Φ.openLine hm hA.hmγ hA.hΛ
    hr hr hr0 hr0
  obtain ⟨V₂, hV₂, hV₂c, hV₂0⟩ := X1D.exists_vertexPart_two_offShell_self P Φ D leptonRep P.m hm
    hA.hmass hA.hmγ hA.hΛ RPi4.leptonRep_idem hPV₁ hPV₂ rfl hD _ hr hr0
  have hM : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsLSZAmplitudePart P Φ D 5 (breitOut P.m q) (breitIn P.m q)
      (lszFive P Φ D leptonRep P.m (V₁ (breitOut P.m q, breitIn P.m q))
        (V₂ (breitOut P.m q, breitIn P.m q)) (breitOut P.m q) (breitIn P.m q)) := by
    filter_upwards [eventually_breit hV₁, eventually_breit hV₂] with q h1 h2
    exact isLSZAmplitudePart_five_of_dysonFive P Φ D leptonRep P.m hm hA.hmass hA.hmγ hA.hΛ
      RPi4.leptonRep_idem hPV₁ hPV₂ rfl hD (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) (by rw [dot_breit_sub]; positivity)
      (X1C.peelV_dysonFive P Φ D leptonRep P.m hm hA.hmass hA.hmγ hA.hΛ RPi4.leptonRep_idem hPV₁
        hPV₂ hD) h1 h2
  refine isLSZResponseMomentPart_of_pauli (Φ := Φ) hA.he hm hM ?_ fun η hη => ?_
  · exact (tendsto_lszFive_breit P Φ D leptonRep P.m hm hA.hmass hA.hmγ hA.hΛ
      RPi4.leptonRep_idem hPV₁ hPV₂ hD hV₁c hV₂c (fun s' s μ => hV₂0 μ _ _
        (Dirac.slash_mulVec_spinor P.m _ hr s)
        (Dirac.bar_vecMul_slash P.m _ _ (Dirac.slash_mulVec_spinor P.m _ hr s'))) 0 0 0).mono_left
      nhdsWithin_le_nhds
  · obtain ⟨q₀, hq₀, h⟩ := ha η hη
    filter_upwards [hM, eventually_sq_lt hq₀, self_mem_nhdsWithin] with q hMq hqs (hq0 : 0 < q)
    have hs := dot_breit_sub (m := P.m) q
    exact h _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q) (breitIn_zero_pos hm q)
      (by rw [hs]; positivity) (by rw [hs]; exact hqs) _ hMq

end

end QED.GradedProof.Lande

end
