/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.VertexOrderSevenPauliLimit
public import QED.FourLoop.PowerCounting.OriginProof
public import QED.GradedProof.Lande.FixedMoment
public import QED.GradedProof.Lande.VertexMoment
public import QED.GradedProof.Lande.VertexThrough

/-!
# The electron's `g` through three loops, from the renormalized 1PI vertex

`landeFactor_vertex_through_three_loops`: for the graded model of the electron without heavy
leptons, renormalized through order `e⁶`, the magnetic moment read off the 1PI vertex through order
`e⁷` gives
`g = 4 m μ / e → 2 (1 + e²/(8π²) + e⁴/(16π⁴) A₁⁽⁴⁾ + e⁶/(64π⁶) A₁⁽⁶⁾)`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop
open QED.OrderNine (Ct flavors Regulated)

namespace QED.GradedProof.Lande

open QED.OneLoop.VertexLimit QED.GradedProof.X2

variable {P : Params} {D : Ct}

/-- The form factors of the order-`e^(2j+1)` 1PI vertex at the Breit pair, by the projections. -/
noncomputable def breitPair (P : Params) (D : Ct) (j : ℕ) (q : ℝ) : ℂ × ℂ :=
  (formFactorProj₁ P.e P.m (breitOut P.m q) (breitIn P.m q) (breitVertex P D (2 * j + 1) q),
    formFactorProj₂ P.e P.m (breitOut P.m q) (breitIn P.m q) (breitVertex P D (2 * j + 1) q))

theorem eq_breitPair (hp : Regulated P) {j : ℕ} {q : ℝ} (hq : 0 < q) {G : ℂ × ℂ}
    (hG : IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
      (breitVertex P D (2 * j + 1) q) G) : G = breitPair P D j q :=
  eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' (dot_breitOut q) (dot_breitIn q)
    (by rw [dot_breit_sub]; positivity) hG

/-- A limit is within the distance of the terms. -/
theorem abs_limit_sub_le {x : ℝ → ℂ} {a A c t : ℝ} (hc : 0 < c)
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (a : ℂ)))
    (h : ∀ᶠ q in 𝓝[>] (0 : ℝ), ‖x q / (c : ℂ) - (A : ℂ)‖ < t) : |a - c * A| ≤ c * t := by
  have h1 : ‖(a : ℂ) / (c : ℂ) - (A : ℂ)‖ ≤ t :=
    le_of_tendsto ((hx.div_const _).sub_const _).norm (h.mono fun _ => le_of_lt)
  have e : (a : ℂ) / (c : ℂ) - (A : ℂ) = (((a - c * A) / c : ℝ) : ℂ) := by
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc, div_le_iff₀ hc] at h1
  linarith

/-- The tree: the order-`e` vertex is `e γ^μ`, with form factors `(1, 0)`. -/
theorem pair_breitVertex_one (hp : Regulated P) (hD : OrderNine.lower P D) (q : ℝ) :
    IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q) (breitVertex P D (2 * 0 + 1) q)
      (1, 0) := by
  have h : breitVertex P D (2 * 0 + 1) q = fun μ => (P.e : ℂ) • Dirac.gamma μ := by
    funext μ
    ext i j
    refine tendsto_nhds_unique
      (isFamilyVertexLimit_breitVertex hp hD (K := 2 * 0 + 1) (by norm_num) q μ i j) ?_
    refine tendsto_const_nhds.congr fun ε => ?_
    exact (X1F.vertexPart_zero_apply { P with ε := ε } (flavors P) D (Sum.inl 0) _ _ μ i j).symm
  intro μ u w _ _
  rw [h]
  simp [Matrix.smul_mulVec, dotProduct_smul]

/-- The bound on the distance of the one-loop coefficient from `e²/(8π²)`. -/
theorem exists_abs_pauliB0_sub_lt {e m : ℝ} (he : e ≠ 0) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → mγ < δ → R < Λ →
      |pauliB0 e m mγ Λ - e ^ 2 / (8 * Real.pi ^ 2)| < η := by
  have hc : 0 < e ^ 2 / (8 * Real.pi ^ 2) := by positivity
  obtain ⟨δ, hδ, R, h⟩ := exists_abs_integral_pauliIntegrand_zero_sub_one_lt hm
    (η := η / (e ^ 2 / (8 * Real.pi ^ 2))) (by positivity)
  refine ⟨δ, hδ, R, fun mγ Λ hmγ h1 h2 => ?_⟩
  rw [pauliB0, ← mul_sub_one, abs_mul, abs_of_pos hc]
  calc _ < e ^ 2 / (8 * Real.pi ^ 2) * (η / (e ^ 2 / (8 * Real.pi ^ 2))) :=
        mul_lt_mul_of_pos_left (h mγ Λ hmγ h1 h2) hc
    _ = η := mul_div_cancel₀ η hc.ne'

/-- **The electron's magnetic moment through three loops, from the renormalized 1PI vertex**
(response definition). The binders and the order of limits of (H₆). For every `η > 0` there is `R_M`
such that for all regulator fermions heavier than the electron and than `R_M` that satisfy the
Pauli–Villars conditions, there are `δ > 0` and `R` such that for `0 < m_γ < δ` and `Λ > R`:
counterterms renormalized through order `e⁶` exist, and for every choice of them the magnetic moment
`μ` of the 1PI vertex through three loops exists and `g = 4 m μ / e` is within `η` of
`2 (1 + e²/(8π²) + e⁴/(16π⁴) A₁⁽⁴⁾ + e⁶/(64π⁶) A₁⁽⁶⁾)`, that is, of
`2 (1 + α/(2π) + (α/π)² A₁⁽⁴⁾ + (α/π)³ A₁⁽⁶⁾)`. No heavy leptons. -/
theorem landeFactor_vertex_through_three_loops (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
          (∃ μ, IsVertexResponseMomentThrough P Φ D 3 μ) ∧
          ∀ μ, IsVertexResponseMomentThrough P Φ D 3 μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
              P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
              P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR)| < η := by
  set c5 : ℝ := P₀.e ^ 4 / (16 * Real.pi ^ 4) with hc5
  set c7 : ℝ := P₀.e ^ 6 / (64 * Real.pi ^ 6) with hc7
  have hc5' : 0 < c5 := by positivity
  have hc7' : 0 < c7 := by
    have : 0 < P₀.e ^ 6 := by positivity
    positivity
  have h0 : ∀ ℓ : Fin 0, P₀.m < (Fin.elim0 ℓ : ℝ) := fun ℓ => ℓ.elim0
  obtain ⟨RM5, hRM5⟩ := QED.Lepton.isFormFactorPair_vertexOrderFive_lepton_pauli_limit P₀
    (Fin.elim0 : Fin 0 → ℝ) he hm h0 (η / 8 / c5) (by positivity)
  obtain ⟨RM7, hRM7⟩ := QED.ThreeLoop.isFormFactorPair_vertexOrderSeven_pauli_limit P₀ he hm
    (η / 8 / c7) (by positivity)
  obtain ⟨δ3, hδ3, R3, h3⟩ := exists_abs_pauliB0_sub_lt he hm (η := η / 8) (by positivity)
  refine ⟨max RM5 RM7, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ => ?_⟩
  obtain ⟨δ5, hδ5, R5, h5⟩ := hRM5 M₁ M₂ c₁ c₂ hM₁ hM₂ ((le_max_left _ _).trans_lt hRM₁)
    ((le_max_left _ _).trans_lt hRM₂) hc₁ hc₂ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
  obtain ⟨δ7, hδ7, R7, h7⟩ := hRM7 M₁ M₂ c₁ c₂ hM₁ hM₂ ((le_max_right _ _).trans_lt hRM₁)
    ((le_max_right _ _).trans_lt hRM₂) hc₁ hc₂
  refine ⟨min (min δ5 δ7) (min δ3 P₀.m), lt_min (lt_min hδ5 hδ7) (lt_min hδ3 hm),
    max (max R5 R7) (max R3 P₀.m), fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  obtain ⟨⟨hγ5, hγ7⟩, hγ3, hγm⟩ := by simpa only [lt_min_iff] using hmγδ
  obtain ⟨⟨hΛ5, hΛ7⟩, hΛ3, hΛm⟩ := by simpa only [max_lt_iff] using hΛR
  intro P Φ
  have hp : Regulated P := ⟨he, hm, hmγ, hΛ, hM₁, hM₂, hc₁, hc₂⟩
  refine ⟨PowerCounting.Origin.exists_through hp, fun D hD => ?_⟩
  have hD2 : IsRenormalizedThrough P Φ D leptonRep 2 :=
    isRenormalizedThrough_mono (by norm_num) hD
  have hA : Admissible P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) :=
    ⟨he, hm, hmγ, hγm.trans hΛm, by show mγ < 2 * P₀.m; linarith, hM₁, hM₂, hc₁, hc₂,
      fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0⟩
  have hs (q : ℝ) : Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
      (breitOut P₀.m q - breitIn P₀.m q) = q ^ 2 := dot_breit_sub q
  have hlim (j : ℕ) (hj : j ≤ 4) (q : ℝ) : IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C)
      (2 * j + 1) (breitOut P₀.m q) (breitIn P₀.m q) (breitVertex P D (2 * j + 1) q) :=
    isFamilyVertexLimit_breitVertex hp hD2 (K := 2 * j + 1) (by omega) q
  have hlim' (j : ℕ) (hj : j ≤ 4) (q : ℝ) (μ : Fin 4) : Tendsto (fun ε => vertexPart
      { P with ε := ε } Φ D (Sum.inl 0) j (breitOut P₀.m q) (breitIn P₀.m q) μ) (𝓝[>] 0)
      (𝓝 (breitVertex P D (2 * j + 1) q μ)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hlim j hj q μ a b
  -- the form factors of the orders `e³`, `e⁵`, `e⁷` for small `q`
  have p1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
      (breitVertex P D (2 * 1 + 1) q) (breitPair P D 1 q) ∧
      (breitPair P D 1 q).2 =
        (formFactorB P.e P.m P.mγ P.Λ (breitOut P.m q) (breitIn P.m q) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have h := pair_vertexOne hA (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) (hlim' 1 (by norm_num) q)
    rw [← eq_breitPair hp hq h]
    exact ⟨h, rfl⟩
  have p2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
      (breitVertex P D (2 * 2 + 1) q) (breitPair P D 2 q) ∧
      ‖(breitPair P D 2 q).2 / (c5 : ℂ) - (QED.TwoLoop.a1Four : ℂ)‖ < η / 8 / c5 := by
    have hH (H : Fin 0 → Lepton.HeavyLepton) : H = Fin.elim0 := Subsingleton.elim _ _
    obtain ⟨hZ, hK, hF⟩ := hm_conditions P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) D hm hmγ hΛ hD2
    have hF' (H : Fin 0 → Lepton.HeavyLepton) : Lepton.IsPhotonOnShell (hmParams P D)
        (Lepton.leptonFlavors (hmParams P D) H) := by rw [hH H]; exact hF
    obtain ⟨q₀, hq₀, H⟩ := (h5 mγ Λ hmγ hΛ hγ5 hΛ5).2 (P.e ^ 2 * D.d₁ (Sum.inl 0) 0)
      (P.e ^ 2 * D.d₂ (Sum.inl 0) 0) (P.e ^ 2 * D.dm (Sum.inl 0) 0) (P.e ^ 2 * D.d₃ 0) hZ hK
      (hF' _)
    filter_upwards [self_mem_nhdsWithin, eventually_sq_lt hq₀] with q (hq : 0 < q) hqs
    have hV := isVertexOrderFiveLimit_of_tendsto P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) D
      (hlim' 2 (by norm_num) q)
    have hV' (H : Fin 0 → Lepton.HeavyLepton) : Lepton.IsVertexOrderFiveLimit (hmParams P D)
        (Lepton.leptonFlavors (hmParams P D) H) (breitOut P₀.m q) (breitIn P₀.m q)
        (fun μ => breitVertex P D (2 * 2 + 1) q μ -
          ((P.e ^ 4 * D.d₁ (Sum.inl 0) 1 * P.e : ℝ) : ℂ) • Dirac.gamma μ) := by
      rw [hH H]
      exact hV
    obtain ⟨⟨F, hFp⟩, hb⟩ := (H _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) (by rw [hs]; positivity) (by rw [hs]; exact hqs)).2 _
      (hV' _)
    have hF2 : IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
        (breitVertex P D (2 * 2 + 1) q) (F.1 + (P.e ^ 4 * D.d₁ (Sum.inl 0) 1 : ℝ), F.2) := by
      have h := isFormFactorPair_add_gamma (e := P.e) (m := P.m) hFp
        (P.e ^ 4 * D.d₁ (Sum.inl 0) 1)
      simpa only [sub_add_cancel] using h
    have e0 := eq_breitPair (j := 2) hp hq hF2
    refine ⟨e0 ▸ hF2, ?_⟩
    have h := hb _ hFp
    have e : 16 * (Real.pi : ℂ) ^ 4 * F.2 / (P₀.e : ℂ) ^ 4 = (breitPair P D 2 q).2 / (c5 : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [← e0, hc5]
      push_cast
      field_simp
    rw [e] at h
    simpa using h
  have p3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
      (breitVertex P D (2 * 3 + 1) q) (breitPair P D 3 q) ∧
      ‖(breitPair P D 3 q).2 / (c7 : ℂ) - (QED.ThreeLoop.a1SixLR : ℂ)‖ < η / 8 / c7 := by
    obtain ⟨q₀, hq₀, H⟩ := (h7 mγ Λ hmγ hΛ hγ7 hΛ7).2 D hD2
    filter_upwards [self_mem_nhdsWithin, eventually_sq_lt hq₀] with q (hq : 0 < q) hqs
    obtain ⟨⟨F, hF⟩, hb⟩ := (H _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) (by rw [hs]; positivity) (by rw [hs]; exact hqs)).2 _
      (hlim 3 (by norm_num) q)
    obtain rfl := eq_breitPair (j := 3) hp hq hF
    refine ⟨hF, ?_⟩
    have h := hb _ hF
    have e : 64 * (Real.pi : ℂ) ^ 6 * (breitPair P D 3 q).2 / (P₀.e : ℂ) ^ 6 =
        (breitPair P D 3 q).2 / (c7 : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hc7]
      push_cast
      field_simp
    rwa [e] at h
  -- the limits of the form factors
  obtain ⟨a1, f1, l1⟩ := exists_vertex_limits (n := 1) hp (by norm_num) hD (by norm_num)
    (by norm_num) (by norm_num) (p1.mono fun _ h => h.1)
  obtain ⟨a2, f2, l2⟩ := exists_vertex_limits (n := 2) hp (by norm_num) hD (by norm_num)
    (by norm_num) (by norm_num) (p2.mono fun _ h => h.1)
  obtain ⟨a3, f3, l3⟩ := exists_vertex_limits (n := 3) hp (by norm_num) hD (by norm_num)
    (by norm_num) (by norm_num) (p3.mono fun _ h => h.1)
  have b1 : |a1 - P₀.e ^ 2 / (8 * Real.pi ^ 2)| < η / 8 := by
    have e : a1 = pauliB0 P.e P.m P.mγ P.Λ := by
      have hB : Tendsto (fun q => (breitPair P D 1 q).2) (𝓝[>] 0)
          (𝓝 ((pauliB0 P.e P.m P.mγ P.Λ : ℝ) : ℂ)) := by
        refine Metric.tendsto_nhds.2 fun t ht => ?_
        obtain ⟨q₀, hq₀, H⟩ := exists_formFactorB_near hA ht
        filter_upwards [p1, self_mem_nhdsWithin, eventually_sq_lt hq₀] with q h1 (hq : 0 < q) hqs
        rw [h1.2, dist_eq_norm]
        exact H _ _ (dot_breitOut q) (dot_breitIn q) (by rw [dot_breit_sub]; positivity)
          (by rw [dot_breit_sub]; exact hqs)
      exact_mod_cast tendsto_nhds_unique l1 hB
    rw [e]
    exact h3 mγ Λ hmγ hγ3 hΛ3
  have b2 : |a2 - c5 * QED.TwoLoop.a1Four| ≤ η / 8 :=
    (abs_limit_sub_le hc5' l2 (p2.mono fun _ h => h.2)).trans_eq (mul_div_cancel₀ _ hc5'.ne')
  have b3 : |a3 - c7 * QED.ThreeLoop.a1SixLR| ≤ η / 8 :=
    (abs_limit_sub_le hc7' l3 (p3.mono fun _ h => h.2)).trans_eq (mul_div_cancel₀ _ hc7'.ne')
  -- the moment
  set G : ℕ → ℝ → ℂ × ℂ := fun j q => if j = 0 then (1, 0) else breitPair P D j q with hG
  have hμ : IsVertexResponseMomentThrough P Φ D 3 (P₀.e * (1 + a1 + a2 + a3) / (2 * P₀.m)) := by
    refine isVertexResponseMomentThrough_of_tendsto (Φ := Φ) (e := P₀.e) hm
      (V := fun j q => breitVertex P D (2 * j + 1) q) (G := G)
      (fun j hj => Eventually.of_forall fun q => hlim j (by omega) q) (fun j hj => ?_) ?_
    · interval_cases j
      · exact Eventually.of_forall fun q => pair_breitVertex_one hp hD2 q
      · exact p1.mono fun _ h => h.1
      · exact p2.mono fun _ h => h.1
      · exact p3.mono fun _ h => h.1
    · have h := (((tendsto_const_nhds (x := (1 : ℂ))).add (f1.add l1)).add (f2.add l2)).add
        (f3.add l3)
      convert h using 2
      · simp [hG, Finset.sum_range_succ]
      · push_cast
        ring
  refine ⟨⟨_, hμ⟩, fun μ hμ' => ?_⟩
  obtain rfl := eq_of_isVertexResponseMomentThrough (Φ := Φ) hm hμ' hμ
  have e : 4 * P₀.m * (P₀.e * (1 + a1 + a2 + a3) / (2 * P₀.m)) / P₀.e -
      2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + c5 * QED.TwoLoop.a1Four +
        c7 * QED.ThreeLoop.a1SixLR) =
      2 * ((a1 - P₀.e ^ 2 / (8 * Real.pi ^ 2)) + (a2 - c5 * QED.TwoLoop.a1Four) +
        (a3 - c7 * QED.ThreeLoop.a1SixLR)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_add_three (a1 - P₀.e ^ 2 / (8 * Real.pi ^ 2)) (a2 - c5 * QED.TwoLoop.a1Four)
    (a3 - c7 * QED.ThreeLoop.a1SixLR)
  linarith

end QED.GradedProof.Lande

end
