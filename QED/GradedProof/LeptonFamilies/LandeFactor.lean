/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.GradedProof.Lande.Headline
public import QED.GradedProof.Lande.ThreeLoopVertex
public import QED.GradedProof.LeptonFamilies.Counterterms
public import QED.GradedProof.LeptonFamilies.OneMoment

/-!
# The electron's magnetic moment through three loops, with heavier leptons

`landeFactor_of_limit`: if `A` is the sixth-order coefficient of the electron in the theory with
heavier leptons of masses `mH` (order-`e⁷` form factor of the renormalized 1PI vertex), then
`g = 4 m μ / e`, with `μ` the magnetic moment of the LSZ amplitude through three loops, tends to
`2 (1 + α/(2π) + (α/π)² (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)) + (α/π)³ A)`.

The moment through three loops is the moment through two loops plus the order `e⁷`; the moment
through two loops is `Lande.landeFactor_through_two_loops`.
-/

@[expose] public section

open Matrix Complex Filter Topology Asymptotics
open QED.WickModel QED.Graded QED.OneLoop
open QED.OrderNine (Regulated)

namespace QED.LeptonFamilies

open QED.GradedProof QED.GradedProof.Lande

noncomputable section

/-! ### One more loop -/

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {b L : ℕ}

/-- **One more order**: if the form factors of the vertex of order `e^(2L+3)` satisfy
`F₁ + F₂ → a` as `q → 0`, then this order adds `e a / (2m)` to the magnetic moment. -/
theorem moment_succ (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (ho : rep Φ.openLine = Φ.openLine) (hL : L + 1 ≤ b) {G : ℝ → ℂ × ℂ} {a μ : ℝ}
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e (Φ.mass Φ.openLine)
      (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q)
      (restVertex P Φ D (2 * (L + 1) + 1) q) (G q))
    (ha : Tendsto (fun q => (G q).1 + (G q).2) (𝓝[>] 0) (𝓝 (a : ℂ)))
    (hμ : IsLSZResponseMomentThrough P Φ D L μ) :
    IsLSZResponseMomentThrough P Φ D (L + 1) (μ + P.e * a / (2 * Φ.mass Φ.openLine)) := by
  have hm := hA.mass_pos Φ.openLine
  have hm' : (Φ.mass Φ.openLine : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [lsz_iff_vertex hA hD ho hL, vertex_moment_iff hA hD.1 hL]
  rw [lsz_iff_vertex hA hD ho (by omega), vertex_moment_iff hA hD.1 (by omega)] at hμ
  have h0 : Tendsto (fun q => I * P.e * ((G q).1 + (G q).2 - a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ha.sub_const (a : ℂ)).const_mul (I * P.e)
  have h1 : (fun q : ℝ => I * P.e * ((G q).1 + (G q).2 - a) * (q : ℂ)) =o[𝓝[>] 0]
      fun q : ℝ => q := by
    refine (((isLittleO_one_iff ℝ).2 h0).mul_isBigO (g₁ := fun _ => (1 : ℝ))
      (f₂ := fun q : ℝ => (q : ℂ)) (g₂ := fun q : ℝ => q) ?_).congr_right fun q => one_mul q
    exact IsBigO.of_bound 1 (Eventually.of_forall fun q => by simp)
  refine (hμ.add h1).congr' ?_ EventuallyEq.rfl
  filter_upwards [hG] with q hq
  have hv : vertexPull P Φ D (2 * (L + 1) + 1) q = I * P.e * q * ((G q).1 + (G q).2) :=
    breit_magnetic_vertex hm hq
  rw [Finset.sum_range_succ (n := L + 1), hv]
  push_cast
  field_simp
  ring

/-! ### Three loops -/

/-- **The electron's magnetic moment through three loops, with heavier leptons**, from the
sixth-order coefficient `A` of the 1PI vertex. -/
theorem landeFactor_of_limit {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) {A : ℝ}
    (hA₆ : ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C) A) :
    IsLandeFactorThrough P₀ mH 3 (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
      P₀.e ^ 4 / (16 * Real.pi ^ 4) * (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)) +
      P₀.e ^ 6 / (64 * Real.pi ^ 6) * A)) := by
  intro η hη
  set c7 : ℝ := P₀.e ^ 6 / (64 * Real.pi ^ 6) with hc7
  have hc7' : 0 < c7 := by
    have : 0 < P₀.e ^ 6 := by positivity
    positivity
  obtain ⟨RM5, hRM5⟩ := Lande.landeFactor_through_two_loops P₀ mH he hm hmH (η / 2) (by positivity)
  obtain ⟨RM7, hRM7⟩ := hA₆ (η / 8 / c7) (by positivity)
  refine ⟨max RM5 RM7, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂
    hRMH₁ hRMH₂ hcH₁ hcH₂ => ?_⟩
  obtain ⟨δ5, hδ5, R5, h5⟩ := hRM5 M₁ M₂ c₁ c₂ hM₁ hM₂ ((le_max_left _ _).trans_lt hRM₁)
    ((le_max_left _ _).trans_lt hRM₂) hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂
    (fun ℓ => (le_max_left _ _).trans_lt (hRMH₁ ℓ)) (fun ℓ => (le_max_left _ _).trans_lt (hRMH₂ ℓ))
    hcH₁ hcH₂
  obtain ⟨δ7, hδ7, R7, h7⟩ := hRM7 M₁ M₂ c₁ c₂ hM₁ hM₂ ((le_max_right _ _).trans_lt hRM₁)
    ((le_max_right _ _).trans_lt hRM₂) hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂
    (fun ℓ => (le_max_right _ _).trans_lt (hRMH₁ ℓ))
    (fun ℓ => (le_max_right _ _).trans_lt (hRMH₂ ℓ)) hcH₁ hcH₂
  refine ⟨min δ5 δ7, lt_min hδ5 hδ7, max R5 R7, fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  obtain ⟨hγ5, hγ7⟩ := lt_min_iff.1 hmγδ
  obtain ⟨hΛ5, hΛ7⟩ := max_lt_iff.1 hΛR
  intro P Φ
  have hA : LeptonFamilies.Admissible P Φ leptonRep :=
    admissible_leptonFlavors hm hmγ hΛ hM₁ hM₂ hmH hMH₁ hMH₂ hc₁ hc₂ hcH₁ hcH₂
  have hp : ∀ b, Regulated (own P (fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) b) := by
    rintro (_ | ℓ)
    · exact ⟨he, hm, hmγ, hΛ, hM₁, hM₂, hc₁, hc₂⟩
    · exact ⟨he, hm.trans (hmH ℓ), hmγ, hΛ, hMH₁ ℓ, hMH₂ ℓ, hcH₁ ℓ, hcH₂ ℓ⟩
  obtain ⟨⟨D₂, hD₂⟩, h5'⟩ := h5 mγ Λ hmγ hΛ hγ5 hΛ5
  refine ⟨?_, fun D hD => ?_⟩
  · obtain ⟨z, hz, -⟩ := existsUnique_level_two hA hp hD₂
    exact ⟨_, hz⟩
  have hD2 : IsRenormalizedThrough P Φ D leptonRep 2 := isRenormalizedThrough_mono (by norm_num) hD
  obtain ⟨⟨μ₂, hμ₂⟩, hb₂⟩ := h5' D hD2
  -- the form factors of the order `e⁷` for small `q`
  have hs (q : ℝ) : Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
      (breitOut P₀.m q - breitIn P₀.m q) = q ^ 2 := dot_breit_sub q
  have hG : ∃ G : ℝ → ℂ × ℂ, ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
        (restVertex P Φ D (2 * 3 + 1) q) (G q) ∧
      ‖(G q).2 / (c7 : ℂ) - (A : ℂ)‖ < η / 8 / c7 := by
    obtain ⟨q₀, hq₀, H⟩ := (h7 mγ Λ hmγ hΛ hγ7 hΛ7).2 D hD2
    have hx (q : ℝ) (h : 0 < q ∧ q ^ 2 < q₀) : ∃ G : ℂ × ℂ,
        IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
          (restVertex P Φ D (2 * 3 + 1) q) G ∧ ‖G.2 / (c7 : ℂ) - (A : ℂ)‖ < η / 8 / c7 := by
      obtain ⟨hq, hqs⟩ := h
      obtain ⟨⟨G, hG⟩, hb⟩ := (H _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
        (breitIn_zero_pos hm q) (by rw [hs]; positivity) (by rw [hs]; exact hqs)).2 _
        (restVertex_limit hA hD.1 (K := 2 * 3 + 1) (by norm_num) q)
      refine ⟨G, hG, ?_⟩
      have h := hb _ hG
      have e : 64 * (Real.pi : ℂ) ^ 6 * G.2 / (P₀.e : ℂ) ^ 6 = G.2 / (c7 : ℂ) := by
        have : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hc7]
        push_cast
        field_simp
      rwa [e] at h
    choose! G hG using hx
    refine ⟨G, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_sq_lt hq₀] with q (hq : 0 < q) hqs
    exact hG q ⟨hq, hqs⟩
  obtain ⟨G, hG⟩ := hG
  obtain ⟨a, f1, f2⟩ := form_limits hA hD rfl he (j := 3) (by norm_num) le_rfl
    (hG.mono fun _ h => h.1)
  have hμ : IsLSZResponseMomentThrough P Φ D 3 (μ₂ + P₀.e * a / (2 * P₀.m)) :=
    moment_succ hA hD rfl (L := 2) le_rfl (hG.mono fun _ h => h.1)
      (by simpa using f1.add f2) hμ₂
  refine ⟨⟨_, hμ⟩, fun μ hμ' => ?_⟩
  obtain rfl := eq_of_isLSZResponseMomentThrough (Φ := Φ) hm hμ' hμ
  have b2 := hb₂ _ hμ₂
  have b3 : |a - c7 * A| ≤ η / 8 :=
    (abs_limit_sub_le hc7' f2 (hG.mono fun _ h => h.2)).trans_eq (mul_div_cancel₀ _ hc7'.ne')
  have e : 4 * P₀.m * (μ₂ + P₀.e * a / (2 * P₀.m)) / P₀.e -
      2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) *
        (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)) + c7 * A) =
      (4 * P₀.m * μ₂ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
        P₀.e ^ 4 / (16 * Real.pi ^ 4) *
          (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)))) + 2 * (a - c7 * A) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end

end QED.LeptonFamilies

end
