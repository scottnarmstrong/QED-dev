/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.ThreeLoopVertex
public import QED.GradedProof.Lande.LszVertex
public import QED.Frozen.FourLoop.IsOrderNineCoefficient
public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.TwoLoop.A1FourBoundsFine
public import QED.Frozen.ThreeLoop.A1SixLRBounds

/-! # The Landé factor from the LSZ magnetic response through four loops -/

@[expose] public section

open Matrix Complex Filter Topology Asymptotics
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop QED.FourLoop
open QED.OrderNine (Ct Regulated)

namespace QED.GradedProof.Lande

/-- The order-nine magnetic component is linear to first order in the Breit transfer, with
slope given by the real zero-transfer Pauli form factor. -/
private theorem ninth_magnetic_response {P : Params} {D : Ct} (hp : Regulated P)
    {a : ℝ} (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
        (breitVertex P D 9 q) (breitPair P D 4 q))
    (hF₁ : Tendsto (fun q => (breitPair P D 4 q).1) (𝓝[>] 0) (𝓝 0))
    (hF₂ : Tendsto (fun q => (breitPair P D 4 q).2) (𝓝[>] 0) (𝓝 (a : ℂ))) :
    (fun q : ℝ => magneticVertex P D 9 q - I * P.e * q * a) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hzero : Tendsto (fun q => (breitPair P D 4 q).1 + (breitPair P D 4 q).2 - a)
      (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa using (hF₁.add hF₂).sub_const (a : ℂ)
  have hq : (fun q : ℝ => (q : ℂ)) =O[𝓝[>] 0] fun q : ℝ => q :=
    IsBigO.of_bound 1 (Eventually.of_forall fun q => by simp)
  have h := (((isLittleO_one_iff ℝ).2 hzero).mul_isBigO hq).const_mul_left (I * P.e)
  refine h.congr' ?_ ?_
  · filter_upwards [hG] with q hq
    rw [magneticVertex, breit_magnetic_vertex hp.hm hq]
    ring
  · exact Eventually.of_forall fun q => one_mul q

/-- Given renormalization through order eight and the exact order-nine coefficient, the electron's
LSZ magnetic response through four loops has the stated Landé factor in the nested regulator
limits, for every choice of on-shell counterterms. -/
theorem landeFactor_through_four_loops_of {A : ℝ} (hA : IsOrderNineCoefficient A)
    (h4 : ∀ P : Params, Regulated P →
      ∃ D, IsRenormalizedThrough P (electronFlavors P) D leptonRep 4)
    (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    IsLandeFactorThrough P₀ (Fin.elim0 : Fin 0 → ℝ) 4
      (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
        P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
        P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
        P₀.e ^ 8 / (256 * Real.pi ^ 8) * A)) := by
  intro η hη
  set c : ℝ := P₀.e ^ 8 / (256 * Real.pi ^ 8) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨RM3, H3⟩ := landeFactor_vertex_through_three_loops P₀ he hm (η / 2) (by positivity)
  obtain ⟨RM4, H4⟩ := hA P₀ he hm (η / 8 / c) (by positivity)
  refine ⟨max RM3 RM4, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ => ?_⟩
  obtain ⟨δ3, hδ3, R3, H3⟩ := H3 M₁ M₂ c₁ c₂ hM₁ hM₂
    ((le_max_left _ _).trans_lt hRM₁) ((le_max_left _ _).trans_lt hRM₂) hc₁ hc₂
  obtain ⟨δ4, hδ4, R4, H4⟩ := H4 M₁ M₂ c₁ c₂ hM₁ hM₂
    ((le_max_right _ _).trans_lt hRM₁) ((le_max_right _ _).trans_lt hRM₂) hc₁ hc₂
  intro MH₁ MH₂ cH₁ cH₂ _ _ _ _ _ _
  have hH : (fun ℓ : Fin 0 => (⟨Fin.elim0 ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩ :
      Lepton.HeavyLepton)) = Fin.elim0 := Subsingleton.elim _ _
  simp only [hH]
  refine ⟨min δ3 δ4, lt_min hδ3 hδ4, max R3 R4, fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  let P : Params := { P₀ with
    M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
  let Φ := electronFlavors P
  change (∃ D, IsRenormalizedThrough P Φ D leptonRep 4) ∧
    ∀ D, IsRenormalizedThrough P Φ D leptonRep 4 →
      (∃ μ, IsLSZResponseMomentThrough P Φ D 4 μ) ∧
      ∀ μ, IsLSZResponseMomentThrough P Φ D 4 μ → _
  have hp : Regulated P := ⟨he, hm, hmγ, hΛ, hM₁, hM₂, hc₁, hc₂⟩
  have H3 := (H3 mγ Λ hmγ hΛ (hmγδ.trans_le (min_le_left _ _))
    ((le_max_left _ _).trans_lt hΛR)).2
  have H4 := (H4 mγ Λ hmγ hΛ (hmγδ.trans_le (min_le_right _ _))
    ((le_max_right _ _).trans_lt hΛR) P rfl).2
  refine ⟨h4 P hp, fun D hD => ?_⟩
  have hD3 : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3 :=
    isRenormalizedThrough_mono (by norm_num) hD
  have hD2 : OrderNine.lower P D := isRenormalizedThrough_mono (by norm_num) hD
  obtain ⟨⟨μ3, hμ3⟩, b3⟩ := H3 D hD3
  obtain ⟨q₀, hq₀, H9⟩ := H4 D hD3
  have p4 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
        (breitVertex P D 9 q) (breitPair P D 4 q) ∧
      ‖(breitPair P D 4 q).2 / (c : ℂ) - (A : ℂ)‖ < η / 8 / c := by
    filter_upwards [self_mem_nhdsWithin, eventually_sq_lt hq₀] with q (hq : 0 < q) hqs
    obtain ⟨⟨F, hF⟩, bF⟩ := (H9 _ _ (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q)
      (by rw [dot_breit_sub]; positivity) (by rw [dot_breit_sub]; exact hqs)).2 _
      (isFamilyVertexLimit_breitVertex hp hD2 (K := 9) (by norm_num) q)
    obtain rfl := eq_breitPair (j := 4) hp hq hF
    refine ⟨hF, ?_⟩
    have b := bF _ hF
    have e : 256 * (Real.pi : ℂ) ^ 8 * (breitPair P D 4 q).2 / (P₀.e : ℂ) ^ 8 =
        (breitPair P D 4 q).2 / (c : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hc]
      push_cast
      field_simp
    rwa [e] at b
  obtain ⟨a, f, l⟩ := exists_vertex_limits (N := 4) (n := 4) hp (by norm_num) hD
    (by norm_num) le_rfl le_rfl (p4.mono fun _ h => h.1)
  have ba : |a - c * A| ≤ η / 8 :=
    (abs_limit_sub_le hcpos l (p4.mono fun _ h => h.2)).trans_eq
      (mul_div_cancel₀ _ hcpos.ne')
  have hμ3' := (isVertexResponseMomentThrough_iff hp hD2 (L := 3) (by norm_num)).1 hμ3
  have h9 := ninth_magnetic_response hp (p4.mono fun _ h => h.1) f l
  let μ4 := μ3 + P₀.e * a / (2 * P₀.m)
  have hμ4 : IsVertexResponseMomentThrough P Φ D 4 μ4 := by
    apply (isVertexResponseMomentThrough_iff hp hD2 (L := 4) (by norm_num)).2
    refine (hμ3'.add h9).congr_left fun q => ?_
    change ((∑ j ∈ Finset.range 4, magneticVertex P D (2 * j + 1) q) -
      2 * I * (P₀.m : ℂ) * μ3 * q) + (magneticVertex P D 9 q - I * P₀.e * q * a) =
      (∑ j ∈ Finset.range 5, magneticVertex P D (2 * j + 1) q) -
        2 * I * (P₀.m : ℂ) * ((μ3 + P₀.e * a / (2 * P₀.m) : ℝ) : ℂ) * q
    conv_rhs => rw [Finset.sum_range_succ]
    have hmC : (P₀.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring
  have hiff (μ : ℝ) := isLSZResponseMomentThrough_iff_vertex (μ := μ) hp hD
    (by norm_num) (by norm_num) (L := 4) le_rfl
  refine ⟨⟨μ4, (hiff μ4).2 hμ4⟩, fun μ hμ => ?_⟩
  have eμ := eq_of_isVertexResponseMomentThrough (Φ := Φ) hm ((hiff μ).1 hμ) hμ4
  rw [eμ]
  have b3' := b3 μ3 hμ3
  have e : 4 * P₀.m * μ4 / P₀.e -
      2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
        P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
        P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR + c * A) =
      (4 * P₀.m * μ3 / P₀.e -
        2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
          P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
          P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR)) + 2 * (a - c * A) := by
    dsimp [μ4]
    field_simp
    ring
  change |4 * P₀.m * μ4 / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
    P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
    P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR + c * A)| < η
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end QED.GradedProof.Lande

end
