/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.ThreeLoopVertex
public import QED.Frozen.FourLoop.IsOrderNineCoefficient

/-!
# The electron-only 1PI Pauli sum through four loops from the order-nine coefficient

Counterterms renormalized through `e⁶` exist in the specified regulator range. Every such
choice is held fixed across the five vertex orders.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop QED.FourLoop
open QED.OrderNine (Ct flavors Regulated)

namespace QED.GradedProof.Lande

open QED.GradedProof.X2 QED.OneLoop.VertexLimit
open QED.Lepton.Proof.HM (isFormFactorPair_add)

/-- Convert a bound on the scaled Pauli form factor to a bound on the form factor itself. -/
private theorem wholeSum_pauli_unscale {z : ℂ} {c a t : ℝ} (hc : 0 < c)
    (h : ‖z / (c : ℂ) - (a : ℂ)‖ < t / c) : ‖z - ((c * a : ℝ) : ℂ)‖ < t := by
  have hC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have e : z - ((c * a : ℝ) : ℂ) = (c : ℂ) * (z / (c : ℂ) - (a : ℂ)) := by
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_div_cancel₀ t hc.ne')

/-- In QED with electrons and photons and no muon or tau loops, assume the exact order-nine
Pauli coefficient `A`. For nonzero charge and positive electron mass, on-shell counterterms
through `e⁶` exist in the specified regulator range. For every such choice, sum the 1PI vertex
orders `e`, `e³`, `e⁵`, `e⁷`, `e⁹` with that same choice. Take `ε` to zero from above, then
approach zero spacelike transfer on shell, remove the photon mass and cutoff jointly, and
finally send both regulator fermion masses to infinity, in the nested tolerance sense below.
The resulting Pauli value `aₑ = F₂(0)` is `x/2 + x² a1Four + x³ a1SixLR + x⁴ A`, where
`x = α/π` and `α = e²/(4π)`. The corresponding Landé statement and LSZ comparison require
renormalization through `e⁸`. No convergence of the perturbation series is claimed. -/
theorem electron_pauli_through_four_loops_of {A : ℝ} (hA : IsOrderNineCoefficient A)
    (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := electronFlavors P
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            let Lim (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :=
              ∀ ν i j, Tendsto (fun ε => ∑ n ∈ Finset.range 5,
                familyVertex { P with ε := ε } Φ D (fun C _ => IsOnePI C) (2 * n + 1) p' p ν i j)
                (𝓝[>] 0) (𝓝 (V ν i j))
            (∃ V, Lim V) ∧ ∀ V, Lim V →
              (∃ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖F.2 - ((P₀.e ^ 2 / (8 * Real.pi ^ 2) +
                  P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
                  P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
                  P₀.e ^ 8 / (256 * Real.pi ^ 8) * A : ℝ) : ℂ)‖ < η := by
  set c5 : ℝ := P₀.e ^ 4 / (16 * Real.pi ^ 4) with hc5
  set c7 : ℝ := P₀.e ^ 6 / (64 * Real.pi ^ 6) with hc7
  set c9 : ℝ := P₀.e ^ 8 / (256 * Real.pi ^ 8) with hc9
  have hc5' : 0 < c5 := by positivity
  have hc7' : 0 < c7 := by positivity
  have hc9' : 0 < c9 := by positivity
  have h0 : ∀ ℓ : Fin 0, P₀.m < (Fin.elim0 ℓ : ℝ) := fun ℓ => ℓ.elim0
  obtain ⟨RM5, hRM5⟩ := QED.Lepton.isFormFactorPair_vertexOrderFive_lepton_pauli_limit P₀
    (Fin.elim0 : Fin 0 → ℝ) he hm h0 (η / 8 / c5) (by positivity)
  obtain ⟨RM7, hRM7⟩ := QED.ThreeLoop.isFormFactorPair_vertexOrderSeven_pauli_limit P₀ he hm
    (η / 8 / c7) (by positivity)
  obtain ⟨RM9, hRM9⟩ := hA P₀ he hm (η / 8 / c9) (by positivity)
  obtain ⟨δ3, hδ3, R3, h3⟩ := exists_abs_pauliB0_sub_lt he hm (η := η / 8) (by positivity)
  refine ⟨max (max RM5 RM7) RM9, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ => ?_⟩
  obtain ⟨⟨hM₁5, hM₁7⟩, hM₁9⟩ := by simpa only [max_lt_iff] using hRM₁
  obtain ⟨⟨hM₂5, hM₂7⟩, hM₂9⟩ := by simpa only [max_lt_iff] using hRM₂
  obtain ⟨δ5, hδ5, R5, h5⟩ := hRM5 M₁ M₂ c₁ c₂ hM₁ hM₂ hM₁5 hM₂5 hc₁ hc₂
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
  obtain ⟨δ7, hδ7, R7, h7⟩ := hRM7 M₁ M₂ c₁ c₂ hM₁ hM₂ hM₁7 hM₂7 hc₁ hc₂
  obtain ⟨δ9, hδ9, R9, h9⟩ := hRM9 M₁ M₂ c₁ c₂ hM₁ hM₂ hM₁9 hM₂9 hc₁ hc₂
  refine ⟨min (min δ5 δ7) (min δ9 (min δ3 P₀.m)),
    lt_min (lt_min hδ5 hδ7) (lt_min hδ9 (lt_min hδ3 hm)),
    max (max R5 R7) (max R9 (max R3 P₀.m)), fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  obtain ⟨⟨hγ5, hγ7⟩, hγ9, hγ3, hγm⟩ := by simpa only [lt_min_iff] using hmγδ
  obtain ⟨⟨hΛ5, hΛ7⟩, hΛ9, hΛ3, hΛm⟩ := by simpa only [max_lt_iff] using hΛR
  intro P Φ
  have hp : Regulated P := ⟨he, hm, hmγ, hΛ, hM₁, hM₂, hc₁, hc₂⟩
  have hAdm : Admissible P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) :=
    ⟨he, hm, hmγ, hγm.trans hΛm, by show mγ < 2 * P₀.m; linarith, hM₁, hM₂, hc₁, hc₂,
      fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0⟩
  obtain ⟨hex, H9⟩ := h9 mγ Λ hmγ hΛ hγ9 hΛ9 P rfl
  refine ⟨hex, fun D hD => ?_⟩
  have hD2 : OrderNine.lower P D := isRenormalizedThrough_mono (by norm_num) hD
  obtain ⟨q3, hq3, H3⟩ := exists_formFactorB_near hAdm (η := η / 8) (by positivity)
  have hH (H : Fin 0 → Lepton.HeavyLepton) : H = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨hZ, hK, hF⟩ := hm_conditions P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) D hm hmγ hΛ hD2
  have hF' (H : Fin 0 → Lepton.HeavyLepton) : Lepton.IsPhotonOnShell (hmParams P D)
      (Lepton.leptonFlavors (hmParams P D) H) := by rw [hH H]; exact hF
  obtain ⟨q5, hq5, H5⟩ := (h5 mγ Λ hmγ hΛ hγ5 hΛ5).2 (P.e ^ 2 * D.d₁ (Sum.inl 0) 0)
    (P.e ^ 2 * D.d₂ (Sum.inl 0) 0) (P.e ^ 2 * D.dm (Sum.inl 0) 0) (P.e ^ 2 * D.d₃ 0) hZ hK
    (hF' _)
  obtain ⟨q7, hq7, H7⟩ := (h7 mγ Λ hmγ hΛ hγ7 hΛ7).2 D hD2
  obtain ⟨q9, hq9, H9⟩ := H9 D hD
  refine ⟨min (min q3 q5) (min q7 q9), lt_min (lt_min hq3 hq5) (lt_min hq7 hq9),
    fun p' p hp' hpp hp0' hp0 hs hs' => ?_⟩
  obtain ⟨⟨hs3, hs5⟩, hs7, hs9⟩ := by simpa only [lt_min_iff] using hs'
  intro Lim
  let V (j : ℕ) := PowerCounting.vertex0 P D (fun C _ => IsOnePI C) (2 * j + 1) p' p
  have hlim (j : ℕ) (hj : j ≤ 4) : IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C)
      (2 * j + 1) p' p (V j) :=
    PowerCounting.Network.family hp hD2 _ (by omega) (fun _ _ _ h => h)
      (PowerCounting.Network.spacelike hp hp' hpp hs.le)
  have hlim' (j : ℕ) (hj : j ≤ 4) (ν : Fin 4) : Tendsto (fun ε => vertexPart
      { P with ε := ε } Φ D (Sum.inl 0) j p' p ν) (𝓝[>] 0) (𝓝 (V j ν)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => hlim j hj ν i k
  have p0 : IsFormFactorPair P.e P.m p' p (V 0) (1, 0) := by
    have e : V 0 = fun ν => (P.e : ℂ) • Dirac.gamma ν := by
      funext ν
      ext i j
      refine tendsto_nhds_unique (hlim 0 (by norm_num) ν i j) ?_
      refine tendsto_const_nhds.congr fun ε => ?_
      exact (X1F.vertexPart_zero_apply { P with ε := ε } Φ D (Sum.inl 0) _ _ ν i j).symm
    intro ν u w _ _
    rw [e]
    simp [Matrix.smul_mulVec, dotProduct_smul]
  let F1 : ℂ × ℂ := ((formFactorA P.e P.m P.mγ P.Λ p' p : ℂ) +
    (P.e ^ 2 * D.d₁ (Sum.inl 0) 0 : ℝ), (formFactorB P.e P.m P.mγ P.Λ p' p : ℂ))
  have p1 : IsFormFactorPair P.e P.m p' p (V 1) F1 :=
    pair_vertexOne hAdm hp' hpp hp0' hp0 (hlim' 1 (by norm_num))
  have b1 : ‖F1.2 - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ)‖ < η / 4 := by
    have h := H3 p' p hp' hpp hs hs3
    have h' := h3 mγ Λ hmγ hγ3 hΛ3
    have e : ‖(pauliB0 P.e P.m P.mγ P.Λ : ℂ) - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ)‖ =
        |pauliB0 P₀.e P₀.m mγ Λ - P₀.e ^ 2 / (8 * Real.pi ^ 2)| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsum := norm_add_le (F1.2 - (pauliB0 P.e P.m P.mγ P.Λ : ℂ))
      ((pauliB0 P.e P.m P.mγ P.Λ : ℂ) - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ))
    rw [sub_add_sub_cancel, e] at hsum
    change ‖(formFactorB P.e P.m P.mγ P.Λ p' p : ℂ) - _‖ < _
    change ‖(formFactorB P.e P.m P.mγ P.Λ p' p : ℂ) - _‖ ≤ _ at hsum
    linarith
  have hV5 (H : Fin 0 → Lepton.HeavyLepton) : Lepton.IsVertexOrderFiveLimit (hmParams P D)
      (Lepton.leptonFlavors (hmParams P D) H) p' p
      (fun ν => V 2 ν - ((P.e ^ 4 * D.d₁ (Sum.inl 0) 1 * P.e : ℝ) : ℂ) • Dirac.gamma ν) := by
    rw [hH H]
    exact isVertexOrderFiveLimit_of_tendsto P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) D
      (hlim' 2 (by norm_num))
  obtain ⟨⟨F2', hF2'⟩, hb2⟩ := (H5 p' p hp' hpp hp0' hp0 hs hs5).2 _ (hV5 _)
  let F2 : ℂ × ℂ := (F2'.1 + (P.e ^ 4 * D.d₁ (Sum.inl 0) 1 : ℝ), F2'.2)
  have p2 : IsFormFactorPair P.e P.m p' p (V 2) F2 := by
    have h := isFormFactorPair_add_gamma (e := P.e) (m := P.m) hF2' (P.e ^ 4 * D.d₁ (Sum.inl 0) 1)
    simpa only [sub_add_cancel] using h
  have b2 : ‖F2.2 - ((c5 * QED.TwoLoop.a1Four : ℝ) : ℂ)‖ < η / 8 := by
    apply wholeSum_pauli_unscale hc5'
    have h := hb2 _ hF2'
    have e : 16 * (Real.pi : ℂ) ^ 4 * F2'.2 / (P₀.e : ℂ) ^ 4 = F2.2 / (c5 : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hc5]
      change _ = F2'.2 / _
      push_cast
      field_simp
    rw [e] at h
    simpa using h
  obtain ⟨⟨F3, p3⟩, hb3⟩ := (H7 p' p hp' hpp hp0' hp0 hs hs7).2 _ (hlim 3 (by norm_num))
  have b3 : ‖F3.2 - ((c7 * QED.ThreeLoop.a1SixLR : ℝ) : ℂ)‖ < η / 8 := by
    apply wholeSum_pauli_unscale hc7'
    have h := hb3 _ p3
    have e : 64 * (Real.pi : ℂ) ^ 6 * F3.2 / (P₀.e : ℂ) ^ 6 = F3.2 / (c7 : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hc7]
      push_cast
      field_simp
    rwa [e] at h
  obtain ⟨⟨F4, p4⟩, hb4⟩ := (H9 p' p hp' hpp hp0' hp0 hs hs9).2 _ (hlim 4 (by norm_num))
  have b4 : ‖F4.2 - ((c9 * A : ℝ) : ℂ)‖ < η / 8 := by
    apply wholeSum_pauli_unscale hc9'
    have h := hb4 _ p4
    have e : 256 * (Real.pi : ℂ) ^ 8 * F4.2 / (P₀.e : ℂ) ^ 8 = F4.2 / (c9 : ℂ) := by
      have : (P₀.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hc9]
      push_cast
      field_simp
    rwa [e] at h
  let W := V 0 + V 1 + V 2 + V 3 + V 4
  have hW : Lim W := by
    intro ν i j
    have h := tendsto_finsetSum (Finset.range 5) fun n hn =>
      hlim n (by have := Finset.mem_range.1 hn; omega) ν i j
    simpa only [W, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Pi.add_apply,
      Matrix.add_apply] using h
  have hpW := isFormFactorPair_add (isFormFactorPair_add (isFormFactorPair_add
    (isFormFactorPair_add p0 p1) p2) p3) p4
  refine ⟨⟨W, hW⟩, fun X hX => ?_⟩
  have eX : X = W := funext fun ν => Matrix.ext fun i j =>
    tendsto_nhds_unique (hX ν i j) (hW ν i j)
  subst X
  refine ⟨⟨_, hpW⟩, fun F hF => ?_⟩
  obtain rfl := (eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hpp hs hF).trans
    (eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hpp hs hpW).symm
  have e : (((1, 0) : ℂ × ℂ) + F1 + F2 + F3 + F4).2 -
      ((P₀.e ^ 2 / (8 * Real.pi ^ 2) + c5 * QED.TwoLoop.a1Four +
        c7 * QED.ThreeLoop.a1SixLR + c9 * A : ℝ) : ℂ) =
      (F1.2 - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ)) +
      (F2.2 - ((c5 * QED.TwoLoop.a1Four : ℝ) : ℂ)) +
      (F3.2 - ((c7 * QED.ThreeLoop.a1SixLR : ℝ) : ℂ)) + (F4.2 - ((c9 * A : ℝ) : ℂ)) := by
    simp only [Prod.snd_add, zero_add]
    push_cast
    ring
  rw [e]
  have h12 := norm_add_le (F1.2 - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ))
    (F2.2 - ((c5 * QED.TwoLoop.a1Four : ℝ) : ℂ))
  have h123 := norm_add_le ((F1.2 - (P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ)) +
    (F2.2 - ((c5 * QED.TwoLoop.a1Four : ℝ) : ℂ))) (F3.2 - ((c7 * QED.ThreeLoop.a1SixLR : ℝ) : ℂ))
  refine (norm_add_le _ _).trans_lt ?_
  linarith

end QED.GradedProof.Lande

end
