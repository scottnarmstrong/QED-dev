/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsVertexResponseMomentThrough
public import QED.GradedProof.Lande.Moment

/-!
# The response magnetic moment of the 1PI vertex through `L` loops

For the frozen definition `IsVertexResponseMomentThrough` (G-L₅):

* `eq_of_isVertexResponseMomentThrough`: the moment is unique.
* `isVertexResponseMomentThrough_of_tendsto`: if the form factors of the orders `e, …, e^(2L+1)`
  satisfy `∑ (F₁ + F₂) → b` as `q → 0⁺` in the Breit frame, the moment is `e b / (2m)`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop

namespace QED.GradedProof.Lande

variable {F : Type} [Fintype F] [DecidableEq F]

variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {L : ℕ}

/-- **The moment of the vertex through `L` loops is unique.** -/
theorem eq_of_isVertexResponseMomentThrough (hm : 0 < Φ.mass Φ.openLine) {μ₁ μ₂ : ℝ}
    (h₁ : IsVertexResponseMomentThrough P Φ D L μ₁)
    (h₂ : IsVertexResponseMomentThrough P Φ D L μ₂) : μ₁ = μ₂ := by
  set m := Φ.mass Φ.openLine with hmdef
  by_contra hne
  have hd : 0 < |μ₁ - μ₂| := abs_pos.2 (sub_ne_zero.2 hne)
  have hη : 0 < m * |μ₁ - μ₂| / 2 := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hη
  obtain ⟨q, hq0, hqlt⟩ := exists_between (lt_min hδ₁ hδ₂)
  obtain ⟨V₁, hV₁, b₁⟩ := H₁ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_left _ _)) rfl rfl
    rfl rfl rfl rfl
  obtain ⟨V₂, hV₂, b₂⟩ := H₂ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_right _ _)) rfl rfl
    rfl rfl rfl rfl
  have hS : ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor m (breitOut m q) 0) ⬝ᵥ
        (V₁ j 2 *ᵥ Dirac.spinor m (breitIn m q) 0) =
      ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor m (breitOut m q) 0) ⬝ᵥ
        (V₂ j 2 *ᵥ Dirac.spinor m (breitIn m q) 0) :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : j ≤ L := by simpa [Nat.lt_succ_iff] using hj
      have : V₁ j = V₂ j := funext fun μ => Matrix.ext fun a b =>
        tendsto_nhds_unique (hV₁ j hj' μ a b) (hV₂ j hj' μ a b)
      rw [this]
  rw [← hS] at b₂
  set T := ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor m (breitOut m q) 0) ⬝ᵥ
    (V₁ j 2 *ᵥ Dirac.spinor m (breitIn m q) 0)
  have h := (norm_sub_le (T - 2 * I * m * μ₂ * q) (T - 2 * I * m * μ₁ * q)).trans
    (add_le_add b₂ b₁)
  have e : T - 2 * I * m * μ₂ * q - (T - 2 * I * m * μ₁ * q) =
      I * ((2 * m * (μ₁ - μ₂) * q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_mul, abs_of_pos hm, abs_of_pos hq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have : 0 < m * |μ₁ - μ₂| * q := by positivity
  nlinarith

/-- The magnetic component of a vertex with form factors, `ū₊ V² u₊ = i e q (F₁ + F₂)`. -/
theorem breit_magnetic_vertex {e m : ℝ} (hm : 0 < m) {q : ℝ}
    {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {G : ℂ × ℂ}
    (hG : IsFormFactorPair e m (breitOut m q) (breitIn m q) V G) :
    Dirac.bar (Dirac.spinor m (breitOut m q) 0) ⬝ᵥ (V 2 *ᵥ Dirac.spinor m (breitIn m q) 0) =
      I * e * q * (G.1 + G.2) :=
  breit_magnetic hm (M := fun s' s μ => Dirac.bar (Dirac.spinor m (breitOut m q) s') ⬝ᵥ
    (V μ *ᵥ Dirac.spinor m (breitIn m q) s)) fun s' s μ =>
      hG μ _ _ (Dirac.slash_mulVec_spinor m _ (dot_breitIn q) s)
        (Dirac.bar_vecMul_slash m _ _ (Dirac.slash_mulVec_spinor m _ (dot_breitOut q) s'))

/-- **The moment of the vertex from its form factors.** -/
theorem isVertexResponseMomentThrough_of_tendsto {e b : ℝ} (hm : 0 < Φ.mass Φ.openLine)
    {V : ℕ → ℝ → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {G : ℕ → ℝ → ℂ × ℂ}
    (hV : ∀ j ≤ L, ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C)
      (2 * j + 1) (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) (V j q))
    (hG : ∀ j ≤ L, ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair e (Φ.mass Φ.openLine)
      (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) (V j q) (G j q))
    (hb : Tendsto (fun q => ∑ j ∈ Finset.range (L + 1), ((G j q).1 + (G j q).2)) (𝓝[>] 0)
      (𝓝 (b : ℂ))) :
    IsVertexResponseMomentThrough P Φ D L (e * b / (2 * Φ.mass Φ.openLine)) := by
  set m := Φ.mass Φ.openLine with hmdef
  intro η hη
  have hc : 0 < η / (|e| + 1) := by positivity
  have hb' := (Metric.tendsto_nhds.1 hb) _ hc
  have hj (Q : ℕ → ℝ → Prop) (h : ∀ j ≤ L, ∀ᶠ q in 𝓝[>] (0 : ℝ), Q j q) :
      ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ j ≤ L, Q j q :=
    ((Set.finite_Iic L).eventually_all (p := Q)).2 h
  obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1
    ((hj _ hV).and ((hj _ hG).and hb'))
  refine ⟨δ, hδ, fun q p' p hp' hp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_breit q hp' hp hp0' hp0 h1' h1 h2' h2 h3' h3
  obtain ⟨hVq, hGq, hbq⟩ := H ⟨hq, hqδ⟩
  refine ⟨fun j => V j q, hVq, ?_⟩
  have e0 : ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor m (breitOut m q) 0) ⬝ᵥ
      (V j q 2 *ᵥ Dirac.spinor m (breitIn m q) 0) =
      I * e * q * ∑ j ∈ Finset.range (L + 1), ((G j q).1 + (G j q).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => breit_magnetic_vertex hm
      (hGq j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 : I * e * q * (∑ j ∈ Finset.range (L + 1), ((G j q).1 + (G j q).2)) -
      2 * I * m * ((e * b / (2 * m) : ℝ) : ℂ) * q =
      I * e * q * ((∑ j ∈ Finset.range (L + 1), ((G j q).1 + (G j q).2)) - b) := by
    push_cast
    field_simp
  rw [e0, e1, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq]
  rw [dist_eq_norm] at hbq
  calc |e| * q * _ ≤ (|e| + 1) * q * (η / (|e| + 1)) := by
        gcongr
        linarith
    _ = η * q := by field_simp

end QED.GradedProof.Lande

end
