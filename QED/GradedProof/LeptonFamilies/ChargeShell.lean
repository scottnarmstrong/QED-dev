/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.MassShell
public import QED.FourLoop.Roster.SourceCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The vertex of every lepton on its own mass shell

The limit `ε → 0⁺` of the vertex of the open lepton in the cone `VertexCone`: it exists
(`vertexLimit_tendsto`), it is Lorentz covariant (`vertexLimit_move`) and real
(`vertexLimit_sharp`). Without momentum transfer it is therefore a real multiple of `γ^μ` between
on-shell spinors, which is the charge condition up to one real number (`chargeData_exists`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Source
open QED.PowerCounting.RealForm
open QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.Numerical.Level QED.GradedProof QED.GradedProof.GEx2 QED.GradedProof.SE2Real
open QED.Minkowski (dot dot_eq)
open scoped Classical Matrix ComplexConjugate

namespace QED.LeptonFamilies

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The limit of the vertex of order `e^{2k+1}` of the open lepton. -/
def vertexLimit (k : ℕ) (p' p : Vec) (μ : Fin 4) : Mat :=
  Matrix.of fun i j => (1 / Complex.I) * limitPart P Φ D 1 1 (2 * k + 1)
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

variable {P Φ D} {rep : F → F} {k : ℕ} {p' p : Vec}

theorem vertexLimit_tendsto (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (h : VertexCone P Φ p' p) (μ i j : Fin 4) :
    Tendsto (fun ε => vertexPart {P with ε} Φ D Φ.openLine k p' p μ i j) (𝓝[>] 0)
      (𝓝 (vertexLimit P Φ D k p' p μ i j)) := by
  refine Tendsto.const_mul _ (limitPart_tendsto fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega)) (.of_one hc (by decide))
    (hA.vertex_clear hc h)

theorem VertexCone.scale (h : VertexCone P Φ p' p) (hA : Admissible P Φ rep) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : VertexCone P Φ (t • p') (t • p) := by
  have hr := hA.lightRadius_pos
  have hm := hA.reach_pos
  refine ⟨safe_scale h.1 hm ht, safe_scale h.2.1 hm ht, ?_⟩
  rw [← smul_sub]
  exact safe_scale h.2.2 (by positivity) ht

variable {M : RealMat} {S T : Mat}

omit [Fintype F] [DecidableEq F] in
theorem VertexCone.move (h : VertexCone P Φ p' p) (hM : Orth M) :
    VertexCone P Φ (M *ᵥ p') (M *ᵥ p) := by
  unfold Orth at hM
  simpa only [VertexCone, ← Matrix.mulVec_sub, hM] using h

theorem Admissible.vertex_ray (hA : Admissible P Φ rep) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} (hc : IsOnePI C) (h : VertexCone P Φ p' p) :
    RayClear P Φ C (fun _ => p') (fun _ => p) (fun _ => p' - p) := by
  intro t ht
  simpa only [Pi.smul_def, smul_sub] using hA.vertex_clear hc (h.scale hA ht)

theorem act_const (M : RealMat) (p : Vec) : act M (fun _ : Fin 1 => p) = fun _ => M *ᵥ p := rfl

/-- **Lorentz covariance of the vertex.** -/
theorem vertexLimit_move (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (h : IsSpinLift M S T) (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    S * vertexLimit P Φ D k (M *ᵥ p') (M *ᵥ p) μ * T = vecAct M (vertexLimit P Φ D k p' p) μ := by
  have he : vertexLimit P Φ D k (M *ᵥ p') (M *ᵥ p) μ =
      T * vecAct M (vertexLimit P Φ D k p' p) μ * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := covariant_scale (1 / Complex.I) (limitPart_covariant (P := P) (Φ := Φ) (D := D)
      (K := 2 * k + 1) (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p)
      (po' := fun _ => M *ᵥ p') (pi' := fun _ => M *ᵥ p) (q' := fun _ => M *ᵥ p' - M *ᵥ p)
      (M := M) (S := S) (T := T)
      fun C g hg hc => by
        have ht := hA.vertex_ray hc (hr.move (spin_orth h))
        have hh := limitValue_covariant hA (hD.blocked (C := C) (g := g) (by omega))
          (.of_one hc (by decide)) h (hA.vertex_ray hc hr)
          (by simpa only [act_const, Matrix.mulVec_sub] using ht)
        intro e
        simpa only [act_const, Matrix.mulVec_sub] using hh e) (embed (i, j, μ))
    rw [← embed.sum_comp] at hv
    simp only [Fintype.sum_prod_type, embed_action] at hv
    change vertexLimit P Φ D k (M *ᵥ p') (M *ᵥ p) μ i j = ∑ α, ∑ β, ∑ ν,
      T i α * S β j * (M μ ν : ℂ) * vertexLimit P Φ D k p' p ν α β at hv
    rw [hv]
    simp only [vecAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

/-- **Reality of the vertex.** -/
theorem vertexLimit_sharp (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    sharp (vertexLimit P Φ D k p' p μ) = vertexLimit P Φ D k p' p μ := by
  have hx := Skew.normalize (limitPart_skew (P := P) (Φ := Φ) (D := D) (K := 2 * k + 1)
    (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p) fun C g hg hc =>
      limitValue_conj hA (hD.blocked (C := C) (g := g) (by omega)) (.of_one hc (by decide))
        (hA.vertex_ray hc hr))
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i, j, μ))
  unfold transform RealForm.mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type, embed_action] at he
  exact (vertex_sum (vertexLimit P Φ D k p' p) μ i j).symm.trans he

/-! ### The charge condition -/

/-- **Charge condition of the open lepton**: without momentum transfer the vertex of order
`e^{2k+1}` is a real multiple of `γ^μ` between spinors on the mass shell. -/
theorem openCharge_exists (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) :
    ∃ c, ChargeData P Φ D k Φ.openLine c := by
  have hM := hA.mass_pos Φ.openLine
  have hcone {p : Vec} (hp : dot p p = -Φ.mass Φ.openLine ^ 2) : VertexCone P Φ p p :=
    hA.vertex_shell hp hp (by simp [dot_eq])
  obtain ⟨z, hz⟩ := V5Zero.Dirac.exists_sandwich_eq_of_cov hM
    (fun p μ => vertexLimit P Φ D k p p μ)
    fun L S T h p hp _ _ μ => vertexLimit_move hA hD h (hcone hp) μ
  have hv : OnShell (Φ.mass Φ.openLine) (fun p μ => vertexLimit P Φ D k p p μ) z := by
    intro p hp ht μ
    rw [sameSpin_iff hM hp hp]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hz p hp ht μ
  have hr : conj z = z := by
    rw [← temporal_eq hM hv]
    have hs := vertexLimit_sharp hA hD (hcone (rest_dot (Φ.mass Φ.openLine))) 0
    simp only [Source.temporal, map_div₀, ← trace_sharp, sharp_mul, hs, massProj, sharp_sub,
      sharp_smul, sharp_slash, sharp_one, map_mul, map_pow, Complex.conj_ofReal,
      show conj (8 : ℂ) = 8 by exact map_ofNat _ _]
  obtain ⟨c, hc⟩ := Complex.conj_eq_iff_real.mp hr
  refine ⟨c, fun p hp ht μ u w hu hw => ?_⟩
  rw [← hc, ← hz p hp ht μ u w hu hw]
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    (vertexLimit_tendsto hA hD (hcone hp) μ i j).mul_const (u j)).const_mul (w i)

/-- **Charge condition of every lepton `f`.** -/
theorem chargeData_exists (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) (f : F) :
    ∃ c, ChargeData P Φ D k f c := openCharge_exists (hA.at f) hD

end

end QED.LeptonFamilies

end
