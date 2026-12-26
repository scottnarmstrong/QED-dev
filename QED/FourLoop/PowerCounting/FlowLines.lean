/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from QED/ChainProof/SetALinkIntVRot.lean at general loop count.
-/
module

public import QED.FourLoop.PowerCounting.FlowLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotating a product with two power bounds
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
variable {L : ℕ}
variable {ι : Type*} [Fintype ι]

/-- The complex line integrand. -/
noncomputable def lineG (Nc : ι → (Fin 4 → ℂ) → ℂ) (a : ι → Fin L → ℤ) (q : ι → Fin 4 → ℝ)
    (ms : ι → List ℝ) (ε : ℝ) (z : ℂ) (w : Fin L → Fin 4 → ℂ) : ℂ :=
  z * ∏ i, (Nc i (lc (a i) (q i) w) * dProdC ε (ms i) (lc (a i) (q i) w))

theorem differentiableAt_lineG {Nc : ι → (Fin 4 → ℂ) → ℂ} (hNc : ∀ i, Differentiable ℂ (Nc i))
    (a : ι → Fin L → ℤ) (q : ι → Fin 4 → ℝ) (ms : ι → List ℝ) (ε : ℝ) (z : ℂ)
    {w : Fin L → Fin 4 → ℂ} (hw : ∀ i M, denC M ε (lc (a i) (q i) w) ≠ 0) :
    DifferentiableAt ℂ (lineG Nc a q ms ε z) w := by
  classical
  unfold lineG
  refine DifferentiableAt.const_mul ?_ z
  have hi : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℂ
      (fun w => Nc i (lc (a i) (q i) w) * dProdC ε (ms i) (lc (a i) (q i) w)) w :=
    fun i _ => (((hNc i) _).comp w (differentiable_lc _ _ w)).mul
      ((differentiableAt_dProdC ε (ms i) (hw i)).comp w (differentiable_lc _ _ w))
  exact (HasFDerivAt.finsetProd fun i hu => (hi i hu).hasFDerivAt).differentiableAt

theorem lineG_cv {N : ι → (Fin 4 → ℝ) → ℂ} {Nc : ι → (Fin 4 → ℂ) → ℂ}
    (hNc : ∀ i k, Nc i (cv k) = N i k) (a : ι → Fin L → ℤ) (q : ι → Fin 4 → ℝ)
    (ms : ι → List ℝ) (ε : ℝ) (z : ℂ) (ℓ : Fin L → Fin 4 → ℝ) :
    lineG Nc a q ms ε z (fun s => cv (ℓ s)) =
      z * ∏ i, (N i (momentum (a i) (q i) ℓ) * dProd ε (ms i) (momentum (a i) (q i) ℓ)) := by
  simp only [lineG, lc_cv, hNc, dProdC_cv]

/-- Bounding `lineG` factor by factor. -/
theorem norm_lineG_le {Nc : ι → (Fin 4 → ℂ) → ℂ} (a : ι → Fin L → ℤ) (q : ι → Fin 4 → ℝ)
    (ms : ι → List ℝ) (ε : ℝ) (z : ℂ) (w : Fin L → Fin 4 → ℂ) (K u : ι → ℝ)
    (hb : ∀ i, ‖Nc i (lc (a i) (q i) w) * dProdC ε (ms i) (lc (a i) (q i) w)‖ ≤ K i * u i) :
    ‖lineG Nc a q ms ε z w‖ ≤ (‖z‖ * ∏ i, K i) * ∏ i, u i := by
  unfold lineG
  rw [norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    fun i _ => hb i) (norm_nonneg _)


def factorBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → Fin L → ℤ) (e : ι → ℕ) (ℓ : Fin L → E) : ℝ :=
  ∏ i, (nu (reading (a i) ℓ) ^ e i)⁻¹

def width (ε : ℝ) (q : ι → Fin 4 → ℝ) := min 1 (ε / (4 * (1 + ∑ i, (q i 0) ^ 2)))

theorem width_pos {ε : ℝ} (h : 0 < ε) (q : ι → Fin 4 → ℝ) : 0 < width ε q :=
  lt_min one_pos (by positivity)

theorem lines (a : ι → Fin L → ℤ) (q : ι → Fin 4 → ℝ) (ms : ι → List ℝ) (d : ι → ℕ)
    (N : ι → (Fin 4 → ℝ) → ℂ) (hN : ∀ i, AffPoly (d i) (N i))
    (hd : ∀ i, d i ≤ 2 * (ms i).length)
    (h₁ : Integrable (factorBound (E:=ℝ) a (fun i => 2*(ms i).length-d i)))
    (h₄ : Integrable (factorBound (E:=Fin 4 → ℝ) a (fun i => 2*(ms i).length-d i)))
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hsh : s < width ε q) (z : ℂ) :
    Rotates s fun ℓ =>
      z * ∏ i, (N i (momentum (a i) (q i) ℓ) * dProd ε (ms i) (momentum (a i) (q i) ℓ)) := by
  classical
  choose Nc hNc using fun i => QED.ChainProof.SetALinkV.AffPoly.exists_cx (hN i)
  choose C hC0 hCb using fun i => (hNc i).2.2
  have e1 : (fun ℓ : Fin L → Fin 4 → ℝ =>
      z * ∏ i, (N i (momentum (a i) (q i) ℓ) * dProd ε (ms i) (momentum (a i) (q i) ℓ))) =
      fun ℓ => lineG Nc a q ms ε z fun s => cv (ℓ s) := by
    funext ℓ
    rw [lineG_cv (fun i => (hNc i).1)]
  rw [e1]
  have hh0 := width_pos hε q
  have hh1 : width ε q ≤ 1 := min_le_left _ _
  have hfac : ∀ i z' τ v, lc (a i) (q i) (tilt z' τ v) =
      mk (z' * ((∑ s, (a i s : ℝ) * τ s : ℝ) : ℂ) + ((q i 0 : ℝ) : ℂ))
        (∑ s, (a i s : ℝ) • v s + Fin.tail (q i)) := fun i z' τ v => lc_tilt _ _ _ _ _
  choose K hK0 hK using fun i => norm_factor_rot (hC0 i) (hCb i) (ms i) (hd i) hs
    (hsh.le.trans hh1) hε (sq_le_shift q hε hsh.le i) (Fin.tail (q i))
  refine jef_of_rot (lineG Nc a q ms ε z) hh0 hs hsh
    (fun v τ z' hz => differentiableAt_lineG (fun i => (hNc i).2.1) a q ms ε z fun i M => by
      rw [hfac]
      exact nz_rect hz hε (sq_le_shift q hε (x:=width ε q) le_rfl i) _ _ rfl M)
    h₁ (fun v => ?_)
    (h₄.const_mul (‖z‖ * ∏ i, K i)) (fun ℓ => ?_)
  · choose K hK0 hK using fun i => norm_factor_rect (hC0 i) (hCb i) (ms i) (hd i) hh1 hε
      (sq_le_shift q hε (x:=width ε q) le_rfl i) (∑ s, (a i s : ℝ) • v s + Fin.tail (q i))
    refine ⟨‖z‖ * ∏ i, K i, fun z' hz τ => ?_⟩
    unfold factorBound
    refine norm_lineG_le a q ms ε z _ K _ fun i => ?_
    rw [hfac]
    refine (hK i z' hz _).trans (le_of_eq ?_)
    simp only [nu, reading_real, Real.norm_eq_abs]
  · unfold factorBound
    refine norm_lineG_le a q ms ε z _ K _ fun i => ?_
    rw [hfac]
    refine (hK i _ (∑ s, (a i s : ℝ) • Fin.tail (ℓ s))).trans (le_of_eq ?_)
    simp only [nu, reading_cons]

end
end QED.PowerCounting
end
