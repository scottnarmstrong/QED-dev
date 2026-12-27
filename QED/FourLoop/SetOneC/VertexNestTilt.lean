/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestRotate

/-!
# The value of an attached graph at tilted energies

The value of the attached graph is an absolutely convergent integral over all loop momenta at
tilted energies. The inner loops are integrated first. Their integral is holomorphic in the photon
energy, and at small real energies it is the value of the polarization graph.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.PowerCounting QED.TwoLoop QED.WickModel QED.Graded QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Bridge QED.ChainProof.SetALinkV QED.ChainProof.RepsIntBB
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop.Relabel QED.Integration.ThreeLoop
open QED.TwoLoop.Insertion (vertexChain)
open scoped Classical

attribute [-instance] QED.FourLoop.decidablePartner

/-! ### The outer factor -/

theorem outerC_cv (P : Params) (p' p : Vec) (μ i j : Fin 4) (k : Vec) (u v : Fin 4) :
    outerC P P.ε p' p μ i j (cv k) u v = outer P P.m μ i j (p' + k) (p + k) k u v := by
  simp only [outerC, outer, ← cv_add, ← cv_neg, epC_cv, phC_cv]

theorem differentiable_outerC (P : Params) {ε : ℝ} (p' p : Vec) (μ i j u v : Fin 4)
    {w : Fin 4 → ℂ} (h1 : NZ ε (cv p' + w)) (h2 : NZ ε (cv p + w)) (h3 : NZ ε w)
    (h4 : NZ ε (-w)) : DifferentiableAt ℂ (fun w => outerC P ε p' p μ i j w u v) w := by
  have entry (q : Vec) (hq : NZ ε (cv q + w)) (a b : Fin 4) :
      DifferentiableAt ℂ (fun w => epC P.m ε (cv q + w) a b) w := by
    simp only [epC, numC, slashC, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
      smul_eq_mul]
    refine DifferentiableAt.mul (DifferentiableAt.inv ((differentiable_denC P.m ε _).comp w
      (by fun_prop)) (hq P.m)) (by fun_prop)
  have ph (a b : Fin 4) : DifferentiableAt ℂ (fun w => phC P.mγ P.Λ ε w a b) w :=
    (((differentiable_denC _ ε w).inv (h3 _)).sub
      ((differentiable_denC _ ε w).inv (h3 _))).const_mul _
  have ph' (a b : Fin 4) : DifferentiableAt ℂ (fun w => phC P.mγ P.Λ ε (-w) a b) w := by
    refine DifferentiableAt.const_mul (DifferentiableAt.sub ?_ ?_) _ <;>
      exact ((differentiable_denC _ ε _).comp w (by fun_prop)).inv (h4 _)
  have e1 := entry p' h1
  have e2 := entry p h2
  simp only [outerC, vertexChain, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    smul_eq_mul]
  fun_prop

/-- The outer factor is holomorphic along the tilted energies. -/
theorem outer_tilt (P : Params) {ε s : ℝ} (hε : 0 < ε) (p' p : Vec) (hs1 : s * (p' 0) ^ 2 ≤ ε / 4)
    (hs2 : s * (p 0) ^ 2 ≤ ε / 4) (μ i j u v : Fin 4) {z : ℂ} (hz : z ∈ rotRect s) (t : ℝ)
    (y : Fin 3 → ℝ) :
    DifferentiableAt ℂ (fun w => outerC P ε p' p μ i j w u v) (mk (z * t) y) := by
  have h0 : s * (0 : ℝ) ^ 2 ≤ ε / 4 := by simp; positivity
  have e (q : Vec) : cv q + mk (z * t) y = mk (z * t + ((q 0 : ℝ) : ℂ)) (Fin.tail q + y) := by
    funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [cv]; ring
    · simp [cv, QED.ChainProof.RepsIntBB.mk, Fin.tail]
  refine differentiable_outerC P p' p μ i j u v ?_ ?_ (nz_rect hz hε h0 y t (by simp)) ?_
  · rw [e]; exact nz_rect hz hε hs1 _ t rfl
  · rw [e]; exact nz_rect hz hε hs2 _ t rfl
  · have e' : -mk (z * t) y = mk (z * ((-t : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) (-y) := by
      funext μ
      refine Fin.cases ?_ (fun j => ?_) μ
      · simp
      · simp [QED.ChainProof.RepsIntBB.mk]
    rw [e']
    exact nz_rect hz hε h0 _ _ rfl

/-! ### Splitting off the outer loop -/

theorem split_loops {L : ℕ} {K : Loops (L + 1) → ℂ} (h : Integrable K) :
    Integrable (fun k : Vec => ∫ q : Loops L, K (Fin.cons k q)) ∧
      ∫ ℓ, K ℓ = ∫ k : Vec, ∫ q : Loops L, K (Fin.cons k q) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (L + 1) => Vec) 0).symm
  have e : ∀ x : Vec × Loops L,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => Vec) 0).symm x =
        Fin.cons x.1 x.2 := fun x => by
    simp [MeasurableEquiv.piFinSuccAbove]
    rfl
  have hi := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  have hi' : Integrable (fun x : Vec × Loops L => K (Fin.cons x.1 x.2)) (volume.prod volume) :=
    hi.congr (.of_forall fun x => congrArg K (e x))
  refine ⟨hi'.integral_prod_left, ?_⟩
  rw [← hm.integral_comp (MeasurableEquiv.measurableEmbedding _) K]
  simp only [e]
  exact integral_prod _ hi'

/-- The integrand of the outer loop at tilted energies. -/
def tiltedKernel (P : Params) (ε : ℝ) (p' p : Vec) (μ i j : Fin 4) (s : ℝ)
    (H : ℂ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℂ) (k : Vec) : ℂ :=
  ∑ a, ∑ b, outerC P ε p' p μ i j (mk ((1 + (s : ℂ) * I) * k 0) (Fin.tail k)) a b *
    H ((1 + (s : ℂ) * I) * k 0) (Fin.tail k) a b

/-- **The outer loop around extended inner integrands**, at a tilt `s` that is admissible for the
whole integrand. -/
theorem nested_value {L : ℕ} (P : Params) (hε : 0 < P.ε) (p' p : Vec) {s : ℝ} (hs : 0 < s)
    (hs1 : s * (p' 0) ^ 2 ≤ P.ε / 4) (hs2 : s * (p 0) ^ 2 ≤ P.ε / 4) (μ i j : Fin 4)
    {f : Fin 4 → Fin 4 → Vec → Loops L → ℂ} {G : Fin 4 → Fin 4 → (Fin 4 → ℂ) → CLoops L → ℂ}
    (hG : ∀ u v, Continued s (f u v) (G u v))
    (hr : Rotates (L := L + 1) s fun ℓ => ∑ u, ∑ v,
      outer P P.m μ i j (p' + ℓ 0) (p + ℓ 0) (ℓ 0) u v * f u v (ℓ 0) (Fin.tail ℓ)) :
    let H := fun x y u v => (1 + (s : ℂ) * I) ^ L * ∫ q, G u v (mk x y) (tilted s q)
    Integrable (tiltedKernel P P.ε p' p μ i j s H) ∧
      jointEnergyFirstIntegral (L + 1) (fun ℓ => ∑ u, ∑ v,
        outer P P.m μ i j (p' + ℓ 0) (p + ℓ 0) (ℓ 0) u v * f u v (ℓ 0) (Fin.tail ℓ)) =
      (1 + (s : ℂ) * I) * ∫ k, tiltedKernel P P.ε p' p μ i j s H k := by
  intro H
  set z : ℂ := 1 + (s : ℂ) * I
  set K : CLoops (L + 1) → ℂ := fun w =>
    ∑ u, ∑ v, outerC P P.ε p' p μ i j (w 0) u v * G u v (w 0) (Fin.tail w)
  obtain ⟨hi, hv⟩ := eval hr hs (G := K) (fun ℓ => by
    simp only [K, outerC_cv]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← (hG u v).real]
    rfl) (fun v τ ζ hζ => by
      have hd (a b : Fin 4) : DifferentiableAt ℂ (fun w : CLoops (L + 1) =>
          outerC P P.ε p' p μ i j (w 0) a b * G a b (w 0) (Fin.tail w)) (tilt ζ τ v) := by
        have h1 := (hG a b).smooth ζ hζ (τ 0) 0 (by simp) (v 0) (Fin.tail τ) (Fin.tail v)
        rw [ofReal_zero, add_zero] at h1
        refine DifferentiableAt.mul ?_ ?_
        · exact DifferentiableAt.comp (g := fun w => outerC P P.ε p' p μ i j w a b)
            (f := fun w : CLoops (L + 1) => w 0) _
            (outer_tilt P hε p' p hs1 hs2 μ i j a b hζ (τ 0) (v 0)) (differentiableAt_apply _ _)
        · exact DifferentiableAt.comp (g := fun u : (Fin 4 → ℂ) × CLoops L => G a b u.1 u.2)
            (f := fun w : CLoops (L + 1) => (w 0, Fin.tail w)) _ h1
            ((differentiableAt_apply _ _).prodMk
              (differentiableAt_pi.2 fun r => differentiableAt_apply _ _))
      exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hd a b)
  obtain ⟨hi', hv'⟩ := split_loops hi
  have hk (k : Vec) : tiltedKernel P P.ε p' p μ i j s H k =
      z ^ L * ∫ q : Loops L, K (tilted s (Fin.cons k q)) := by
    have hx : z * k 0 ∈ tiltStrip s := ⟨k 0, 0, by simp, by simp [z]⟩
    have hint (a b : Fin 4) : Integrable fun q : Loops L =>
        outerC P P.ε p' p μ i j (mk (z * k 0) (Fin.tail k)) a b *
          G a b (mk (z * k 0) (Fin.tail k)) (tilted s q) :=
      ((hG a b).slice hs (Fin.tail k) hx).const_mul _
    have e (q : Loops L) : K (tilted s (Fin.cons k q)) = ∑ a, ∑ b,
        outerC P P.ε p' p μ i j (mk (z * k 0) (Fin.tail k)) a b *
          G a b (mk (z * k 0) (Fin.tail k)) (tilted s q) := rfl
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
    simp only [H]
    ring
  constructor
  · exact (hi'.const_mul (z ^ L)).congr (.of_forall fun k => (hk k).symm)
  · simp only [hk]
    rw [hv, hv', integral_const_mul, pow_succ']
    ring

end

end QED.FourLoop.DressedLoop.Nest

end
