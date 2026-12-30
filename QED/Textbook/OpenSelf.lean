/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenIntegral
public import QED.Textbook.EnergySums
public import QED.Textbook.InsertStatement
public import QED.GradedProof.LeptonFamilies.MassShell

/-! # The derivative of the self-energy from the differentiated imaginary-energy integrals -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies QED.TwoLoop.Routing
open QED.ChainProof.RepsIntBB QED.GradedProof.X0
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

/-- The derivative density of one self-energy graph in the direction of a real
four-vector. The contour displacement is chosen at the base momentum and kept fixed. -/
def selfDerivativeDensity (P : Params) (D : Ct) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 0 κ) (g : Grading κ) (p v : Vec) (a b : Fin 4) :
    Loops (n C) → ℂ :=
  tangent (fun t x => imaginaryDensity P D C g
    (![p + t • v], ![p + t • v], ![]) ![a] ![b] ![]
    (energyOffset P C (![p], ![p], ![])) x)

/-- The sum of the integrals of the derivative densities of the self-energy graphs,
with their frozen factorials, fermion signs, and Wick Jacobians. -/
def selfDerivative (P : Params) (D : Ct) (j : ℕ) (p v : Vec) (a b : Fin 4) : ℂ :=
  (1 / I) * QED.Textbook.Insertion.weightedSum 1 0 (2*j) (fun C _ => IsOnePI C)
    (fun C g => I ^ n C * ∫ x, selfDerivativeDensity P D C g p v a b x)

private theorem selfDerivative_graph {P : Params} {D : Ct} {N j : ℕ}
    {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ} {g : Grading κ}
    (hp : Regulated P) (hb : BlockedBelow D leptonRep j) (hc : IsOnePI C)
    (hg : gradedOrder κ g = 2*j) {p : Vec}
    (hr : -(P.m + lightRadius P)^2 < Minkowski.dot p p) (v : Vec) (a b : Fin 4) :
    Integrable (selfDerivativeDensity P D C g p v a b) ∧
      HasDerivAt (fun t : ℝ => limitValue P (electronFlavors P) D C g
        ![p+t • v] ![p+t • v] ![] ![a] ![b] ![])
        (I ^ n C * ∫ x, selfDerivativeDensity P D C g p v a b x) 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hr' : (![p], ![p], ![]) ∈ momentumRegion P 1 0 := by
    simpa [momentumRegion] using hr
  have hθ := energyOffset_ok (region_offsets hp hc (.inr (.inl ⟨rfl,rfl⟩)) hr')
  have ht := (energyOffsetsOK_iff hp).1 hθ
  have hpath : ExternalCurve (fun t => ![p+t • v]) (fun t => ![p+t • v])
      (fun _ => (![] : Fin 0 → Vec)) := (Curve.linear p v).self_path
  have hclear : LineClear P (electronFlavors P) ![p+(0:ℝ) • v] ![p+(0:ℝ) • v] ![] C
      (energyOffset P C (![p], ![p], ![])) := by
    simpa only [zero_smul, add_zero] using ht
  have hblk : Blocked (electronFlavors P) D g leptonRep C :=
    hb.blocked (by omega)
  have h := limitValue_imaginary_derivative P ![a] ![b] ![] hA.toBlocks
    hblk (External.of_one hc (by decide)) hclear hpath
  exact h

/-- Every contributing self-energy derivative density is absolutely integrable at
subthreshold momentum, and the directional derivative of the full self-energy equals
the signed sum of these integrals. This holds at every order with common counterterms
within the regulator block. -/
theorem selfLimit_derivative_integral {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j) {p : Vec}
    (hr : -(P.m + lightRadius P)^2 < Minkowski.dot p p) (v : Vec) (a b : Fin 4) :
    (∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ),
      IsOnePI C → gradedOrder κ g = 2*j → Integrable (selfDerivativeDensity P D C g p v a b)) ∧
    HasDerivAt (fun t : ℝ => selfLimit P (electronFlavors P) D j (p+t • v) a b)
      (selfDerivative P D j p v a b) 0 := by
  refine ⟨fun C g hc hg => (selfDerivative_graph hp hb hc hg hr v a b).1, ?_⟩
  unfold selfLimit limitPart selfDerivative QED.Textbook.Insertion.weightedSum
  simp only [Matrix.of_apply]
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun N _ =>
    HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun κ _ =>
      HasDerivAt.fun_sum fun g hg => HasDerivAt.fun_sum fun C hc =>
        HasDerivAt.const_mul _ ?_))
  exact (selfDerivative_graph hp hb (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hg).2
    hr v a b).2

end

end QED.GradedProof.Bridge

end
