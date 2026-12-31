module

public import QED.GradedProof.LeptonFamilies.Joint

/-! The finite sum of contour limits for a graded selection of graphs. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane
open QED.PowerCounting.Joint QED.Dirac QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetALinkV
open scoped Classical Matrix

namespace QED.LeptonFamilies

noncomputable section

variable {nf na : ℕ} {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {K : ℕ} {rep : F → F}
variable {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction nf na κ → Grading κ → Prop}

/-- Sum the contour limits with the weights of the selected graded part. -/
def selectedLimitPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (nf na : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * limitValue P Φ D C g po pi q a b μ

theorem selectedLimitPart_tendsto {po pi : Fin nf → Vec} {q : Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po pi q a b μ))) :
    Tendsto (fun ε => selectedPart {P with ε} Φ D nf na Sel K po pi q a b μ)
      (𝓝[>] 0) (𝓝 (selectedLimitPart P Φ D nf na Sel K po pi q a b μ)) := by
  unfold selectedPart selectedLimitPart
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimitPart_differentiable {r : ℕ}
    {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      DifferentiableAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0) :
    DifferentiableAt ℝ (fun t => selectedLimitPart P Φ D nf na Sel K (po t) (pi t) (q t) a b μ) 0 := by
  unfold selectedLimitPart
  refine DifferentiableAt.fun_sum fun n _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun g hg =>
    DifferentiableAt.fun_sum fun C hc => DifferentiableAt.const_mul ?_ _
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimitPart_covariant {M : RealMat} {S T : Mat}
    {po pi po' pi' : Fin nf → Vec} {q q' : Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Covariant M S T (fun e => limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2)
        (fun e => limitValue P Φ D C g po' pi' q' e.1 e.2.1 e.2.2)) :
    Covariant M S T (fun e => selectedLimitPart P Φ D nf na Sel K po pi q e.1 e.2.1 e.2.2)
      (fun e => selectedLimitPart P Φ D nf na Sel K po' pi' q' e.1 e.2.1 e.2.2) := by
  unfold selectedLimitPart
  refine covariant_sum _ fun N _ => covariant_scale _ ?_
  refine covariant_sum _ fun κ _ => covariant_sum _ fun g hg => covariant_sum _ fun C hc =>
    covariant_scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

section Vertex

variable {V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction 1 1 κ → Grading κ → Prop}

/-- The selected vertex constructed from the summed contour limits. -/
def selectedConeVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (p' p : Vec) (μ : Fin 4) : Mat :=
  Matrix.of fun i j => (1 / Complex.I) * selectedLimitPart P Φ D 1 1 V K
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

variable (hA : Admissible P Φ rep)
variable (hV : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
  gradedOrder κ g = K → V C g → IsOnePI C ∧ Blocked Φ D g rep C)

include hA hV

theorem selectedConeVertex_limit {p' p : Vec} (h : VertexCone P Φ p' p) :
    IsFamilyVertexLimit P Φ D V K p' p (selectedConeVertex P Φ D V K p' p) := by
  intro μ i j
  refine Tendsto.const_mul _ (selectedLimitPart_tendsto fun C g hg hc => ?_)
  obtain ⟨ho, hb⟩ := hV C g hg hc
  exact limitValue_tendsto _ _ _ hA.toBlocks hb (.of_one ho (by decide))
    (hA.vertex_clear ho h)

theorem selectedConeVertex_differentiable {x : Data 2} (h : VertexCone P Φ (x 0) (x 1))
    (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Data 2 => selectedConeVertex P Φ D V K (y 0) (y 1) μ i j) x := by
  apply Joint.translate
  unfold selectedConeVertex
  simp only [Matrix.of_apply]
  refine DifferentiableAt.const_mul (selectedLimitPart_differentiable fun C g hg hc => ?_) _
  obtain ⟨ho, hb⟩ := hV C g hg hc
  exact limitValue_differentiable _ _ _ hA.toBlocks hb (.of_one ho (by decide))
    (by simpa using hA.vertex_clear ho h)
    (((Chart.const (x 0)).add (Chart.port 0)).vertex_path ((Chart.const (x 1)).add (Chart.port 1)))

/-- Lorentz covariance for a selection, using the clear rays for each graph. -/
theorem selectedConeVertex_move {p' p : Vec} {M : RealMat} {S T : Mat}
    (h : IsSpinLift M S T) (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    S * selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (selectedConeVertex P Φ D V K p' p) μ := by
  have he : selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ =
      T * vecAct M (selectedConeVertex P Φ D V K p' p) μ * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := covariant_scale (1 / Complex.I) (selectedLimitPart_covariant
      (P := P) (Φ := Φ) (D := D) (Sel := V) (K := K)
      (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p)
      (po' := fun _ => M *ᵥ p') (pi' := fun _ => M *ᵥ p) (q' := fun _ => M *ᵥ p' - M *ᵥ p)
      (M := M) (S := S) (T := T)
      fun C g hg hc => by
        obtain ⟨ho, hb⟩ := hV C g hg hc
        have ht := hA.vertex_ray ho (hr.move (spin_orth h))
        have hh := limitValue_covariant hA hb
          (.of_one ho (by decide)) h (hA.vertex_ray ho hr)
          (by simpa only [act_const, Matrix.mulVec_sub] using ht)
        intro e
        simpa only [act_const, Matrix.mulVec_sub] using hh e) (embed (i, j, μ))
    rw [← embed.sum_comp] at hv
    simp only [Fintype.sum_prod_type, embed_action] at hv
    change selectedConeVertex P Φ D V K (M *ᵥ p') (M *ᵥ p) μ i j = ∑ α, ∑ β, ∑ ν,
      T i α * S β j * (M μ ν : ℂ) * selectedConeVertex P Φ D V K p' p ν α β at hv
    rw [hv]
    simp only [vecAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

end Vertex
end
end QED.LeptonFamilies

end
