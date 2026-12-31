module

public import QED.FourLoop.MuonTau.ShellShares.Affine
public import QED.GradedProof.LeptonFamilies.Joint

/-! Localize lepton-family limits to selected sums of graphs. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction fermionSign)
open Graded PowerCounting PowerCounting.Plane PowerCounting.Joint LeptonFamilies
open Dirac TwoLoop.LimitCovariance TwoLoop.ReflCovariance
open PowerCounting.Frame PowerCounting.RealForm OneLoop
open ChainProof.RepsIntBB
open TwoLoop.Routing
open Shares (Selection)

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]
variable {nf na : ℕ} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {K : ℕ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
variable (Sel : Selection nf na)

/-- A finite sum of the graphwise prescription limits with the supplied selection. -/
def selectedLimit (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (Sel : Selection nf na) (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * limitValue P Φ D C g po pi q a b μ

theorem selectedLimit_tendsto
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Tendsto (fun ε => contractionValue {P with ε} Φ D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po pi q a b μ))) :
    Tendsto (fun ε => selectedPart {P with ε} Φ D nf na Sel K po pi q a b μ)
      (𝓝[>] 0) (𝓝 (selectedLimit P Φ D Sel K po pi q a b μ)) := by
  unfold selectedPart selectedLimit
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimit_covariant {po' pi' : Fin nf → Vec} {q' : Fin na → Vec}
    {M : RealMat} {S T : Mat}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Covariant M S T (fun e => limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2)
        (fun e => limitValue P Φ D C g po' pi' q' e.1 e.2.1 e.2.2)) :
    Covariant M S T (fun e => selectedLimit P Φ D Sel K po pi q e.1 e.2.1 e.2.2)
      (fun e => selectedLimit P Φ D Sel K po' pi' q' e.1 e.2.1 e.2.2) := by
  unfold selectedLimit
  refine covariant_sum _ fun N _ => covariant_scale _ ?_
  refine covariant_sum _ fun κ _ => covariant_sum _ fun g hg => covariant_sum _ fun C hc =>
    covariant_scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimit_skew
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → Skew (LeptonFamilies.entries P Φ D C g po pi q)) :
    Skew (fun e : Pins nf na => selectedLimit P Φ D Sel K po pi q e.1 e.2.1 e.2.2) := by
  unfold selectedLimit
  refine Skew.sum _ _ fun N _ => Skew.mul _ (by rw [map_inv₀, map_natCast]) ?_
  refine Skew.sum _ _ fun κ _ => Skew.sum _ _ fun g hg =>
    Skew.sum _ _ fun C hc => Skew.mul _ (by rw [map_intCast]) ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimit_analytic {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      AnalyticAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0) :
    AnalyticAt ℝ (fun t => selectedLimit P Φ D Sel K (po t) (pi t) (q t) a b μ) 0 := by
  unfold selectedLimit
  have sum_analytic {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
      (h : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) :
      AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) 0 := by
    simpa only [Finset.sum_fn] using s.analyticAt_sum h
  refine sum_analytic _ _ fun N _ => analyticAt_const.mul ?_
  refine sum_analytic _ _ fun κ _ => sum_analytic _ _ fun g hg =>
    sum_analytic _ _ fun C hc => analyticAt_const.mul ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

omit [DecidableEq F] in
theorem selectedLimit_differentiable {r : ℕ}
    {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      DifferentiableAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0) :
    DifferentiableAt ℝ (fun t => selectedLimit P Φ D Sel K (po t) (pi t) (q t) a b μ) 0 := by
  unfold selectedLimit
  refine DifferentiableAt.fun_sum fun N _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun g hg =>
    DifferentiableAt.fun_sum fun C hc => DifferentiableAt.const_mul ?_ _
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

end
end QED.FourLoop.MuonTau

end
