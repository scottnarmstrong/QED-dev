/-
Released under Apache 2.0.
Portions adapted from QED/Frozen/Graded/SelectedPart.lean and QED/Frozen/Graded/FamilyVertex.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.BendOnShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full order-nine vertex has a prescription limit at fixed regulator masses
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}

/-- The sum in the frozen `selectedPart` of QED-dev, retaining the signs and
factorials and inserting the absolutely convergent zero-prescription integrals. -/
def selected0 (P : Params) (D : Ct) (nf na : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * value0 P D C g po pi q a b μ

theorem selected_pass {D : Ct}
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    {K : ℕ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
      Tendsto (fun ε => Graded.contractionValue {P with ε} (OrderNine.flavors P) D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (value0 P D C g po pi q a b μ))) :
    Tendsto (fun ε => selectedPart {P with ε} (OrderNine.flavors P) D nf na Sel K po pi q a b μ)
      (𝓝[>] 0) (𝓝 (selected0 P D nf na Sel K po pi q a b μ)) := by
  unfold selectedPart selected0
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

def vertex0 (P : Params) (D : Ct)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (p' p : Vec) : OrderNine.Vertex := fun μ =>
  Matrix.of fun i j => (1 / I) * selected0 P D 1 1 Sel K (fun _ => p') (fun _ => p)
    (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ)

variable {D : Ct} {p' p : Vec}

theorem family_pass (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : Nearby P.m (interval P 9) p' p) :
    IsFamilyVertexLimit P (OrderNine.flavors P) D Sel K p' p (vertex0 P D Sel K p' p) := by
  intro μ i j
  unfold familyVertex vertex0
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (selected_pass Sel ?_)
  intro N κ C g hg hc
  exact contraction hp hd (hh C g hg hc) (hg.le.trans hk) hs i j μ

def total0 (P : Params) (D : Ct) (p' p : Vec) :=
  vertex0 P D (fun C _ => IsOnePI C) 9 p' p

theorem ninth_limit (hp : Regulated P) (hd : OrderNine.lower P D)
    (hs : Nearby P.m (interval P 9) p' p) :
    OrderNine.limit P D p' p (total0 P D p' p) :=
  family_pass hp hd (fun C _ => IsOnePI C) le_rfl (fun _ _ _ h => h) hs

theorem all_prescriptions (hp : Regulated P) :
    ∃ Q > 0, ∀ D, through P D → ∀ p' p, shell P.m Q p' p →
      OrderNine.limit P D p' p (total0 P D p' p) :=
  ⟨interval P 9,interval_pos hp (by decide),fun _ hd _ _ hs =>
    ninth_limit hp hd.lower (.of_shell hs)⟩

end
end QED.PowerCounting
end
