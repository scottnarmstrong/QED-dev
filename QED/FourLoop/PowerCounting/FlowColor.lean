/-
Released under Apache 2.0.
Portions adapted from QED/Frozen/Graded/RegulatedAmplitude.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.FlowMoments
public import QED.Frozen.Graded.RegulatedAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The preserved flavor sum has precisely one independent choice per closed loop
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded
open scoped Classical
variable {F : Type} (Φ : Lepton.Flavors F)

abbrev Color (C : Contraction nf na κ) (F : Type) := ClosedLoop C → F

def coloring (x : Color C F) : Flavoring F κ :=
  fun t => (tag C (.inr t)).elim Φ.openLine x

def sample (C : Contraction nf na κ) (φ : Flavoring F κ) : Color C F :=
  fun z => fermionFlavor Φ φ z.1.out

theorem use_color (x : Color C F) (a : SpinEnds C) :
    fermionFlavor Φ (coloring Φ x) a = (tag C a).elim Φ.openLine x := by
  cases a with
  | inl i => rw [tag_open];rfl
  | inr t => rfl

theorem valid (x : Color C F) : Preserves Φ C (coloring Φ x) := by
  intro a
  rw [use_color,use_color,tag_around]

theorem read_color (x : Color C F) : sample Φ C (coloring Φ x) = x := by
  funext z
  rw [sample,use_color,tag_rep];rfl

theorem restore_color {φ : Flavoring F κ} (h : Preserves Φ C φ) :
    coloring Φ (sample Φ C φ) = φ := by
  funext t
  exact (by_tag (fermionFlavor Φ φ) h Φ.openLine (fun i => rfl) (.inr t)).symm

theorem weight (C : Contraction nf na κ) (φ : Flavoring F κ) :
    loopWeight Φ C φ = ∏ z, Φ.coeff (sample Φ C φ z) := rfl

variable [Fintype F]

theorem color_sum (C : Contraction nf na κ) (G : Flavoring F κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) * G φ =
      ∑ x : Color C F, (∏ z, (Φ.coeff (x z):ℂ)) * G (coloring Φ x) := by
  refine Finset.sum_nbij' (sample Φ C) (coloring Φ)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid Φ x⟩)
    (fun _ h => restore_color Φ (Finset.mem_filter.mp h).2)
    (fun x _ => read_color Φ x) (fun φ h => ?_)
  rw [restore_color Φ (Finset.mem_filter.mp h).2,weight,Complex.ofReal_prod]

def labelFactor (e : ℕ) (x : F) (k : F → ℂ) :=
  (Φ.mass x:ℂ)^e * k x

def pool (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F) :=
  ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) *
    ∏ f, labelFactor Φ (e f) (φ f.1) (k f)

def massFactor (ε : ℝ) (e : ℕ) (x : F) (k : Vec) :=
  (Φ.mass x:ℂ)^e * dProd ε [Φ.mass x] k

def weighted (ε : ℝ) (e : FermionLine C → ℕ) (k : FermionLine C → Vec) :=
  ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) *
    ∏ f, massFactor Φ ε (e f) (φ f.1) (k f)

end
end QED.PowerCounting
end
