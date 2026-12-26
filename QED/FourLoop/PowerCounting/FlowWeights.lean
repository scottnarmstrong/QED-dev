/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The flavor combination factors into independent mass sums before integration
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

abbrev Path (C : Contraction nf na κ) := {f : FermionLine C // cycleOf f = none}

def degree (e : FermionLine C → ℕ) (z : ClosedLoop C) := ∑ i : Circuit z, e i.1

theorem split_prod {M : Type} [CommMonoid M] (g : FermionLine C → M) :
    ∏ f, g f = (∏ i : Path C, g i.1) * ∏ z : ClosedLoop C, ∏ i : Circuit z, g i.1 := by
  rw [← Fintype.prod_fiberwise cycleOf g,Fintype.prod_option]

def fixed (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F) :=
  ∏ i : Path C, labelFactor Φ (e i.1) Φ.openLine (k i.1)

def sector (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F)
    (z : ClosedLoop C) (x : F) :=
  (Φ.coeff x:ℂ) * ∏ i : Circuit z, labelFactor Φ (e i.1) x (k i.1)

theorem part (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F)
    (x : Color C F) :
    (∏ z, (Φ.coeff (x z):ℂ)) * ∏ f, labelFactor Φ (e f) (coloring Φ x f.1) (k f) =
      fixed Φ e k * ∏ z, sector Φ e k z (x z) := by
  have hc (f : FermionLine C) : coloring Φ x f.1 = (cycleOf f).elim Φ.openLine x := rfl
  rw [split_prod (C:=C) (fun f => labelFactor Φ (e f) (coloring Φ x f.1) (k f)),mul_left_comm,
    fixed]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [hc,i.2];rfl
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [hc,i.2];rfl

variable [Fintype F]
theorem each_value (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F)
    (z : ClosedLoop C) :
    ∑ x, sector Φ e k z x =
      loop Φ.mass Φ.coeff (degree e z) (fun i : Circuit z => k i.1) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold sector labelFactor degree
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_assoc]

theorem cycles (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F) :
    pool Φ e k = fixed Φ e k *
      ∏ z : ClosedLoop C, loop Φ.mass Φ.coeff (degree e z) (fun i : Circuit z => k i.1) := by
  rw [pool,color_sum Φ C (fun φ => ∏ f, labelFactor Φ (e f) (φ f.1) (k f))]
  simp only [part,← Finset.mul_sum,← each_value Φ e k, Fintype.prod_sum]

end
end QED.PowerCounting
end
