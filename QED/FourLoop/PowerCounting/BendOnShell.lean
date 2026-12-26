/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the prescription on each individual order-nine contraction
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

/-- A single choice depends only on the physical data, the graph and external momenta.
The integral is independent of the choice by `independent`. -/
def choice (P : Params) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (C : Contraction nf na κ) : Shift (n C) :=
  if h : ∃ θ, Clear P (OrderNine.flavors P) po pi q C θ then Classical.choose h else 0

theorem chosen {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (h : ∃ θ, Clear P (OrderNine.flavors P) po pi q C θ) :
    Clear P (OrderNine.flavors P) po pi q C (choice P po pi q C) := by
  rw [choice,dite_eq_left h]
  exact Classical.choose_spec h

variable (D : Ct) (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)

def density0 (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :=
  deformed P (OrderNine.flavors P) D g po pi q a b μ C (choice P po pi q C)

def value0 (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :=
  integralAtZero (density0 P D C g po pi q a b μ)

variable {D C g po pi q}
theorem chosen_passage (hp : Regulated P) (hc : External C) (hd : Shared (OrderNine.flavors P) D g C)
    (ht : ∃ θ, Clear P (OrderNine.flavors P) po pi q C θ) :
    Passage (L:=n C) (fun ε =>
      VertexReduction.density {P with ε} (OrderNine.flavors P) D C g po pi q a b μ)
        (density0 P D C g po pi q a b μ) :=
  full_passage P _ D g po pi q a b μ hc hd (moments hp.ha hp.hb) (chosen ht)

variable {A : Contraction 1 1 κ} {p' p : Vec}

theorem on_shell (hp : Regulated P) (hd : OrderNine.lower P D)
    (hc : IsOnePI A) (hg : gradedOrder κ g ≤ 9) (hs : Nearby P.m (interval P 9) p' p)
    (i j l : Fin 4) :
    Passage (L:=n A) (fun ε =>
      VertexReduction.density {P with ε} (OrderNine.flavors P) D A g
        (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => l))
      (density0 P D A g (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => i) (fun _ => j) (fun _ => l)) :=
  chosen_passage _ _ _ hp (.of_one hc (by decide)) (ninth hd hc (by decide) hg _)
    (small_transfer hp hc ((size_le g).trans hg) (by decide) hs)

theorem contraction (hp : Regulated P) (hd : OrderNine.lower P D)
    (hc : IsOnePI A) (hg : gradedOrder κ g ≤ 9) (hs : Nearby P.m (interval P 9) p' p)
    (i j l : Fin 4) :
    Tendsto (fun ε => Graded.contractionValue {P with ε} (OrderNine.flavors P) D A g
        (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => l))
      (𝓝[>] 0) (𝓝 (value0 P D A g (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => i) (fun _ => j) (fun _ => l))) :=
  (on_shell hp hd hc hg hs i j l).limit

end
end QED.PowerCounting
end
