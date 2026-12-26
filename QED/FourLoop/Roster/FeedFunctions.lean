/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedTransfer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-loop sources as the new rows plus ordinary two-loop evaluations
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


open QED.ChainProof.SetALink

abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Electron := ℝ → Momentum → Spin
abbrev Photon := ℝ → Momentum → Fin 4 → Fin 4 → ℂ
abbrev VertexAtZero := ℝ → Momentum → Fin 4 → Spin

def fermionArgs (p : Momentum) (i j : Fin 4) : External 1 0 :=
  ⟨![p],![p],![],![i],![j],![],by simp⟩

def photonArgs (p : Momentum) (μ ν : Fin 4) : External 0 2 :=
  ⟨![],![],![p,-p],![],![],![μ,ν],mom_two p⟩

def probeArgs (p : Momentum) (μ i j : Fin 4) : External 1 1 :=
  ⟨fun _ => p,fun _ => p,fun _ => p-p,fun _ => i,fun _ => j,fun _ => μ,by simp⟩

variable (P : Params) (D : Ct)

def sigma3 : Electron := fun ε => selfSum {P with ε} (OrderNine.flavors P) D electron
def pi3 : Photon := fun ε => photonSum {P with ε} (OrderNine.flavors P) D
def gamma3 : VertexAtZero := fun ε p => vertexSum {P with ε} (OrderNine.flavors P) D electron p p

def sigma2 : Electron := fun ε =>
  selfEnergyPart {P with ε} (OrderNine.flavors P) (cleared D 1) electron 2
def pi2 : Photon := fun ε => vacuumPolarizationPart {P with ε} (OrderNine.flavors P) (cleared D 1) 2
def gamma2 : VertexAtZero := fun ε p =>
  vertexPart {P with ε} (OrderNine.flavors P) (cleared D 1) electron 2 p p

def sigma46 : Electron := fun ε p => Matrix.of fun i j =>
  (1/I) * principal {P with ε} (OrderNine.flavors P) (cleared D 2) (fermionArgs p i j) Sigma.table

def pi39 : Photon := fun ε p μ ν =>
  (1/I) * principal {P with ε} (OrderNine.flavors P) (cleared D 2) (photonArgs p μ ν) Pi.table

def gamma139 : VertexAtZero := fun ε p μ => Matrix.of fun i j =>
  (1/I) * principal {P with ε} (OrderNine.flavors P) (cleared D 2) (probeArgs p μ i j) Gamma.table

def blend {V : Type} [Add V] [SMul ℝ V] (m : ℕ) (f : Ct → V) : V :=
  let y := x P (OrderNine.flavors P) (cleared D 2)
  (2*y-1) • f off + ((m:ℝ)*y) • f (ordinary P.e (cleared D 2)) +
    f (shifted m P.e (cleared D 2))

theorem distribute (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct)
    (m : ℕ) (t u v w : ℂ) :
    (1/I) * (t + combine P Φ D m u v w) =
    (1/I) * t + ((2*x P Φ D-1:ℝ) • ((1/I)*u) +
      (m*x P Φ D:ℝ) • ((1/I)*v) + ((1/I)*w)) := by
  simp only [combine,Complex.real_smul]
  ring

variable {P : Params} {D : Ct}

theorem sigma_eq (hd : lower P D) :
    sigma3 P D = sigma46 P D + blend P D 2 (sigma2 P) := by
  funext ε p
  ext i j
  unfold sigma3 selfSum
  rw [Matrix.of_apply]
  have h := identity {P with ε} (OrderNine.flavors P) (cleared D 2) (fermionArgs p i j)
    sigma (zeroed hd)
  exact (congrArg ((1/I)*·) h).trans (distribute _ _ _ _ _ _ _ _)

theorem pi_eq (hd : lower P D) :
    pi3 P D = pi39 P D + blend P D 2 (pi2 P) := by
  funext ε p μ ν
  have h := identity {P with ε} (OrderNine.flavors P) (cleared D 2) (photonArgs p μ ν)
    pi (zeroed hd)
  exact (congrArg ((1/I)*·) h).trans (distribute _ _ _ _ _ _ _ _)

theorem gamma_eq (hd : lower P D) :
    gamma3 P D = gamma139 P D + blend P D 3 (gamma2 P) := by
  funext ε p μ
  ext i j
  have h := identity {P with ε} (OrderNine.flavors P) (cleared D 2) (probeArgs p μ i j)
    gamma (zeroed hd)
  exact (congrArg ((1/I)*·) h).trans (distribute _ _ _ _ _ _ _ _)

end
end QED.OrderNine.Campaign.Source.Reduction
end
