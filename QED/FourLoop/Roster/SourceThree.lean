/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceGamma
public import QED.FourLoop.Roster.SourcePi
public import QED.FourLoop.Roster.SourceSigma
public import QED.FourLoop.Roster.SourceTrees
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three regulated inputs as finite sums over 70, 196 and 60 graded representatives
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

open QED.Numerical.Level QED.Graded


theorem Sigma.clears : Sigma.table.Clears 2 := by decide +kernel
theorem Gamma.clears : Gamma.table.Clears 2 := by decide +kernel
theorem Pi.clears : Pi.table.Clears 2 := by decide +kernel

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Counterterms F)

def selfSum (f : F) (p : Fin 4 → ℝ) :=
  Matrix.of fun α β : Fin 4 => (1/I) *
    Sigma.table.inputSum P {Φ with openLine := f} (cleared D 2) ![p] ![p] ![] ![α] ![β] ![]

def vertexSum (f : F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :=
  Matrix.of fun α β : Fin 4 => (1/I) *
    Gamma.table.inputSum P {Φ with openLine := f} (cleared D 2)
      (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)

def photonSum (p : Fin 4 → ℝ) (μ ν : Fin 4) :=
  (1/I) * Pi.table.inputSum P Φ (cleared D 2) ![] ![] ![p,-p] ![] ![] ![μ,ν]

theorem self_eq (f : F) :
    selfEnergyPart P Φ (cleared D 2) f 3 = selfSum P Φ D f := by
  funext p
  ext i j
  exact congrArg ((1/I) * ·)
    (Sigma.table.lower P {Φ with openLine := f} D ![p] ![p] ![] (by simp) ![i] ![j] ![]
      Sigma.complete Sigma.clears)

theorem vertex_eq (f : F) :
    vertexPart P Φ (cleared D 2) f 3 = vertexSum P Φ D f := by
  funext p' p μ
  ext i j
  exact congrArg ((1/I) * ·)
    (Gamma.table.lower P {Φ with openLine := f} D (fun _ => p') (fun _ => p)
      (fun _ => p' - p) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)
      Gamma.complete Gamma.clears)

theorem photon_eq :
    vacuumPolarizationPart P Φ (cleared D 2) 3 = photonSum P Φ D := by
  funext p μ ν
  exact congrArg ((1/I) * ·) (Pi.table.lower P Φ D ![] ![] ![p,-p] (mom_two p)
    ![] ![] ![μ,ν] Pi.complete Pi.clears)

theorem census :
    Sigma.table.Complete ∧ Gamma.table.Complete ∧ Pi.table.Complete ∧
    Sigma.table.allKeys.length = 73 ∧ Gamma.table.allKeys.length = 251 ∧
    Pi.table.allKeys.length = 64 ∧
    (Sigma.table.labels (fun r => !r.discard && r.loops != 0)).length = 70 ∧
    (Gamma.table.labels (fun r => !r.discard && r.loops != 0)).length = 196 ∧
    (Pi.table.labels (fun r => !r.discard && r.loops != 0)).length = 60 ∧
    Sigma.table.Clears 2 ∧ Gamma.table.Clears 2 ∧ Pi.table.Clears 2 :=
  ⟨Sigma.complete,Gamma.complete,Pi.complete,Sigma.size,Gamma.size,Pi.size,
    Sigma.breakdown.2.2.2.2.2,Gamma.breakdown.2.2.2.2.2,Pi.breakdown.2.2.2.2.2,
    Sigma.clears,Gamma.clears,Pi.clears⟩

end Campaign.Source

end
end QED.OrderNine
end
