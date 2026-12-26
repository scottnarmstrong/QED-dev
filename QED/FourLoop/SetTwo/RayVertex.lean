/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayContacts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate responses on a finite block of self-energies and their open-path probes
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


namespace Lines

def args (p' p : Momentum) (μ i j : Fin 4) : External 1 1 :=
  ⟨fun _ => p',fun _ => p,fun _ => p'-p,fun _ => i,fun _ => j,fun _ => μ,by simp⟩

abbrev Vertex := ℝ → Momentum → Momentum → Fin 4 → Spin
def diag (F : Vertex) : VertexAtZero := fun ε p => F ε p p

variable (P : Params) (D : Ct)

def output (L : List Gr) : Vertex := fun ε p' p μ =>
  Matrix.of fun i j => (1/I) * (L.map
    (value {P with ε} (OrderNine.flavors P) (cleared D 2) (args p' p μ i j))).sum

def v (J : Finset ℕ) : Vertex :=
  output P D ((rows Gamma.table).filter (pick J))

def s (J : Finset ℕ) : Electron := fun ε p => Matrix.of fun i j =>
  (1/I) * (((mainRows Sigma.table).filter (fun r => decide (r.2.serial ∈ J))).map
    (value {P with ε} (OrderNine.flavors P) (cleared D 2) (fermionArgs p i j))).sum

def gamma133 : VertexAtZero := diag (output P D edgeRows)

theorem parts (L : List Gr) (f : Gr → Bool) : output P D L =
    output P D (L.filter (fun r => !(f r))) + output P D (L.filter f) := by
  funext ε p' p μ
  ext i j
  simp only [output,Pi.add_apply,Matrix.add_apply,Matrix.of_apply]
  rw [Charge.cases_list L f,mul_add]

theorem self46 : s P D parents = sigma46 P D := by
  unfold s
  rw [List.filter_eq_self.mpr (fun _ hr => decide_eq_true (sourceIds _ hr))]
  rfl

theorem edges :
    gamma139 P D = gamma133 P D + diag (output P D loopRows) := by
  change diag (output P D (mainRows Gamma.table)) = _
  have he : (mainRows Gamma.table).filter (pick parents) = edgeRows := by
    simp only [mainRows,edgeRows,selected,List.filter_filter]
    simp_rw [Bool.and_comm]
  rw [parts P D _ (pick parents),he,add_comm]
  rfl

theorem all_marks (h : lower P D) :
    diag (v P D parents) = gamma133 P D +
      x P (OrderNine.flavors P) (cleared D 2) • gamma2 P (ordinary P.e (cleared D 2)) := by
  change diag (output P D selected) = _
  rw [parts P D _ plain,add_comm]
  have hx : diag (output P D contactRows) =
      x P (OrderNine.flavors P) (cleared D 2) • gamma2 P (ordinary P.e (cleared D 2)) := by
    funext ε p μ
    ext i j
    simp only [diag,output,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,Complex.real_smul]
    rw [contact_price _ _ _ _ (zeroed h),mul_left_comm]
    rfl
  exact congrArg (gamma133 P D + ·) hx

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
