/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayTask
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worker statements for self-energy, charge, and photon groups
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

variable (P : Params) (D : Ct)

def lightInputs : Finset ℕ := ((mainRows Pi.table).map (fun r => r.2.serial)).toFinset

def vacuum (J : Finset ℕ) : Photon := fun ε p μ ν =>
  (1/I) * (((mainRows Pi.table).filter (fun r => decide (r.2.serial ∈ J))).map
    (value {P with ε} (OrderNine.flavors P) (cleared D 2) (photonArgs p μ ν))).sum

def vertex (J : Finset ℕ) : VertexAtZero :=
  diag (output P D (edgeRows.filter (pick J)))

def Shell (J : Finset ℕ) (d : ℝ × ℝ) := S P.m (s P D J) d
def Direct (J : Finset ℕ) (c : ℝ) := V P.m (vertex P D J) c
def Null (J : Finset ℕ) (b : ℝ) := B (vacuum P D J) b

theorem photon39 : vacuum P D lightInputs = pi39 P D := by
  have hx (r) (hr : r ∈ mainRows Pi.table) : r.2.serial ∈ lightInputs :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  unfold vacuum
  rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (hx _ h))]
  rfl

theorem photon_card : lightInputs.card = 39 := by decide +kernel

theorem only_edges : vertex P D parents = gamma133 P D := by
  unfold vertex
  rw [List.filter_eq_self.mpr (show ∀ r ∈ edgeRows, pick parents r = true from fun r hr =>
    (List.mem_filter.mp (List.mem_filter.mp hr).1).2)]
  rfl

variable {P D} {J K : Finset ℕ} {d e : ℝ × ℝ} {c b : ℝ}

theorem Shell.join (hp : 0 < P.m) (h : Shell P D J d) (g : Shell P D K e) (hk : Disjoint J K) :
    Shell P D (J ∪ K) (d+e) := by
  have he : s P D (J ∪ K) = s P D J + s P D K := by
    funext ε p
    ext i j
    simp only [s,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    rw [split (fun r : Sr => r.2.serial) _ hk,mul_add]
  rw [Shell,he]
  exact (self hp).add h g

theorem Direct.join (h : Direct P D J c) (g : Direct P D K b) (hk : Disjoint J K) :
    Direct P D (J ∪ K) (c+b) := by
  have he : vertex P D (J ∪ K) = vertex P D J + vertex P D K := by
    funext ε p μ
    ext i j
    simp only [vertex,diag,output,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    unfold pick
    rw [split owner _ hk,mul_add]
  rw [Direct,he]
  exact (charge P.m).add h g

theorem Null.join (h : Null P D J c) (g : Null P D K b) (hk : Disjoint J K) :
    Null P D (J ∪ K) (c+b) := by
  have he : vacuum P D (J ∪ K) = vacuum P D J + vacuum P D K := by
    funext ε p μ ν
    simp only [vacuum,Pi.add_apply]
    rw [split (fun r : Row 0 2 6 => r.2.serial) _ hk,mul_add]
  rw [Null,he]
  exact photon.add h g

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
