/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceSum
public import QED.FourLoop.Statement.LevelSolver
public import QED.GradedProof.EmbedOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clearing a counterterm level removes precisely the tree entries in the source lists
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

theorem at_cleared (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (t : CtVertex κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    contractionValue P Φ (cleared D (g t)) C g pOut pIn kIn αOut βIn μ = 0 := by
  let E := cleared D (g t)
  have hd (f : F) : E.d₁ f (g t) = 0 ∧ E.d₂ f (g t) = 0 ∧ E.dm f (g t) = 0 := by
    simp [E,cleared,replaceAt,Counterterms.withLevel]
  have hp : E.d₃ (g t) = 0 := by simp [E,cleared,replaceAt,Counterterms.withLevel]
  have hr : ∀ y, regulatedAmplitude P Φ (cleared D (g t)) C g pIn kIn y αOut βIn μ = 0 :=
    fun _ => Finset.sum_eq_zero fun φ _ => by
      rw [GradedProof.contractionAmplitude_eq_zero P Φ _ C φ g t hd hp,mul_zero]
  unfold Graded.contractionValue
  simp only [hr,mul_zero]
  simp [QED.TwoLoop.jointEnergyFirstIntegral]

namespace Table
variable (T : Table nf na k)

def Clears (l : ℕ) : Prop :=
  ∀ n ∈ List.range (k+1), ∀ e ∈ T.even n,
    (e.loops = 0 → ∃ t, e.grad t = l) ∧ (e.loops ≠ 0 → ∀ t, e.grad t < l)

instance (l : ℕ) : Decidable (T.Clears l) := by unfold Clears; infer_instance

theorem drop_trees (xs : List (Entry nf na k N)) (f : Entry nf na k N → ℂ)
    (h : ∀ e ∈ xs, e.loops = 0 → f e = 0) :
    (xs.map f).sum = ((xs.filter (·.loops != 0)).map f).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases he : e.loops = 0
    · simp [he,h e List.mem_cons_self he,ht]
    · simp [he,ht]

theorem lower [Rooted nf na] (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (h : T.Complete) {l : ℕ} (hc : T.Clears l) :
    onePIPart P Φ (cleared D l) nf na k pOut pIn kIn αOut βIn μ =
      T.inputSum P Φ (cleared D l) pOut pIn kIn αOut βIn μ := by
  rw [T.signed _ _ _ _ _ _ hmom _ _ _ h]
  refine Finset.sum_congr rfl fun n hn => drop_trees _ _ ?_
  intro e he hu
  obtain ⟨t,rfl⟩ := (hc n (List.mem_range.mpr (Finset.mem_range.mp hn)) e he).1 hu
  rw [value,at_cleared,mul_zero]

end Table

end Campaign.Source

end
end QED.OrderNine
end
