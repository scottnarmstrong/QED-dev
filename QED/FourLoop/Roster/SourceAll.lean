/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed formulas before any closed-cycle cancellation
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

open QED.Graded

def Full (T : Orbit.ListAt nf na k) : Prop :=
  ∀ {n : ℕ} {κ : Fin n → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    IsOnePI C → gradedOrder κ g = k → signature C g ∈ (T.rows n).map Orbit.code

variable (T : Orbit.ListAt nf na k) [Rooted nf na]

theorem full_spec (ht : Full T) (hg : gradedOrder κ g = k) :
    T.selected C g ↔ IsOnePI C := by
  constructor
  · rintro ⟨e,he,π,hκ,rfl,rfl⟩
    exact (isOnePI_relabelK_iff _ _ _).mpr (T.valid e he).1
  · intro hi
    obtain ⟨e,he,hh⟩ := List.mem_map.mp (ht C g hi hg)
    exact ⟨e,he,(identifies (T.valid e he).1 hi).mp hh⟩

theorem full_signed (ht : Full T) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.onePIPart P Φ D nf na k pOut pIn kIn αOut βIn μ =
      ∑ N ∈ Finset.range (k + 1),
        ((T.rows N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad pOut pIn kIn αOut βIn μ).sum := by
  classical
  rw [← T.formula P Φ D _ _ _ hmom]
  unfold Graded.onePIPart Graded.selectedPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter,full_spec T ht (Finset.mem_filter.mp hv).2]

namespace Table

variable (A : Table nf na k)

def every : Orbit.ListAt nf na k where
  rows n := (A.rows n).map Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible,s.degree,s.grades⟩
  distinct n := by rw [List.map_map]; exact A.checked n

omit [Rooted nf na] in
theorem full (h : A.Complete) : Full A.every := by
  intro n u e v hi hg
  simp only [every,List.map_map]
  exact (h e v hi hg).2

def rawSum (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :=
  ∑ n ∈ Finset.range (k+1), ((A.rows n).map (value P Φ D pOut pIn kIn αOut βIn μ)).sum

theorem raw (h : A.Complete) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.onePIPart P Φ D nf na k pOut pIn kIn αOut βIn μ =
      A.rawSum P Φ D pOut pIn kIn αOut βIn μ := by
  rw [full_signed A.every (A.full h) _ _ _ _ _ _ hmom]
  simp only [rawSum,every,List.map_map,Function.comp_def,Entry.sample,Entry.actual]
  rfl

end Table

end Campaign.Source

end
end QED.OrderNine
end
