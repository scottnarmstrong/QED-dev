/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.Roster.CampaignRows
public import QED.FourLoop.Roster.OrbitSum

/-!
# The exact signed sum attached to any validated table of closed-loop entries

The factorial cancels by the same relabelling theorem as in the two-point source sums.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable (T : Roster)

def repList (N : ℕ) := (T.rows N).map Entry.row

theorem entry_props (R : RepC N) (hr : R ∈ repList T N) :
    IsOnePI R.rep ∧ Graded.gradedOrder R.kinds R.grad = 9 ∧ (∀ t, R.grad t ≤ 9) := by
  obtain ⟨E,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨E.irreducible,E.degree,E.grades⟩

def sample (R : RepC N) : Orbit.Sample 1 1 N := ⟨R.kinds,R.rep,R.grad⟩

def packed : Orbit.ListAt 1 1 9 where
  rows N := (repList T N).map sample
  valid := by
    rintro n r hr
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp hr
    exact entry_props _ s h
  distinct N := by
    rw [List.map_map]
    exact (T.checked N).distinct

theorem selects_eq : @selects T = @(packed T).selected := by
  funext n k c u
  apply propext
  constructor
  · rintro ⟨e,he,π,hκ,hc,hg⟩
    exact ⟨sample e.row,List.mem_map_of_mem (List.mem_map_of_mem he),π,hκ,hc,hg⟩
  · rintro ⟨r,hr,π,hκ,hc,hg⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    exact ⟨e,he,π,hκ,hc,hg⟩

open Complex in
theorem signed_vertex (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (selects T) 9 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (9 + 1),
        ((repList T N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  ext α β
  rw [selects_eq]
  simp only [Graded.familyVertex, Matrix.of_apply]
  congr 1
  have h := (packed T).formula P Φ D (fun _ => p') (fun _ => p) (fun _ => p' - p)
    (by simp) (fun _ => α) (fun _ => β) (fun _ => μ)
  simpa only [packed,List.map_map,Function.comp_def,sample] using h

end QED.OrderNine.Campaign
end
