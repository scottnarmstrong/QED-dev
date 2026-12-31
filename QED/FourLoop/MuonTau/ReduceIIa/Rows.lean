module

public import QED.FourLoop.MuonTau.ReduceIIa.OpenShare
public import QED.FourLoop.SetTwo.PanelFull

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex QED.WickModel
open QED.Graded
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked
open QED.ChainPilot.Marked.Coil.Panel

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Grading κ}

/-- At order nine the raw II(a) selection equals the roster selection. -/
theorem iia_selection (hg : gradedOrder κ g = 9) :
    IsOnePI C ∧ IsSetIIa C g ↔ selects (only roster .IIa) C g := by
  constructor
  · rintro ⟨hi, hs⟩
    have hl := (lookup_eq_IIa_iff hg hi).mpr hs
    exact row_of_lookup hi (by decide) hl
  · intro hs
    have hi := (included (only roster .IIa) hs).1.1.1.1
    exact ⟨hi, (lookup_eq_IIa_iff hg hi).mp (matched roster hs)⟩

/-- Sum the actual arbitrary-flavour graph values over the same checked representatives as
in the electron computation, keeping the sign and all grading factors. -/
theorem rawIIa_rows (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (ε : ℝ) (μ : Fin 4) :
    rawIIa P H D p' p ε μ = Matrix.of fun i j => (1 / I) *
      ∑ N ∈ Finset.range 10, (((only roster .IIa).rows N).map fun e =>
        (e.sign : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D e.row.rep e.row.grad
          (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)).sum := by
  classical
  have hs : rawIIa P H D p' p ε μ =
      familyVertex {P with ε} (leptonFlavors P H) D (selects (only roster .IIa)) 9 p' p μ := by
    ext i j
    simp only [rawIIa, familyVertex, Matrix.of_apply, selectedPart]
    refine congrArg _ (Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => ?_))
    refine Finset.sum_congr (Finset.filter_congr fun C _ => ?_) fun _ _ => rfl
    exact iia_selection (Finset.mem_filter.mp hg).2
  rw [hs, signed_vertex]
  ext i j
  simp only [repList, List.map_map, Function.comp_def, Entry.actual, Matrix.of_apply]

/-- Each raw representative has exactly one marked photon site, of one of the nine
second-order polarization types. -/
theorem iia_host_picture {N : ℕ} {B : Host} (hB : B ∈ hostsIIa N) :
    ∃ i : Fin 17, ∃ a : Fin 9, picture B = entry shapesIIa single (i, a) := by
  have hm := List.mem_map_of_mem (f := picture) hB
  rw [checkedIIa.check N] at hm
  obtain ⟨⟨i, a⟩, _, h⟩ := List.mem_map.mp hm
  exact ⟨i, a, h.symm⟩

/-- Every raw host has one marked insertion. -/
theorem iia_host_one {N : ℕ} {B : Host} (hB : B ∈ hostsIIa N) : B.r = 1 := by
  obtain ⟨i, a, h⟩ := iia_host_picture hB
  exact congrArg Picture.r h

end QED.FourLoop.MuonTau

end
end
