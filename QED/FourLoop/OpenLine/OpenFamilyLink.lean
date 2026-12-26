/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenMatch

/-!
# The bare open-line catalogue and the 47 parent families

The photon partners agree in the standard fermion order. The common
analytic line belongs to that parent's zero-transfer parameter family.
No replacement of a regulated vertex integral is asserted here.
-/

@[expose] public section
open QED.DimReg QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe)
namespace QED.OpenCatalogue.Families
open ChainProof.SetCLink OpenPilot OpenPilot.Examples

theorem match_iff (k : List ℕ) :
    (∃ R ∈ entries 9 9, key R = k) ↔ ∃ w ∈ parents, ∃ s < 7, child w s = k := by
  simpa only [wick,children,List.mem_map,List.mem_flatMap,List.mem_range] using
    (permutation.mem_iff (a := k))

theorem cover_wick (R : RepC 9) (hr : R ∈ entries 9 9) :
    ∃ w ∈ parents, ∃ s < 7, child w s = key R ∧
    ∃ wt : Fin 11 → ℕ, ∀ (n : Fin 11 → ℤ) (d₀ : ℂ),
      ∀ᶠ l in atRe, LPConvergent (graph (crosses w)).toFamily.lpPoly
          (lineNu wt n l) (lineD 33 d₀ l) ∧
        ∀ i, IBPAt (crosses w) (lineNu wt n l) (lineD 33 d₀ l) i := by
  obtain ⟨w,hw,s,hs,hkey⟩ := (match_iff _).mp ⟨R,hr,rfl⟩
  obtain ⟨c⟩ := analytic w hw
  exact ⟨w,hw,s,hs,hkey,weight c,fun n d₀ =>
    (eventually_chord c (by decide) n d₀).and (eventually_ibp c (by decide) n d₀)⟩

end QED.OpenCatalogue.Families
end
