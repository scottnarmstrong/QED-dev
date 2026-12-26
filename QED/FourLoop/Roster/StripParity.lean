/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripBridge
public import QED.TotalProof.FurryDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even closed cycles imply the upstream parity hypothesis at arbitrary order
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open QED.TotalProof

theorem total_even (h : ¬ HasOddCycle C) : 2 ∣ loopPhotonCount C := by
  classical
  let s := Finset.univ.filter fun v : Wick.FermionVertex κ =>
    ¬ C.1.1.SameCycle (.inl 0) (.inr v)
  let q := Equiv.Perm.SameCycle.setoid C.1.1
  let f (v : Wick.FermionVertex κ) : Quotient q := Quotient.mk q (.inr v)
  have hs : loopPhotonCount C = ∑ v ∈ s, (κ v.1).photonSlots := by
    unfold loopPhotonCount s
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext
    simp only [Finset.mem_filter]
  rw [hs]
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ s, f i ∈ s.image f from fun _ hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.dvd_sum fun x hx => ?_
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  have hw' := (Finset.mem_filter.mp hw).2
  have hf : s.filter (fun v => f v = f w) =
      Finset.univ.filter (fun v : Wick.FermionVertex κ =>
        C.1.1.SameCycle (.inr w) (.inr v)) := by
    ext i
    simp only [Finset.mem_filter]
    rw [eq_comm (a:=f i) (b:=f w)]
    have he : f w = f i ↔ C.1.1.SameCycle (.inr w) (.inr i) := Quotient.eq
    rw [he]
    exact ⟨fun h => ⟨Finset.mem_univ _,h.2⟩,
      fun h => ⟨Finset.mem_filter.mpr ⟨h.1,fun hn => hw' (hn.trans h.2.symm)⟩,h.2⟩⟩
  rw [hf]
  apply Nat.dvd_of_mod_eq_zero
  exact Source.even_iff.mpr h w fun i => by rw [Subsingleton.elim i 0]; exact hw'

theorem parity (h : ¬ HasOddCycle C) : ¬ IsFurry C := by
  rintro ⟨k,hk⟩
  have hd := total_even h
  omega

end
end QED.OrderNine.Campaign.Charge
end
