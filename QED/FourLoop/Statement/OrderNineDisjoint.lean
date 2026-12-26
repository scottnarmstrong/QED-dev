/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixTable
public import QED.Frozen.ThreeLoop.IsOpenLineOnly

/-!
# Separate the open-line family from the two vacuum-polarization families
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open Mixed

theorem open_cycle (h : ThreeLoop.IsOpenLineOnly C) (v : Wick.FermionVertex κ) :
    C.1.1.SameCycle (.inl 0) (.inr v) := by
  obtain ⟨w,he,hw⟩ := h v.1
  rwa [show v = w from Subtype.ext he.symm]

theorem no_photonCt (h : ThreeLoop.IsOpenLineOnly C) (i : Fin N) : κ i ≠ .photonCt := by
  obtain ⟨v,rfl,_⟩ := h i
  exact v.2

theorem open_chain (h : ThreeLoop.IsOpenLineOnly C) : ¬ VPChain.IsVPChain 3 C := by
  intro hc
  obtain ⟨W,w⟩ := (isVPChain_iff _ _).mp hc
  rcases w.ins 0 with ⟨_,_,_,u,v,_,_,a,b⟩|⟨hc,_⟩
  · obtain ⟨k,hk⟩ := (open_cycle h u).symm.exists_nat_pow_eq
    have he : ∀ j : ℕ, (C.1.1 ^ j) (.inr u) = .inr u ∨ (C.1.1 ^ j) (.inr u) = .inr v := by
      intro j
      induction j with
      | zero => exact .inl rfl
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        rcases ih with he|he
        · exact .inr ((congrArg _ he).trans a)
        · exact .inl ((congrArg _ he).trans b)
    simpa [hk] using he k
  · exact no_photonCt h _ hc

def Outside (V : Mixed.Entry N) : Prop :=
  (∃ i, V.row.kinds i = .photonCt) ∨ ∃ v, Mixed.closed V.row.rep v

instance (V : Mixed.Entry N) : Decidable (Outside V) := by unfold Outside; infer_instance

theorem outside (V : Mixed.Entry N) (h : V ∈ table.rows N) : Outside V := by
  by_cases hn : N < 5 ∨ 9 < N
  · change V ∈ rows N at h
    rw [empty N hn] at h
    contradiction
  revert V
  rcases (show N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem open_mixed (h : ThreeLoop.IsOpenLineOnly C) (g : Graded.Grading κ) :
    ¬ selects table C g := by
  rintro ⟨E,he,σ,hκ,rfl,rfl⟩
  rcases outside E he with ⟨i,hi⟩|⟨v,hv⟩
  · exact no_photonCt h _ ((hκ i).trans hi)
  · exact (closed_rel σ hκ E.row.rep v).mpr hv (open_cycle h _)

theorem open_others (h : ThreeLoop.IsOpenLineOnly C) (ho : IsOnePI C) (g : Graded.Grading κ) :
    restSel C g ∧ ¬ selects table C g :=
  ⟨⟨⟨ho,fun ⟨v,hv,_⟩ => hv 0 (open_cycle h v)⟩,open_chain h⟩,open_mixed h g⟩

end
end QED.OrderNine
end
