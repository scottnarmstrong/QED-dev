module

public import QED.FourLoop.MuonTau.Targets
public import QED.FourLoop.MuonTau.Differences
public import QED.FourLoop.MuonTau.Bounds

/-! Construction of all thirteen results from the analytical and numerical inputs. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

/-- The same kernel witnesses work for every scale and every nonzero charge. -/
theorem solve (h : Inputs) (b : Bounds) : Statements where
  Ia_muon hμ := ⟨_, b.Ia_muon hμ, h.single_iff .Ia (muon_range hμ)⟩
  Ia_tau hτ := ⟨_, b.Ia_tau hτ, h.single_iff .Ia (tau_range hτ)⟩
  Ia_both hμ hτ :=
    ⟨_, b.Ia_both hμ hτ, h.mixed_iff .Ia (muon_range hμ) (tau_range hτ)⟩
  Ib_muon hμ := ⟨_, b.Ib_muon hμ, h.single_iff .Ib (muon_range hμ)⟩
  Ib_tau hτ := ⟨_, b.Ib_tau hτ, h.single_iff .Ib (tau_range hτ)⟩
  Ib_both hμ hτ :=
    ⟨_, b.Ib_both hμ hτ, h.mixed_iff .Ib (muon_range hμ) (tau_range hτ)⟩
  IIa_muon hμ := ⟨_, b.IIa_muon hμ, h.single_iff .IIa (muon_range hμ)⟩
  IIa_tau hτ := ⟨_, b.IIa_tau hτ, h.single_iff .IIa (tau_range hτ)⟩
  IIa_both hμ hτ := by
    have hm := h.mixed_iff .IIa (muon_range hμ) (tau_range hτ)
    simp only [Family.mixed, mixedIIa_zero] at hm
    exact hm
  IIc_muon hμ := ⟨_, b.IIc_muon hμ, h.single_iff .IIc (muon_range hμ)⟩
  IIc_tau hτ := ⟨_, b.IIc_tau hτ, h.single_iff .IIc (tau_range hτ)⟩
  IIc_both hμ hτ :=
    ⟨_, b.IIc_both hμ hτ, h.mixed_iff .IIc (muon_range hμ) (tau_range hτ)⟩
  subtotal_ae {yμ yτ} hμ hτ aInv ha := by
    refine ⟨subtotal yμ yτ aInv, b.subtotal_mem hμ hτ ha, ?_⟩
    intro P M T he hm e f d
    have h₁ (G : Family) := h.single_iff G (muon_range hμ) P M he hm e
    have h₂ (G : Family) := h.single_iff G (tau_range hτ) P T he hm f
    have h₃ (G : Family) := h.mixed_iff G (muon_range hμ) (tau_range hτ) P M T he hm e f
    constructor
    · rintro ⟨u, v, w, hv, hd⟩
      have hu : u = fun G => G.single yμ := funext fun G => (h₁ G _).mp (hv G).1
      have ht : v = fun G => G.single yτ := funext fun G => (h₂ G _).mp (hv G).2.1
      have hw : w = fun G => G.mixed yμ yτ := funext fun G => (h₃ G _).mp (hv G).2.2
      subst u v w
      exact hd
    · intro hd
      exact ⟨(fun G => G.single yμ), (fun G => G.single yτ), (fun G => G.mixed yμ yτ),
        (fun G => ⟨(h₁ G _).mpr rfl, (h₂ G _).mpr rfl, (h₃ G _).mpr rfl⟩), hd⟩

/-- The remaining independent proof obligations, with no dependency on a group
limit, a difference characterization, or a numerical subtotal. -/
theorem assemble (prescription : Prescription) (shares : ShareLaws)
    (ia : Evaluation .Ia) (ib : Evaluation .Ib)
    (iia : Evaluation .IIa) (iic : Evaluation .IIc)
    (photonsA : PhotonLimit .IIa) (photonsC : PhotonLimit .IIc)
    (intervals : Bounds) : Statements :=
  solve ⟨shares, prescription, ⟨ia, ib, iia, iic⟩, ⟨photonsA, photonsC⟩⟩ intervals

end QED.FourLoop.MuonTau

end
