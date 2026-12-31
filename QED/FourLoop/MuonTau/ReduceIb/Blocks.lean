module

public import QED.FourLoop.MuonTau.ReduceIb.Wick
public import QED.FourLoop.MuonTau.ReduceIb.First
public import QED.FourLoop.SetOne.MixIdentity
public import QED.GradedProof.LeptonFamilies.LeptonSplit
public import QED.GradedProof.LevelZero

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine QED.ChainPilot.Mixed
open QED.ChainProof QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.LeptonFamilies (own sorted share mass_sorted coeff_sorted rep_sorted)
open Complex
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}

/-- Each complete lepton block is a regulated three-flavour theory. -/
theorem Physical.own_physical (h : Physical P H) (b : Option (Fin n)) :
    ChainPilot.KS.Physical (own P H b) := by
  cases b with
  | none =>
    exact ⟨⟨h.he, h.hm, h.photon, h.photon.trans h.ordered, h.electron.first,
      h.electron.second, h.electron.charge, h.electron.mass⟩, h.ordered, h.small⟩
  | some i =>
    have hm := h.hm.trans (h.heavy i)
    exact ⟨⟨h.he, hm, h.photon, h.photon.trans h.ordered, (h.pairs i).first,
      (h.pairs i).second, (h.pairs i).charge, (h.pairs i).mass⟩, h.ordered,
      h.small.trans (show 2 * P.m < 2 * (H i).m by linarith [h.heavy i])⟩

private theorem level_zero (h : Physical P H) (hd : Lower P H D)
    (f : Flavour n) (hf : leptonRep f = f) :
    GradedProof.LevelZeroCond P ((Lepton.leptonFlavors P H).mass f)
      (h.hm.trans_le (h.toFermions.mass_bound f)) h.photon (h.photon.trans h.ordered)
      (D.d₁ f 0, D.d₂ f 0, D.dm f 0) := by
  obtain ⟨hon, hch⟩ := (hd.2 1 le_rfl (by decide)).1 f hf
  exact ⟨(GradedProof.isOnShellAt_one_iff' P _ D f _ _ _).mp hon,
    (GradedProof.isChargeNormalizedAt_one_iff' P _ D f _ _ _).mp hch⟩

private theorem single_level_zero {Q : Params} {E : Ct}
    (hp : ChainPilot.KS.Physical Q) (hE : OrderNine.lower Q E) :
    GradedProof.LevelZeroCond Q Q.m hp.hm hp.hγ hp.hΛ
      (E.d₁ (.inl 0) 0, E.d₂ (.inl 0) 0, E.dm (.inl 0) 0) := by
  have hr : leptonRep (Sum.inl 0 : Fields) = Sum.inl 0 := rfl
  obtain ⟨hon,hch⟩ := (hE.2 1 le_rfl (by decide)).1 (.inl 0) hr
  have hmass : 0 < (flavors Q).mass (.inl 0) := hp.hm
  exact ⟨(GradedProof.isOnShellAt_one_iff' Q (flavors Q) E (.inl 0) hmass hp.hγ hp.hΛ).mp hon,
    (GradedProof.isChargeNormalizedAt_one_iff' Q (flavors Q) E (.inl 0) hmass hp.hγ hp.hΛ).mp hch⟩

/-- Solutions in the individual blocks agree at level zero with the original
fermion counterterms. The photon counterterms are still those of the full theory. -/
theorem Physical.own_agree (h : Physical P H) (hd : Lower P H D)
    (b : Option (Fin n)) (E : Ct) (hE : OrderNine.lower (own P H b) E) (f : Fields) :
    (share D b).d₁ f 0 = E.d₁ f 0 ∧
    (share D b).d₂ f 0 = E.d₂ f 0 ∧
    (share D b).dm f 0 = E.dm f 0 := by
  let Q := own P H b
  have hp := h.own_physical b
  have hr : leptonRep (Sum.inl 0 : Fields) = Sum.inl 0 := rfl
  have hrep : leptonRep (sorted (b, Sum.inl 0)) = sorted (b, Sum.inl 0) := by rw [rep_sorted, hr]
  have h0 := level_zero h hd _ hrep
  have hm : (Lepton.leptonFlavors P H).mass (sorted (b, Sum.inl 0)) = Q.m :=
    (mass_sorted b (.inl 0)).trans rfl
  have hA : GradedProof.LevelZeroCond Q Q.m hp.hm hp.hγ hp.hΛ
      (D.d₁ (sorted (b, Sum.inl 0)) 0, D.d₂ (sorted (b, Sum.inl 0)) 0,
        D.dm (sorted (b, Sum.inl 0)) 0) := by
    obtain ⟨ha,hc⟩ := h0
    have hm' : 0 < (Lepton.leptonFlavors P H).mass (sorted (b, Sum.inl 0)) :=
      h.hm.trans_le (h.toFermions.mass_bound _)
    rw [TwoLoop.Scaling.isElectronOnShell_iff] at ha
    refine ⟨?_, ?_⟩
    · rw [TwoLoop.Scaling.isElectronOnShell_iff]
      rcases b with _ | i
      · exact ha
      · exact ha
    · rcases b with _ | i
      · exact hc
      · exact hc
  have hB := single_level_zero hp hE
  obtain ⟨v,hv,hu⟩ := GradedProof.existsUnique_levelZeroCond Q hp.he Q.m hp.hm hp.hγ hp.hΛ
  have heq := (hu _ hA).trans (hu _ hB).symm
  have hf := hd.1 (sorted (b,f)) 0 (by decide)
  rw [rep_sorted, rep_eq] at hf
  have hg := hE.1 f 0 (by decide)
  rw [rep_eq] at hg
  simp only [share, LeptonFamilies.pulled]
  exact ⟨hf.1.trans ((congrArg Prod.fst heq).trans hg.1.symm),
    hf.2.1.trans ((congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) heq).trans hg.2.1.symm),
    hf.2.2.trans ((congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq).trans hg.2.2.symm)⟩

end

end QED.FourLoop.MuonTau

end
