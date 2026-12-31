module

public import QED.FourLoop.MuonTau.ReduceIIa.OpenShare
public import QED.FourLoop.MuonTau.ReduceIIa.HostRead
public import QED.FourLoop.MuonTau.ReduceIIa.PolarizationRead
public import QED.FourLoop.MuonTau.ReduceIIa.MarkedRead
public import QED.FourLoop.SetTwo.RayErrorPhysical

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Complex
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded
open QED.OrderNine (Ct At flavors lower noHeavy observable)
open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Dispersion.Continuation (Expansion)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- A computed fixed-regulator transfer reading identifies the complex soft projection. -/
theorem soft_eq_of_at {G : Family} {A : ℂ} (hp : Physical P H)
    (r : Regular G P H D) {Y : OrderNine.Amplitude} {E : Ct}
    (heq : ∀ p' p ε, 0 < ε → familyVertex {P with ε} (leptonFlavors P H) D G.select 9 p' p =
      Y P E p' p ε) (ha : ∀ η > 0, At Y A η P E) : G.soft P H D = A := by
  by_contra hne
  let η := ‖G.soft P H D - A‖ / 2
  have hη : 0 < η := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  obtain ⟨q, hq, ht⟩ := Family.transfer hp.he r.covariance r.mirror r.differentiable hη
  obtain ⟨q', hq', ht'⟩ := ha η hη
  obtain ⟨p', p, hs, hs'⟩ := OrderNine.pair hp.hm hq hq'
  obtain ⟨V, F, hV, hF, hA⟩ := ht' p' p hs'
  have hlim : G.limit P H D p' p V := fun μ i j => (hV μ i j).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact congrFun (congrFun (congrFun (heq p' p ε hε).symm μ) i) j)
  have hB := (ht p' p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2).2 V hlim |>.2 F hF
  change ‖observable P F - G.soft P H D‖ < η at hB
  have h := norm_sub_le (observable P F - A) (observable P F - G.soft P H D)
  rw [sub_sub_sub_cancel_left] at h
  dsimp only [η] at hA hB
  linarith only [h, hA, hB]

/-- The local share and the host reading yield the full soft value once the raw
marked calculation is available for the same analytic polarization. -/
theorem iia_of_raw_response (hp : Physical P H) {E : Ct} (hd : lower P E)
    (r : Regular .IIa P H (Family.IIa.terms P H D)) {f : ℂ → ℂ}
    (hf : Expansion (ChainPilot.Marked.Coil.Tube.Second.threshold P) 1 f)
    (hz : f 0 = 0) (hr : ∀ s : ℝ, 0 < s → ((f s).re : ℂ) = f s)
    (hline : radial P f = lineA P H)
    (hraw : ∀ η > 0, At (fun _ _ => rawIIa P H D)
      (Soft.reading P (response P E f)) η P E) :
    Family.IIa.soft P H (Family.IIa.terms P H D) = (Family.IIa.fixed P H : ℂ) := by
  let R := lineA P H
  let Y : OrderNine.Amplitude := (fun _ _ => rawIIa P H D) + fun P E p' p ε =>
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P E p' p ε -
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
        (let s := Shares.shareOf P R; Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) p' p ε
  refine soft_eq_of_at hp r (Y := Y) (E := E) (fun p' p ε hε => ?_) (fun η hη => ?_)
  · exact iia_vertex_split P H D E (Shares.shareOf P R) p' p hε
  · have h := (hraw _ (half_pos hη)).add (open_share_at hp.electronPhysicalIIa E R (half_pos hη))
    have hread : Soft.reading P (response P E f) + Balance.sites P R / 2 =
        Family.IIa.fixed P H := by
      change Soft.reading P (response P E f) + Balance.sites P (lineA P H) / 2 = _
      rw [← hline, ← hostValue, hostValue_radial hp.electronPhysicalIIa hd hf hz hr, hline]
      rfl
    rw [add_halves, ← ofReal_add, hread] at h
    exact h

/-- The previously proved electron polarization is this packet's radial line
when there are no heavy flavours. -/
theorem lineA_electron {P : Params} {H : Fin 0 → HeavyLepton}
    (hp : Physical P H) : lineA P H = line P := by
  have he : H = noHeavy := funext fun i => i.elim0
  subst H
  funext K
  by_cases hK : 0 < K
  · rw [lineA, ite_eq_left hK, line, ChainProof.SetANestedAt.setAR, ite_eq_left hK,
      TraceLine.SpectralLift.Damped.Ray.form_pair hp.electronPhysicalIIa hK.le]
    simp only [regulatedQ, units, TraceLine.SpectralLift.Damped.Ray.subQ, flavors]
    ring
  · simp [lineA, line, ChainProof.SetANestedAt.setAR, hK]

/-- The fixed-regulator evaluation for the zero-heavy-flavour case, with the
exact normalization and the installed shell share from the general statement. -/
theorem evaluation_iia_electron {P : Params} {H : Fin 0 → HeavyLepton} {D : Terms 0}
    (hp : Physical P H) (hd : Lower P H D)
    (r : Regular .IIa P H (Family.IIa.terms P H D)) :
    Family.IIa.soft P H (Family.IIa.terms P H D) = (Family.IIa.fixed P H : ℂ) := by
  have he : H = noHeavy := funext fun i => i.elim0
  subst H
  let Y := contribution scheme
  refine soft_eq_of_at hp r (Y := Y) (E := D) (fun p' p ε hε => ?_) (fun η hη => ?_)
  · have h := family_isSetIIa_or_levelTwo P D (Shares.shareOf P (lineA P noHeavy)) p' p hε
    rw [lineA_electron hp] at h
    have hshare : Family.IIa.share P noHeavy = Shares.shareOf P (line P) := lineA_electron hp ▸ rfl
    simp only [Family.terms, hshare, Y, contribution, two_loop_insertion, scheme, raw_IIa,
      raw_V, Shares.shareOf] at h ⊢
    exact h
  · have h := at_fixed hp.electronPhysicalIIa hd sends.1 hη
    rw [TraceLine.Frame.real_response hp.electronPhysicalIIa, ← lineA_electron hp] at h
    exact h

/-- It suffices to identify the raw marked II(a) response with the actual
analytic polarization on its common domain. The shell insertion, complex
normalization and real host reduction then follow without additional inputs. -/
theorem evaluation_iia_of_marked
    (hraw : ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
      {E : Ct} {f : ℂ → ℂ}, Physical P H → Lower P H D → lower P E →
      Expansion (ChainPilot.Marked.Coil.Tube.Second.threshold P) 1 f →
      (∀ s : ℝ, -(ChainPilot.Marked.Coil.Tube.Second.threshold P ^ 2) < s →
        f s = TraceLine.SpectralLift.Damped.Ray.subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s) →
      ∀ η > 0, At (fun _ _ => rawIIa P H D) (Soft.reading P (response P E f)) η P E) :
    Evaluation .IIa := by
  intro n P H D hp hd _ r
  obtain ⟨E, hE⟩ := hp.electronPhysicalIIa.toRegulated.lower_exists
  obtain ⟨f, hf, hz, hr, hmatch⟩ := exists_iia_expansion hp
  have hline := radial_eq_lineA (P := P) (H := H) (f := f) (fun s hs =>
    hmatch s ((neg_lt_zero.mpr (sq_pos_of_pos (ChainPilot.Marked.Coil.Tube.Second.threshold_pos
      hp.electronPhysicalIIa.toRegulated))).trans hs))
  exact iia_of_raw_response hp hE r hf hz hr hline (hraw hp hd hE hf hmatch)

/-- The full group II(a) Pauli projection at fixed regulators is the real host
of one subtracted two-loop polarization, with its level-two share installed. -/
theorem evaluationIIa : Evaluation .IIa :=
  evaluation_iia_of_marked (fun hp hd hE hf hmatch _ hη => marked_reading hp hd hE hf hmatch hη)

#print axioms evaluationIIa

end QED.FourLoop.MuonTau

end
end
