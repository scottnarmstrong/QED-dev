module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Shares.QuenchedShare
public import QED.TotalProof.LeptonETransfer

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Complex
open QED.WickModel (Params Contraction IsOnePI Line)
open QED.Graded
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.OrderNine (Ct flavors)
open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The electron theory of a physical lepton model has admissible cutoffs. -/
theorem Physical.electronPhysicalIIa (hp : Physical P H) : ChainPilot.KS.Physical P :=
  ⟨⟨hp.he, hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.electron.first,
    hp.electron.second, hp.electron.charge, hp.electron.mass⟩, hp.ordered, hp.small⟩

/-- A level absent from the grading can be changed without changing the graph. -/
theorem contractionValue_absent_level {F : Type} [Fintype F] [DecidableEq F]
    (P : Params) (Φ : Flavors F) (A B : Counterterms F) {C : Contraction 1 1 κ}
    (g : Grading κ) (l : ℕ) (hg : ∀ t, g t ≠ l)
    (h : ∀ k, k ≠ l → (∀ f, A.d₁ f k = B.d₁ f k ∧
      A.d₂ f k = B.d₂ f k ∧ A.dm f k = B.dm f k) ∧ A.d₃ k = B.d₃ k)
    (p' p : Momentum) (μ i j : Fin 4) :
    contractionValue P Φ A C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      contractionValue P Φ B C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => i) (fun _ => j) (fun _ => μ) := by
  have hr (φ : Flavoring F κ) (k : Line C → Momentum) :
      contractionAmplitude P Φ A C φ g (fun _ => p) (fun _ => p' - p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      contractionAmplitude P Φ B C φ g (fun _ => p) (fun _ => p' - p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : κ t = .gauge
    · exact GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht
    · have hx := h _ (hg ⟨t, ht⟩)
      simp only [ht, ↓reduceDIte]
      rw [(hx.1 _).1, (hx.1 _).2.1, (hx.1 _).2.2, hx.2]
  simp only [contractionValue, regulatedAmplitude, hr]

/-- The unaccompanied II(a) vertex, with any number of physical flavours. -/
def rawIIa (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (ε : ℝ) : Vertex :=
  familyVertex {P with ε} (leptonFlavors P H) D
    (fun C g => IsOnePI C ∧ IsSetIIa C g) 9 p' p

/-- The five local graphs can be evaluated with the electron flavour table. -/
theorem insertion_transfer (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (E : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum) (ε : ℝ) :
    familyVertex {P with ε} (leptonFlavors P H)
        (D.withLevel 2 (fun _ => s) (D.d₃ 2))
        (fun C g => IsOnePI C ∧ IsLevelTwoInsertion C g) 9 p' p =
      shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P
        (E.withLevel 2 (fun _ => s) (E.d₃ 2)) p' p ε := by
  funext μ
  ext i j
  simp only [familyVertex, shapeAmplitude, Matrix.of_apply]
  apply congrArg ((1 / I) * ·)
  classical
  unfold selectedPart
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun C hC => congrArg _ ?_)
  have hc := (@Finset.mem_filter _ (fun C => IsOnePI C ∧ IsLevelTwoInsertion C g)
    (fun _ => Classical.propDecidable _) _ _).mp hC
  have hsel := hc.2.2
  refine TotalProof.LeptonE.contractionValue_transfer (Φ := leptonFlavors P H) (Φ' := flavors P) _ rfl hsel.1 g (fun t => ?_)
    _ _ _ _ _ _
  obtain ⟨t₀, ht₀, ht⟩ := hsel.2
  simp [TotalProof.LeptonE.EntriesEq, Counterterms.withLevel, ht t, ht₀]

/-- Split the family at the installed share into the raw graphs and the open-line
change evaluated in the electron theory. -/
theorem iia_vertex_split (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (E : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    familyVertex {P with ε} (leptonFlavors P H)
        (D.withLevel 2 (fun _ => s) (D.d₃ 2)) Family.IIa.select 9 p' p =
      rawIIa P H D p' p ε +
        (shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P E p' p ε -
         shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
          (Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) p' p ε) := by
  rw [← levelTwo_eq_openLine_sub P E E rfl s p' p hε, ← insertion_transfer P H D E s]
  funext μ
  ext i j
  simp only [familyVertex, rawIIa, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, ← mul_add]
  apply congrArg ((1 / I) * ·)
  rw [Shares.selectedPart_or (S := Family.IIa.select) (S₁ := fun C g => IsOnePI C ∧ IsSetIIa C g)
    (S₂ := fun C g => IsOnePI C ∧ IsLevelTwoInsertion C g) (fun C g _ =>
    ⟨by exact and_or_left, fun h => h.1.2.not_openLineOnly h.2.2.1⟩)]
  apply congrArg (· + _)
  apply Shares.selectedPart_congr
  intro N κ C g hg hs
  exact contractionValue_absent_level _ _ _ _ g 2 (hs.2.level_ne_two hg)
    (fun k hk => by simp [Counterterms.withLevel, hk]) _ _ _ _ _

/-- For an arbitrary real radial line, the five graphs have the indicated shell response. -/
theorem open_share_at (hp : ChainPilot.KS.Physical P) (E : Ct) (R : ℝ → ℝ)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (fun P E p' p ε =>
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P E p' p ε -
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
        (let s := Shares.shareOf P R; Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) p' p ε)
      ((Balance.sites P R / 2 : ℝ) : ℂ) η P E := by
  let s : OrderNine.Campaign.Donor.Slice :=
    ⟨(Shares.shareOf P R).1, (Shares.shareOf P R).2.1, (Shares.shareOf P R).2.2⟩
  let change : OrderNine.Campaign.Change := fun P E =>
    let s := Shares.shareOf P R
    Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E
  have hw := Balance.change_at OrderNine.openSector change
    (D := E) (OrderNine.open_at hp.toRegulated (change P E) (half_pos hη))
  have h := (OrderNine.open_at hp.toRegulated E (half_pos hη)).add hw.neg
  have he : OrderNine.openValue P E - OrderNine.openValue P (change P E) =
      ((Balance.sites P R / 2 : ℝ) : ℂ) := by
    change OrderNine.openValue P E - OrderNine.openValue P (Donor.remove s E) = _
    rw [Donor.subtract_share hp]
    congr 1
    simp only [s, Shares.shareOf, Donor.Slice.apply, Balance.sites, Donor.linearForm]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, he, add_halves] at h
  rw [← OrderNine.Campaign.open_job (T := OrderNine.Campaign.Ledger.roster), raw_V] at h
  exact h

end QED.FourLoop.MuonTau

end
end
