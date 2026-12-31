module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.Groups.ShareBridge
public import QED.TotalProof.LeptonETransfer

/-! Split off the level-two open-line terms without changing the closed-loop graphs. -/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI Line)
open QED.Graded
open QED.OrderNine
open QED.OrderNine.Campaign
open QED.Lepton (HeavyLepton leptonFlavors)
open Complex

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The electron block satisfies the assumptions of the one-species open-line calculation. -/
theorem Physical.electronPhysical (hp : Physical P H) : ChainPilot.KS.Physical P :=
  ⟨⟨hp.he, hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.electron.first,
    hp.electron.second, hp.electron.charge, hp.electron.mass⟩, hp.ordered, hp.small⟩

/-- Changing a level absent from a grading preserves the value of that contraction. -/
theorem contractionValue_withLevel {F : Type} [Fintype F] [DecidableEq F]
    (X : Params) (Φ : Lepton.Flavors F) (E : Counterterms F)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ)
    {k : ℕ} (h : ∀ t, g t ≠ k) (s : F → ℝ × ℝ × ℝ) (a : ℝ)
    (p' p : Momentum) (μ i j : Fin 4) :
    contractionValue X Φ (E.withLevel k s a) C g (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) =
      contractionValue X Φ E C g (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) := by
  have he (φ : Flavoring F κ) (l : Line C → Momentum) :
      contractionAmplitude X Φ (E.withLevel k s a) C φ g (fun _ => p) (fun _ => p' - p) l
          (fun _ => i) (fun _ => j) (fun _ => μ) =
        contractionAmplitude X Φ E C φ g (fun _ => p) (fun _ => p' - p) l
          (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : κ t = .gauge
    · exact GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht
    · simp only [ht, ↓reduceDIte, Counterterms.withLevel, ite_eq_right (h ⟨t, ht⟩)]
  simp only [contractionValue, regulatedAmplitude, he]

/-- A disjoint pair of selections contributes the sum of the two vertices. -/
theorem familyVertex_or {F : Type} [Fintype F] [DecidableEq F]
    (X : Params) (Φ : Lepton.Flavors F) (E : Counterterms F) (S T : Selection)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      ¬ (S C g ∧ T C g)) (K : ℕ) (p' p : Momentum) :
    familyVertex X Φ E (fun C g => S C g ∨ T C g) K p' p =
      familyVertex X Φ E S K p' p + familyVertex X Φ E T K p' p := by
  classical
  funext μ
  ext i j
  simp only [familyVertex, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, ← mul_add]
  refine congrArg _ ?_
  unfold selectedPart
  simp only [← mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g _ => ?_)
  rw [← Finset.sum_union]
  · congr 1
    ext C
    simp
  · exact Finset.disjoint_left.mpr fun C hS hT => h C g
      ⟨(Finset.mem_filter.mp hS).2, (Finset.mem_filter.mp hT).2⟩

/-- The raw II(c) selection is independent of the installed level-two triple. -/
theorem chainVertex_withLevel (X : Params) (Φ : Lepton.Flavors (Flavour n)) (E : Terms n)
    (s : Flavour n → ℝ × ℝ × ℝ) (a : ℝ) (p' p : Momentum) :
    familyVertex X Φ (E.withLevel 2 s a) (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p =
      familyVertex X Φ E (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p := by
  classical
  funext μ
  ext i j
  simp only [familyVertex, Matrix.of_apply, selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _ ?_))
  exact contractionValue_withLevel X Φ E C g
    ((Finset.mem_filter.mp hC).2.2.level_ne_two (Finset.mem_filter.mp hg).2) s a p' p μ i j

/-- Use the electron open-line entries as counterterms in the one-species theory. -/
def electronTerms (D : Terms n) : Ct where
  d₁ _ k := D.d₁ (.inl 0) k
  d₂ _ k := D.d₂ (.inl 0) k
  dm _ k := D.dm (.inl 0) k
  d₃ := D.d₃

/-- Since the five counterterm terms contain no closed cycles, their flavour set can be reduced. -/
theorem insertionVertex_electron (X : Params) (H : Fin n → HeavyLepton) (E : Terms n)
    (s : ℝ × ℝ × ℝ) (p' p : Momentum) :
    familyVertex X (leptonFlavors X H) (E.withLevel 2 (fun _ => s) (E.d₃ 2))
        (fun C g => IsOnePI C ∧ IsLevelTwoInsertion C g) 9 p' p =
      familyVertex X (flavors X) ((electronTerms E).withLevel 2 (fun _ => s) (E.d₃ 2))
        (fun C g => IsOnePI C ∧ IsLevelTwoInsertion C g) 9 p' p := by
  funext μ
  ext i j
  simp only [familyVertex, Matrix.of_apply]
  rw [TotalProof.LeptonE.selectedPart_transfer (D' := (electronTerms E).withLevel 2 (fun _ => s) (E.d₃ 2)) X (by rfl :
      (leptonFlavors X H).mass (leptonFlavors X H).openLine = (flavors X).mass (flavors X).openLine)
    (fun k => by simp [TotalProof.LeptonE.EntriesEq, leptonFlavors, flavors, electronTerms,
      Counterterms.withLevel]) _ (fun _ _ h => h.2.1)]

/-- The actual selected family is the raw heavy-flavour part plus the electron donor difference. -/
theorem chainVertex_split (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    familyVertex { P with ε } (leptonFlavors P H) (Family.IIc.terms P H D)
        Family.IIc.select 9 p' p =
      familyVertex { P with ε } (leptonFlavors P H) D
        (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p +
      (openSector P (electronTerms D) p' p ε -
        openSector P (Donor.remove ⟨(Family.IIc.share P H).1,
          (Family.IIc.share P H).2.1, (Family.IIc.share P H).2.2⟩ (electronTerms D)) p' p ε) := by
  let s := Family.IIc.share P H
  have hsel : (Family.IIc.select : Selection) = (fun {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 1 1 κ) (g : Grading κ) =>
        (IsOnePI C ∧ IsSetIIc C g) ∨ (IsOnePI C ∧ IsLevelTwoInsertion C g)) := by
    funext N κ C g
    exact propext and_or_left
  rw [hsel, familyVertex_or _ _ _ _ _ (fun _ _ h => h.1.2.not_openLineOnly h.2.2.1),
    Family.terms, chainVertex_withLevel]
  change _ + familyVertex { P with ε } (leptonFlavors { P with ε } H)
      (D.withLevel 2 (fun _ => s) (D.d₃ 2)) _ 9 p' p = _
  rw [insertionVertex_electron]
  exact congrArg (_ + ·) (levelTwo_eq_openLine_sub P (electronTerms D) (electronTerms D)
    rfl s p' p hε)

end QED.FourLoop.MuonTau

end
