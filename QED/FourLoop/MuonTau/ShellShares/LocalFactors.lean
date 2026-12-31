module

public import QED.FourLoop.MuonTau.ShellShares.FlavourPiece

/-! Reading the local factors of the routed graph with its true flavour and
counterterm at each vertex. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel Graded
open Lepton (HeavyLepton leptonFlavors)
open OrderNine (Ct lower)
open ChainPilot ChainPilot.Marked
open Mixed (Piece Id Duo FieldsAt Match on)
open TwoLoop.Insertion TwoLoop.Relabel TwoLoop.Bridge
open PowerCounting GradedProof.X0
open Dirac OneLoop ChainProof.SetCLink ChainProof.Enum
open scoped TwoLoop.Enumeration

noncomputable section

variable {N na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 na κ}
variable {F : Type} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {g : Grading κ} (φ : Flavoring F κ) (p : Fin 1 → Momentum) (q : Fin na → Momentum)
variable (k : Line C → Momentum) (s : FieldsAt κ)

/-- The exact inner vertex of a routed piece at level zero. -/
theorem flavour_at_node {A : Piece} (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ)
    (u : A.Rule) (hr : Match v a u) (hg : on g v.1 = 0) :
    allAt P Φ D g s.1 s.2.1 s.2.2 p q k φ v.1 =
      flavourNode P Φ D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C p k v) (s.1 v) (s.2.1 v) u := by
  simp only [allAt, vertex, flOf, show level g v.1 = 0 from hg, v.2, ↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk, flavourNode, Function.comp_apply, he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := (a b).2.isLt.trans_eq (by rw [hv,hk]; rfl)
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_ext hv (by change _ = 0; omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk, flavourNode, Function.comp_apply, he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr, flavourNode]
    rfl

/-- The open-line rule has an optional external photon port. -/
def flavourOpenNode {b : ℕ} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (l : Option (Fin b) → Id) (k : Momentum) (i j : Id) : Rule b → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e ^ 2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => -I * fermionCtMatrix (P.e ^ 2 * D.d₂ f 0) (P.e ^ 2 * D.dm f 0) (Φ.mass f) k i j

/-- The exact open vertex at level zero. -/
theorem flavour_at_open {B : Host} (v : Wick.FermionVertex κ) (a : Option (Fin B.b) → Wick.PhotonSlot κ)
    (u : Rule B.b) (hr : OpenRule (H := B) v a u) (hg : on g v.1 = 0) :
    allAt P Φ D g s.1 s.2.1 s.2.2 p q k φ v.1 =
      flavourOpenNode P Φ D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C p k v) (s.1 v) (s.2.1 v) u := by
  simp only [allAt, vertex, flOf, show level g v.1 = 0 from hg, v.2, ↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk, flavourOpenNode, Function.comp_apply, he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := (a b).2.isLt.trans_eq (by rw [hv,hk]; rfl)
    have he : a b = pg κ v.1 (by rw [hk]; decide) := ps_ext hv (by change _ = 0; omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk, flavourOpenNode, Function.comp_apply, he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr, flavourOpenNode]
    rfl

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct}

/-- The open factor is the factor of the electron block. -/
theorem openNode_agree (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (LeptonFamilies.own P H b) (E b))
    {B : ℕ} (l : Option (Fin B) → Id) (k : Momentum) (i j : Id) (u : Rule B) :
    flavourOpenNode P (leptonFlavors P H) D (leptonFlavors P H).openLine l k i j u =
      openNode P (E none) OrderNine.electron l k i j u := by
  obtain ⟨h₁,h₂,hₘ⟩ := block_fermion_terms hp hd none (he none) OrderNine.electron
  change D.d₁ (.inl 0) 0 = (E none).d₁ OrderNine.electron 0 at h₁
  change D.d₂ (.inl 0) 0 = (E none).d₂ OrderNine.electron 0 at h₂
  change D.dm (.inl 0) 0 = (E none).dm OrderNine.electron 0 at hₘ
  have ho : (leptonFlavors P H).openLine = .inl 0 := rfl
  cases u <;> simp only [flavourOpenNode, openNode, ho, h₁, h₂, hₘ]
  rfl

/-- Replacing the data at a photon counterterm by the single-flavour data with
the same photon coefficient gives its local vertex unchanged. -/
def photonTerms (D' : Counterterms F) : Ct :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, D'.d₃⟩

theorem allAt_photonCt (D' : Counterterms F) (φ' : Flavoring OrderNine.Fields κ)
    (p' : Fin 1 → Momentum) (q' : Fin na → Momentum) (t : Fin N) (ht : κ t = .photonCt) :
    allAt P Φ D' g s.1 s.2.1 s.2.2 p' q' k φ t =
      allAt P (OrderNine.flavors P) (photonTerms D') g s.1 s.2.1 s.2.2 p' q' k φ' t := by
  simp only [allAt, vertex, flOf, ht, ↓reduceDIte,
    vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ ht, photonTerms]

end
end QED.FourLoop.MuonTau

end
