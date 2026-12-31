module

public import QED.FourLoop.MuonTau.ReduceIIc.Roster

/-! Marked spin and flavour factors, with the local fermion mass selected independently. -/

@[expose] public section

noncomputable section

open QED.WickModel
open QED.Graded QED.OrderNine
open QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Piece Ends Cell FieldsAt on)
open Complex QED.OneLoop

namespace QED.ChainPilot.Marked

variable {F : Type} {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {g : Grading κ}

/-- A local electron factor can be reused with the mass and entries of a chosen flavour. -/
def atMass (P : Params) (Φ : Lepton.Flavors F) (f : F) : Params :=
  { P with m := Φ.mass f }

def atTerms (D : Counterterms F) (f : F) : Ct where
  d₁ _ k := D.d₁ f k
  d₂ _ k := D.d₂ f k
  dm _ k := D.dm f k
  d₃ := D.d₃

/-- Every marked polarization piece has at most one closed cycle. -/
theorem Piece.cycle_subsingleton (A : Piece) : Subsingleton (Fin A.n) := by
  cases A <;> infer_instance

/-- Read the sole closed label if there is one. A local photon vertex reads no label. -/
def pieceFlavour (Φ : Lepton.Flavors F) (A : Piece) (x : Fin A.n → F) : F :=
  if h : 0 < A.n then x ⟨0,h⟩ else Φ.openLine

theorem pieceFlavour_eq (Φ : Lepton.Flavors F) (A : Piece) (x : Fin A.n → F)
    (j : Fin A.n) : pieceFlavour Φ A x = x j := by
  rw [pieceFlavour, dite_eq_left j.pos]
  let := Piece.cycle_subsingleton A
  exact congrArg x (Subsingleton.elim _ _)

/-- Reuse the electron-only local algebra with the mass of the physical or regulator copy. -/
def siteRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (A : Piece)
    (x : Fin A.n → F) (k : Momentum) (q : Fin A.d → Momentum) (a : Mixed.Duo) (s : Cell A) :=
  let f := pieceFlavour Φ A x
  Mixed.siteTerm (atMass P Φ f) (atTerms D f) A k q a (fun _ => .inl 0) s

def spinRead (P : Params) (Φ : Lepton.Flavors F) (A : Piece)
    (x : Fin A.n → F) (k : Momentum) (q : Fin A.d → Momentum) (s : Cell A) :=
  Mixed.spinTerm (atMass P Φ (pieceFlavour Φ A x)) A k q (fun _ => .inl 0) s

def pieceRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (A : Piece)
    (x : Fin A.n → F) (k : Momentum) (q : Fin A.d → Momentum) (a : Mixed.Duo) (s : Cell A) :=
  Mixed.pieceTerm (atMass P Φ (pieceFlavour Φ A x)) (atTerms D (pieceFlavour Φ A x)) A k q a
    (fun _ => .inl 0) s

/-- The graded local factor for the full flavour data. -/
def vertexRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction 1 1 κ) (g : Grading κ) (φ : Flavoring F κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ) (t : Fin N) : ℂ :=
  let lv := on g t
  let f := if h : κ t = .photonCt then Φ.openLine else φ ⟨t,h⟩
  let c := P.e ^ (2 * (lv + 1))
  Wick.vertexFactor P.e (c * D.d₁ f lv) (c * D.d₂ f lv) (c * D.dm f lv)
    (c * D.d₃ lv) (Φ.mass f) s.1 s.2.1 s.2.2
    (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p' - p) k) t

namespace Valid

variable (h : Valid X g)
include h
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (x : Loops H → F)
    (p' p : Momentum) (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

/-- At a fermion vertex the generic factor is the electron factor at its selected mass. -/
theorem vertexRead_fermion (v : Wick.FermionVertex κ) (f : F)
    (hf : h.paintFlavour P Φ x v = f) :
    vertexRead P Φ D C g (h.paintFlavour P Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) v.1 =
      Mixed.localVertex (atMass P Φ f) (atTerms D f) C g (h.flav (fun _ => .inl 0))
        p' p (h.mom p' p ℓ) (h.fields t d w) v.1 := by
  obtain ⟨j,rfl⟩ := h.fermions.surjective v
  have he : h.flav (fun _ => .inl 0) (X.v j) = .inl 0 := by rw [h.flav_at]; cases j <;> rfl
  simp only [vertexRead, Mixed.localVertex, (X.v j).2, ↓reduceDIte, hf, he,
    atMass, atTerms]
  rfl

/-- At a photon counterterm only the original photon entry is needed. -/
theorem vertexRead_photon (hw : Wired H) (i : Blank H) :
    vertexRead P Φ D C g (h.paintFlavour P Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) (X.z i) =
      Mixed.ctTerm P (atTerms D Φ.openLine) (H.A i.1).grade (feed H p' p ℓ i.1) (d.2 i.1) := by
  change _ = Mixed.ctTerm (atMass P Φ Φ.openLine) (atTerms D Φ.openLine)
    (H.A i.1).grade (feed H p' p ℓ i.1) (d.2 i.1)
  rw [← h.ct_vertex hw (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) (fun _ => .inl 0)
    p' p ℓ t d w i]
  · simp only [vertexRead, Mixed.localVertex, h.kind i, ↓reduceDIte, atMass, atTerms]
    rfl

/-- The generic local vertex product separates the open and closed factors. -/
theorem vertexRead_product (hw : Wired H) :
    (∏ v, vertexRead P Φ D C g (h.paintFlavour P Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) v) =
      (∏ j, atOpen (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d w.1 j) *
      ∏ i, siteRead P Φ D (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i)
        (pickLoop H ℓ i) (d.2 i) (w.2 i) := by
  rw [h.splits, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma, mul_assoc]
  have ho (j : Fin (H.m+1)) := h.vertexRead_fermion P Φ D x p' p ℓ t d w (X.v (.inl j))
    Φ.openLine (h.paintFlavour_open P Φ x j)
  have hi (i : Fin H.r) (j : Fin (H.A i).r) :
      vertexRead P Φ D C g (h.paintFlavour P Φ x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr ⟨i,j⟩)).1 =
        Mixed.node (atMass P Φ (pieceFlavour Φ (H.A i) (fun j => x ⟨i,j⟩)))
          (atTerms D (pieceFlavour Φ (H.A i) (fun j => x ⟨i,j⟩))) (.inl 0)
          (Mixed.indices (d.2 i) (w.2 i).1)
          ((H.A i).electron (feed H p' p ℓ i) (pickLoop H ℓ i) j)
          ((w.2 i).2.1 j) ((w.2 i).2.2 j) ((H.A i).rule j) := by
    rw [h.vertexRead_fermion P Φ D x p' p ℓ t d w (X.v (.inr ⟨i,j⟩))
      (pieceFlavour Φ (H.A i) (fun j => x ⟨i,j⟩)) (by
      rw [h.paintFlavour_closed, pieceFlavour_eq Φ _ _ ((H.A i).cycle j)])]
    exact h.inner_factor _ _ (fun _ => .inl 0) _ _ _ _ _ _ i j
  simp only [ho, h.open_factor, hi, h.vertexRead_photon P Φ D x p' p ℓ t d w hw,
    siteRead, Mixed.siteTerm, Finset.prod_mul_distrib]
  rfl

/-- The propagator product reads the same independently selected closed masses. -/
theorem electronRead_product :
    (∏ e : FermionLine C, (1 / I) * electronPropagator (Φ.mass (h.paintFlavour P Φ x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      spine (atMass P Φ Φ.openLine) H p' p ℓ w.1 *
        ∏ i, spinRead P Φ (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i) (pickLoop H ℓ i) (w.2 i) := by
  rw [h.prod_e, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [h.heads, h.tails, h.paintFlavour_open, h.paintFlavour_closed, h.fα, h.fβ, h.mom_e,
    side_e, head, tail, alpha, beta, Fin.cons_succ, Fin.snoc_castSucc, spinRead, Mixed.spinTerm,
    spine, atMass, flavors, Lepton.leptonFlavors, Params.mass]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change _ = (1 / I) * electronPropagator (Φ.mass (pieceFlavour Φ (H.A i)
    (fun j => x ⟨i,j⟩))) P.ε _ _ _
  rw [pieceFlavour_eq Φ _ _ ((H.A i).cycle j)]

end Valid
end QED.ChainPilot.Marked

end

end
