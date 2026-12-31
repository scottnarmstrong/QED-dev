module

public import QED.FourLoop.MuonTau.ReduceIIc.MarkedValue

/-! The signed, routed integrand as a product of complete inner flavour sums. -/

@[expose] public section

noncomputable section

open QED.WickModel QED.Graded QED.OrderNine
open QED.ChainPilot.Mixed (Piece Ends Cell FieldsAt on)
open QED.ChainProof.SetANest QED.TwoLoop
open Complex QED.OneLoop
open QED.TwoLoop.Enumeration QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink

namespace QED.ChainPilot.Marked

variable {F : Type} [Fintype F] [DecidableEq F] {N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction 1 1 κ} {H : Host} {X : Data C H} {g : Grading κ}

/-- The contribution of one inner piece after summing its complete flavour palette. -/
def innerRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (A : Piece)
    (k : Momentum) (q : Fin A.d → Momentum) (a : Mixed.Duo) :=
  (-1 : ℂ) ^ A.n * (1 / I) * Mixed.norm A.d *
    ∑ f : Fin A.n → F, (∏ i, (Φ.coeff (f i) : ℂ)) *
      ∑ s, pieceRead P Φ D A f k q a s

/-- Full host integrand before any integration, with independent signed inner sums. -/
def rawRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (H : Host)
    (p' p : Momentum) (t : Ends) (ℓ : Fin H.l → Momentum) :=
  ∑ d, Mixed.norm H.s * onHost (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d *
    ∏ i, I * innerRead P Φ D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i)

namespace Valid

variable (h : Valid X g)
include h
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (x : Loops H → F)
    (p' p : Momentum) (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

omit [Fintype F] [DecidableEq F] in
/-- The factors of one spin assignment are independent on the marked pieces. -/
theorem pointRead (hw : Wired H) :
    ((∏ v, vertexRead P Φ D C g (h.paintFlavour P Φ x) p' p (h.mom p' p ℓ) (h.fields t d w) v) *
    (∏ e : FermionLine C, (1 / I) * electronPropagator (Φ.mass (h.paintFlavour P Φ x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ u : PhotonLine C, (1 / I) * photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr u))
      ((h.fields t d w).2.2 u.1) ((h.fields t d w).2.2 u.head))) =
    spinPath (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d w.1 *
      ∏ i, pieceRead P Φ D (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i)
        (pickLoop H ℓ i) (d.2 i) (w.2 i) := by
  rw [h.vertexRead_product P Φ D x p' p ℓ t d w hw, h.electronRead_product P Φ x p' p ℓ t d w,
    h.photon_product P p' p ℓ t d w]
  simp only [pieceRead, Mixed.pieceTerm, spinRead, siteRead, spinPath, Finset.prod_mul_distrib,
    atMass, Mixed.internalTerm, Mixed.light, Marked.links]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Separating the spin sums uses the same finite equivalence as the electron proof. -/
theorem amplitudeRead (hw : Wired H) :
    Graded.contractionAmplitude P Φ D C (h.paintFlavour P Φ x) g (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      ∑ d, onHost (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d *
        ∏ i, ∑ s, pieceRead P Φ D (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i)
          (pickLoop H ℓ i) (d.2 i) s := by
  classical
  rw [Graded.contractionAmplitude, h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (independent (spinPath (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d)
    (fun i s => pieceRead P Φ D (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i)
      (pickLoop H ℓ i) (d.2 i) s))
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (t.1, t.2.1, t.2.2) = t by rcases t with ⟨a,b,c⟩; rfl]
  have hh := h.pointRead P Φ D x p' p ℓ t d w hw
  simp only [vertexRead, Mixed.on] at hh ⊢
  refine Eq.trans ?_ hh
  congr 1
  exact Finset.prod_congr (congrArg (@Finset.univ (PhotonLine C)) (Subsingleton.elim _ _)) (fun _ _ => rfl)

omit x d w in
/-- Factor the signed flavour sum before either stage of integration. -/
theorem integrandRead (hw : Wired H) :
    (fermionSign C : ℂ) * routedIntegrand P Φ D C g H.l (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      rawRead P Φ D H p' p t ℓ := by
  classical
  rw [routedIntegrand, Graded.regulatedAmplitude, h.sum_paintFlavour P Φ, h.signs]
  change _ * (Mixed.norm H.l * _) = _
  have hremove (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (a : Mixed.Duo) :
      I * innerRead P Φ D A k q a = (-1 : ℂ) ^ A.n * Mixed.norm A.d *
        ∑ f : Fin A.n → F, (∏ i, (Φ.coeff (f i) : ℂ)) * ∑ s, pieceRead P Φ D A f k q a s := by
    unfold innerRead
    field_simp
  simp only [h.normalization, h.amplitudeRead P Φ D _ p' p ℓ t hw, rawRead, hremove]
  conv_lhs => arg 2; arg 2; arg 2; ext; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let W (i : Fin H.r) (f : Fin (H.A i).n → F) :=
    (∏ j, (Φ.coeff (f j) : ℂ)) * ∑ s, pieceRead P Φ D (H.A i) f (feed H p' p ℓ i)
      (pickLoop H ℓ i) (d.2 i) s
  have hprod : (∑ x : Loops H → F, ∏ i, W i (fun j => x ⟨i,j⟩)) = ∏ i, ∑ f, W i f := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.piCurry (fun (i : Fin H.r) (_ : Fin (H.A i).n) => F))
      _ _ (fun _ => rfl)
  have he : (∑ x : Loops H → F, (∏ j, (Φ.coeff (x j) : ℂ)) *
      (onHost (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d *
        ∏ i, ∑ s, pieceRead P Φ D (H.A i) (fun j => x ⟨i,j⟩) (feed H p' p ℓ i)
          (pickLoop H ℓ i) (d.2 i) s)) =
      onHost (atMass P Φ Φ.openLine) (atTerms D Φ.openLine) H p' p ℓ t d * ∏ i, ∑ f, W i f := by
    rw [← hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sigma, show (∏ i, W i (fun j => x ⟨i,j⟩)) = _ from Finset.prod_mul_distrib]
    ring
  simp only [he, W, Finset.prod_mul_distrib]
  ring

omit x d w in
/-- The actual signed value is the energy-first integral of the factored integrand. -/
theorem valueRead (hw : Wired H) (hc : Conserved X) (hi : Invertible X) :
    (fermionSign C : ℂ) * Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (rawRead P Φ D H p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C g h.loops (h.mom p' p)
    (h.conserved hc p' p) (matrix X) hi.unit (offset X p' p) (h.map p' p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrandRead P Φ D p' p · t hw))

end Valid
end QED.ChainPilot.Marked

end

end
