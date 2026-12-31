module

public import QED.FourLoop.MuonTau.ReduceIIa.PaintedAmplitude
public import QED.FourLoop.MuonTau.ReduceIIa.CountertermsRead

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex
open QED.WickModel (Params)
open QED.Graded
open QED.OrderNine (Fields Ct flavors lower)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainPilot
open QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Piece Ends Duo Cell)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {F : Type} {B : Host}

/-- The open spin sum reads only the open-line mass and the three first-level
entries. The auxiliary closed-line label has no effect on it. -/
theorem painted_host (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (a : F)
    (E : Ct) (hm : Φ.mass Φ.openLine = P.m)
    (he : D.d₁ Φ.openLine 0 = E.d₁ (.inl 0) 0 ∧ D.d₂ Φ.openLine 0 = E.d₂ (.inl 0) 0 ∧
      D.dm Φ.openLine 0 = E.dm (.inl 0) 0)
    (B : Host) (p' p : Momentum) (ℓ : Fin B.l → Momentum) (t : Ends) (d : Keys B) :
    onHost (paintParams P Φ a) (paintTerms Φ D a) B p' p ℓ t d =
      onHost P E B p' p ℓ t d := by
  have hv (y : Spin B) (i : Fin (B.m + 1)) :
      atOpen (paintParams P Φ a) (paintTerms Φ D a) B p' p ℓ t d y i =
        atOpen P E B p' p ℓ t d y i := by
    unfold atOpen
    cases B.rule i <;> simp [openNode, paintParams, paintTerms, paintLabel,
      flavors, Lepton.leptonFlavors, Params.mass, hm, he.1, he.2.1, he.2.2]
  simp only [onHost, spinPath, hv]
  simp only [spine, links, Mixed.light, paintParams, hm]

/-- For a fermion-loop polarization, every factor of the closed spin sum is
identical to its counterpart in the corresponding physical block. -/
theorem painted_piece (P Q : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (a : F)
    (E : Ct) (f : Fields) (hm : Φ.mass a = (flavors Q).mass f)
    (hp : P.e = Q.e ∧ P.mγ = Q.mγ ∧ P.Λ = Q.Λ ∧ P.ε = Q.ε)
    (he : D.d₁ a 0 = E.d₁ f 0 ∧ D.d₂ a 0 = E.d₂ f 0 ∧ D.dm a 0 = E.dm f 0)
    (A : Piece) (hc : A.c = 0) (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) (s : Cell A) :
    Mixed.pieceTerm (paintParams P Φ a) (paintTerms Φ D a) A k q b (fun _ => .inl 1) s =
      Mixed.pieceTerm Q E A k q b (fun _ => f) s := by
  have hv (i : Fin A.r) :
      Mixed.node (paintParams P Φ a) (paintTerms Φ D a) (.inl 1) (Mixed.indices b s.1)
        (A.electron k q i) (s.2.1 i) (s.2.2 i) (A.rule i) =
      Mixed.node Q E f (Mixed.indices b s.1) (A.electron k q i)
        (s.2.1 i) (s.2.2 i) (A.rule i) := by
    cases A.rule i <;> simp [Mixed.node, paintParams, paintTerms, paintLabel,
      flavors, Lepton.leptonFlavors, Params.mass, hm, hp.1, he.1, he.2.1, he.2.2]
  have hm' : (flavors (paintParams P Φ a)).mass (.inl 1) = (flavors Q).mass f := hm
  simp only [Mixed.pieceTerm, Mixed.siteTerm, hv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hc, pow_zero, Mixed.spinTerm, hm']
  simp only [Mixed.internalTerm, Mixed.light,
    paintParams, hp.2.1, hp.2.2.1, hp.2.2.2]

/-- Specialize the painted polarization spin factors to a single block of the
actual physical model. -/
theorem block_piece (hp : Physical P H) (hd : Lower P H D)
    (i : Option (Fin n)) (j : Fin 3) (E : Ct) (hE : lower (blockParamsIIa P H i) E)
    (A : Piece) (hc : A.c = 0) (k : Momentum) (q : Fin A.d → Momentum) (b : Duo) (s : Cell A) :
    Mixed.pieceTerm (paintParams P (leptonFlavors P H) (blockCopy i j))
      (paintTerms (leptonFlavors P H) D (blockCopy i j)) A k q b (fun _ => .inl 1) s =
        Mixed.pieceTerm (blockParamsIIa P H i) E A k q b (fun _ => .inl j) s := by
  apply painted_piece _ _ _ _ _ _ _ (block_mass i j) _ (block_levelZero hp hd i E hE j) _ hc
  cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

end QED.FourLoop.MuonTau

end
end
