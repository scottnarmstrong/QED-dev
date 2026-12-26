/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixConstrain

/-!
# Local factors of a dressed photon at strictly positive prescription
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

noncomputable def localVertex (P : Params) (D : Ct) (C : Contraction 1 1 κ) (gr : Graded.Grading κ)
    (φ : Graded.Flavoring Fields κ) (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (i : Fin N) : ℂ :=
  let lv := on gr i
  let f := if h : κ i = .photonCt then (flavors P).openLine else φ ⟨i,h⟩
  let c := P.e ^ (2*(lv+1))
  Wick.vertexFactor P.e (c * D.d₁ f lv) (c * D.d₂ f lv) (c * D.dm f lv)
    (c * D.d₃ lv) ((flavors P).mass f) s.1 s.2.1 s.2.2
    (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p'-p) k) i

noncomputable def node (P : Params) (D : Ct) (f : Fields) (l : A.Photon → Id)
    (k : Momentum) (i j : Id) : A.Rule → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => -I * fermionCtMatrix (P.e^2 * D.d₂ f 0) (P.e^2 * D.dm f 0)
      ((flavors P).mass f) k i j

noncomputable def ctTerm (P : Params) (D : Ct) (g : ℕ) (k : Momentum) (a : Duo) :=
  photonCtFactor (P.e^(2*(g+1))*D.d₃ g) k a.1 a.2

noncomputable def siteTerm (P : Params) (D : Ct) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) (f : Colors A) (s : Cell A) :=
  (∏ i, node P D (f (A.cycle i)) (indices a s.1) (A.electron k q i)
    (s.2.1 i) (s.2.2 i) (A.rule i)) * ∏ _ : Fin A.c, ctTerm P D A.grade k a

noncomputable def spinTerm (P : Params) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (f : Colors A) (s : Cell A) :=
  ∏ i, (1/I) * electronPropagator ((flavors P).mass (f (A.cycle i))) P.ε
    (A.electron k q i) (s.2.2 i) (s.2.1 (A.next i))

noncomputable def light (P : Params) (k : Momentum) (i j : Id) :=
  (1/I) * photonPropagator P.mγ P.Λ P.ε k i j

noncomputable def internalTerm (P : Params) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (s : Cell A) :=
  ∏ i, light P (A.photon k q i) (s.1 i).1 (s.1 i).2

noncomputable def links (P : Params) (k : Momentum) (d : Keys) :=
  light P k d.1.1 d.2.1.1 * light P k d.2.1.2 d.2.2.1 * light P k d.2.2.2 d.1.2

noncomputable def pieceTerm (P : Params) (D : Ct) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) (f : Colors A) (s : Cell A) :=
  siteTerm P D A k q a f s * spinTerm P A k q f s * internalTerm P A k q s

noncomputable def norm (n : ℕ) := (((2*π)^(4*n):ℝ):ℂ)⁻¹

noncomputable def inner (P : Params) (D : Ct) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) :=
  (-1:ℂ)^A.n * (1/I) * norm A.d *
    ∑ f, weight P f * ∑ s, pieceTerm P D A k q a f s

noncomputable def outer (P : Params) (p' p k : Momentum) (t : Ends) (d : Keys) :=
  norm 1 * Spectral.Path.op P p' p (-k) t.2.2 t.1 t.2.1 d.1.1 d.1.2 * (I^2 * links P k d)

noncomputable def raw (P : Params) (D : Ct) (A B : Piece) (p' p : Momentum) (t : Ends)
    (ℓ : Fin (L A B) → Momentum) :=
  ∑ d, outer P p' p (ℓ 0) t d *
    inner P D A (ℓ 0) (qa ℓ) d.2.1 * inner P D B (ℓ 0) (qb ℓ) d.2.2

end QED.ChainPilot.Mixed
end
