module

public import QED.FourLoop.MuonTau.ReduceIIa.MarkedColor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex
open QED.WickModel (Params Contraction Line FermionLine)
open QED.Graded
open QED.OrderNine (Fields Ct flavors)
open QED.ChainPilot
open QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends)

namespace QED.FourLoop.MuonTau

variable {F : Type} {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {B : Host} {X : Data C B} {g : Grading κ}

/-- Use the first non-electron label to read the flavour at the single marked cycle. -/
def paintLabel (Φ : Lepton.Flavors F) (a : F) (f : Fields) : F :=
  if f = .inl 0 then Φ.openLine else a

/-- Auxiliary parameters for evaluating a single painted integrand. -/
def paintParams (P : Params) (Φ : Lepton.Flavors F) (a : F) : Params :=
  {P with m := Φ.mass Φ.openLine, M₁ := Φ.mass a, M₂ := Φ.mass a}

/-- Auxiliary counterterms for the same painted integrand. -/
def paintTerms (Φ : Lepton.Flavors F) (D : Counterterms F) (a : F) : Ct where
  d₁ f k := D.d₁ (paintLabel Φ a f) k
  d₂ f k := D.d₂ (paintLabel Φ a f) k
  dm f k := D.dm (paintLabel Φ a f) k
  d₃ := D.d₃

theorem paint_mass (P : Params) (Φ : Lepton.Flavors F) (a : F) (f : Fields) :
    Φ.mass (paintLabel Φ a f) = (flavors (paintParams P Φ a)).mass f := by
  rcases f with j | ⟨i, j⟩
  · fin_cases j <;> simp [paintLabel, paintParams, flavors, Lepton.leptonFlavors, Params.mass]
  · exact i.elim0

/-- Single-colour amplitudes can use the electron algebra at auxiliary mass and
counterterm parameters, as long as every vertex reads the corresponding flavour. -/
theorem contractionAmplitude_paint (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction 1 1 κ) (g : Grading κ) (φ : Flavoring Fields κ) (a : F)
    (p' p : Momentum) (k : Line C → Momentum) (t : Ends) :
    contractionAmplitude P Φ D C (paintLabel Φ a ∘ φ) g (fun _ => p) (fun _ => p' - p)
      k (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    contractionAmplitude (paintParams P Φ a) (flavors (paintParams P Φ a)) (paintTerms Φ D a)
      C φ g (fun _ => p) (fun _ => p' - p) k (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) := by
  have hm (f : Fields) := paint_mass P Φ a f
  simp only [paintParams] at hm
  unfold contractionAmplitude
  simp only [Function.comp_apply, paintParams, paintTerms, hm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  congr 3
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : κ v = .photonCt
  · simp [hv, paintLabel, flavors, Lepton.leptonFlavors, Params.mass]
  · simp only [hv, ↓reduceDIte, hm]

/-- At a host with one closed label, the general colour agrees with the
single painted label used in the checked spin factorization. -/
theorem markedFlavor_paint (h : Valid X g) (P : Params) (Φ : Lepton.Flavors F)
    (x : Loops B → F) (a : F) (ha : ∀ j, x j = a) :
    markedFlavor h P Φ x = paintLabel Φ a ∘ h.flav (fun _ => .inl 1) := by
  funext t
  obtain ⟨s, rfl⟩ := h.fermions.2 t
  rw [Function.comp_apply, h.flav_at]
  rcases s with i | ⟨i,j⟩
  · rw [markedFlavor_open]
    simp [tint, paintLabel]
  · rw [markedFlavor_closed, ha]
    simp [tint, paintLabel]

/-- The existing spin factorization therefore applies to the arbitrary-flavour
amplitude of each painted II(a) graph. -/
theorem amplitude_marked_paint (h : Valid X g) (hw : Wired B)
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (x : Loops B → F)
    (a : F) (ha : ∀ j, x j = a) (p' p : Momentum) (ℓ : Fin B.l → Momentum) (t : Ends) :
    contractionAmplitude P Φ D C (markedFlavor h P Φ x) g (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      ∑ d, onHost (paintParams P Φ a) (paintTerms Φ D a) B p' p ℓ t d *
        ∏ i, ∑ w, Mixed.pieceTerm (paintParams P Φ a) (paintTerms Φ D a) (B.A i)
          (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) (fun _ => .inl 1) w := by
  rw [markedFlavor_paint h P Φ x a ha, contractionAmplitude_paint]
  exact h.amplitude _ _ _ _ _ _ _ hw

end QED.FourLoop.MuonTau

end
end
