module

public import QED.FourLoop.MuonTau.ReduceIIa.InnerRead

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex
open QED.WickModel (Params Contraction fermionSign)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Graded
open QED.OrderNine (Ct)
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends Piece)
open QED.ChainProof.SetANest (routedIntegrand)

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {B : Host} {X : Data C B} {g : Grading κ}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- With one marked site there is at most one closed cycle. -/
theorem single_mark_cycles (h : B.r = 1) : Subsingleton (Loops B) := by
  constructor
  rintro ⟨i,j⟩ ⟨i',j'⟩
  have hi : i = i' := Fin.ext (by have e := i.isLt; have e' := i'.isLt; omega)
  subst i'
  have hA : (B.A i).n ≤ 1 := by cases B.A i <;> simp
  have hj : j = j' := Fin.ext (by have e := j.isLt; have e' := j'.isLt; omega)
  subst j'
  rfl

/-- The second-order insertion in an II(a) host is one of the checked pieces. -/
theorem iia_host_piece {N : ℕ} (hB : B ∈ hostsIIa N) (i : Fin B.r) :
    ((B.A i).n = 1 ∧ (B.A i).c = 0) ∨ ∃ j : Fin 2, B.A i = .tree 1 j := by
  obtain ⟨a, b, h⟩ := iia_host_picture hB
  let prop (p : Coil.Panel.Picture) := ∀ i : Fin p.r,
    ((p.parts i).n = 1 ∧ (p.parts i).c = 0) ∨ ∃ j : Fin 2, p.parts i = .tree 1 j
  have h' : prop (Coil.Panel.picture B) := by
    rw [show Coil.Panel.picture B = Coil.Panel.entry Coil.Panel.shapesIIa Coil.Panel.single (a,b) from h]
    simp only [prop, Coil.Panel.entry]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change ((Mixed.second b).n = 1 ∧ (Mixed.second b).c = 0) ∨ ∃ j : Fin 2, Mixed.second b = .tree 1 j
    fin_cases b <;> simp [Mixed.second]
  exact h' i

omit [Fintype F] [DecidableEq F] in
/-- The complete spin sum at a one-mark host, with independently painted
closed-loop labels and the open-line data evaluated in an electron theory. -/
theorem amplitude_painted (h : Valid X g) (hw : Wired B) (hB : B.r = 1)
    (P : Params) (Φ : Flavors F) (D : Counterterms F) (E : Ct)
    (hm : Φ.mass Φ.openLine = P.m)
    (he : D.d₁ Φ.openLine 0 = E.d₁ (.inl 0) 0 ∧ D.d₂ Φ.openLine 0 = E.d₂ (.inl 0) 0 ∧
      D.dm Φ.openLine 0 = E.dm (.inl 0) 0)
    (x : Loops B → F) (p' p : Momentum) (ℓ : Fin B.l → Momentum) (t : Ends) :
    contractionAmplitude P Φ D C (markedFlavor h P Φ x) g (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      ∑ d, onHost P E B p' p ℓ t d *
        ∏ i, ∑ w, Mixed.pieceTerm (paintParams P Φ (pickLabel Φ (B.A i) (fun j => x ⟨i,j⟩)))
          (paintTerms Φ D (pickLabel Φ (B.A i) (fun j => x ⟨i,j⟩))) (B.A i)
          (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) (fun _ => .inl 1) w := by
  have := single_mark_cycles hB
  have ha : ∃ a, ∀ j, x j = a := by
    by_cases h : Nonempty (Loops B)
    · obtain ⟨j⟩ := h
      exact ⟨x j, fun k => congrArg x (Subsingleton.elim k j)⟩
    · exact ⟨Φ.openLine, fun j => (h ⟨j⟩).elim⟩
  obtain ⟨a,ha⟩ := ha
  rw [amplitude_marked_paint h hw P Φ D x a ha]
  refine Finset.sum_congr rfl fun d _ => congrArg₂ (· * ·)
    (painted_host P Φ D a E hm he B p' p ℓ t d) ?_
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  exact painted_cell_eq P Φ D (B.A i) (fun j => x ⟨i,j⟩) a (fun j => ha ⟨i,j⟩) _ _ _ w

omit [DecidableEq F] in
/-- A finite independent sum over all marked sites. -/
theorem painting_product (G : (i : Fin B.r) → (Fin (B.A i).n → F) → ℂ) :
    (∑ x : Loops B → F, ∏ i, G i (fun j => x ⟨i,j⟩)) = ∏ i, ∑ f, G i f := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry (fun (i : Fin B.r) (_ : Fin (B.A i).n) => F))
    _ _ (fun _ => rfl)

/-- The complete marked integrand contains the independently summed inner
polarization and the unchanged open host. -/
def paintedRaw (P : Params) (Φ : Flavors F) (D : Counterterms F) (E : Ct)
    (B : Host) (p' p : Momentum) (t : Ends) (ℓ : Fin B.l → Momentum) :=
  ∑ d, Mixed.norm B.s * onHost P E B p' p ℓ t d *
    ∏ i, I * paintedInner P Φ D (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i)

omit [DecidableEq F] in
private theorem I_painted (P : Params) (Φ : Flavors F) (D : Counterterms F)
    (A : Piece) (k : Momentum) (q : Fin A.d → Momentum) (a : Mixed.Duo) :
    I * paintedInner P Φ D A k q a = (-1 : ℂ) ^ A.n * Mixed.norm A.d *
      ∑ x : Fin A.n → F, (∏ j, (Φ.coeff (x j) : ℂ)) *
        ∑ w, Mixed.pieceTerm (paintParams P Φ (pickLabel Φ A x))
          (paintTerms Φ D (pickLabel Φ A x)) A k q a (fun _ => .inl 1) w := by
  unfold paintedInner
  field_simp

/-- Route the general coloured graph into the marked host integrand, retaining
its fermion sign and all integration normalization factors. -/
theorem integrand_painted (h : Valid X g) (hw : Wired B) (hB : B.r = 1)
    (P : Params) (Φ : Flavors F) (D : Counterterms F) (E : Ct)
    (hm : Φ.mass Φ.openLine = P.m)
    (he : D.d₁ Φ.openLine 0 = E.d₁ (.inl 0) 0 ∧ D.d₂ Φ.openLine 0 = E.d₂ (.inl 0) 0 ∧
      D.dm Φ.openLine 0 = E.dm (.inl 0) 0)
    (p' p : Momentum) (t : Ends) (ℓ : Fin B.l → Momentum) :
    (fermionSign C : ℂ) * routedIntegrand P Φ D C g B.l (fun _ => p) (fun _ => p' - p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      paintedRaw P Φ D E B p' p t ℓ := by
  classical
  rw [routedIntegrand, regulatedAmplitude, marked_sum h P Φ]
  change _ * (Mixed.norm B.l * _) = _
  simp only [h.signs, h.normalization, amplitude_painted h hw hB P Φ D E hm he, paintedRaw, I_painted]
  conv_lhs => arg 2; arg 2; arg 2; ext; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let W := fun (i : Fin B.r) (f : Fin (B.A i).n → F) =>
    (∏ j, (Φ.coeff (f j) : ℂ)) * ∑ w, Mixed.pieceTerm (paintParams P Φ (pickLabel Φ (B.A i) f))
      (paintTerms Φ D (pickLabel Φ (B.A i) f)) (B.A i) (feed B p' p ℓ i) (pickLoop B ℓ i)
        (d.2 i) (fun _ => .inl 1) w
  have hsum : (∑ x : Loops B → F, (∏ j, (Φ.coeff (x j) : ℂ)) *
      (onHost P E B p' p ℓ t d * ∏ i, ∑ w,
        Mixed.pieceTerm (paintParams P Φ (pickLabel Φ (B.A i) (fun j => x ⟨i,j⟩)))
          (paintTerms Φ D (pickLabel Φ (B.A i) (fun j => x ⟨i,j⟩))) (B.A i)
          (feed B p' p ℓ i) (pickLoop B ℓ i) (d.2 i) (fun _ => .inl 1) w)) =
      onHost P E B p' p ℓ t d * ∏ i, ∑ f, W i f := by
    rw [← painting_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sigma, show (∏ i, W i (fun j => x ⟨i,j⟩)) = _ from Finset.prod_mul_distrib]
    ring
  rw [hsum]
  simp only [W, Finset.prod_mul_distrib]
  ring

end QED.FourLoop.MuonTau

end
end
