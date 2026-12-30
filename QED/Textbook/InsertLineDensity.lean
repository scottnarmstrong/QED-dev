/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLineAmplitude
public import QED.Textbook.InsertLineContour
public import QED.Textbook.InsertContactDensity

/-!
# The correspondence of locally inserted densities
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- A marked internal fermion line gives the density of the explicitly labelled
subdivision with a zero-momentum photon, on its transported imaginary-energy
contour. The number of independent loop momenta and the measure are preserved. -/
theorem ordinary_density_correspondence
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (f : FermionLine C)
    (hc : IsOnePI C) (_he : 0 < nf + na)
    (hm : (∑ i, po i) = (∑ i, pi i) + ∑ j, q j)
    (hclear : LineClear P Φ po pi q C 0) :
    ∃ (h : n (appendInsertion C f) = n C)
      (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Fin (n C) → Vec),
      IsUnit M.det ∧
      LineClear P Φ po pi (Fin.snoc q 0) (appendInsertion C f)
        (fun _ j => c (Fin.cast h j) 0) ∧
      ∀ x : Loops (n C),
        markedDensity P Φ D C g po pi q a b μ ν (.inl f) x =
          originalDensity P Φ D (appendInsertion C f) (appendGrading g)
            po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
            (fun _ j => c (Fin.cast h j) 0)
            (fun j => matAct M x (Fin.cast h j) +
              Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) := by
  let B := appendInsertion C f
  let h := appendInsertion_loops f hc
  obtain ⟨M, c, hM, hr⟩ := appendInsertion_affine f po pi q hc hm
  let θ : Shift (n B) := fun _ j => c (Fin.cast h j) 0
  have hB : LineClear P Φ po pi (Fin.snoc q 0) B θ := by
    refine ⟨continuous_const, ?_⟩
    intro i
    obtain ⟨m, δ, hg, hmass⟩ := hclear.allowance (sourceLine f i)
    obtain ⟨δ', hg'⟩ := ordinary_gap_transport f po pi q h M c hM hr i m δ hg
    exact ⟨m, δ', hg', fun M hM => hmass M ((append_carried P Φ f i M).mp hM)⟩
  refine ⟨h, M, c, hM, hB, ?_⟩
  intro x
  let y : Loops (n B) := fun j => matAct M x (Fin.cast h j) +
    Fin.cons 0 (Fin.tail (c (Fin.cast h j)))
  let w := imaginaryMomenta C po pi q 0 x
  have hw : imaginaryMomenta B po pi (Fin.snoc q 0) θ y =
      fun i => w (sourceLine f i) := by
    funext i
    exact ordinary_momenta_transport f po pi q h M c hr x i
  have hs : LineSafe P Φ w := contactImaginarySafe C P Φ po pi q 0 hclear x
  have ha := ordinary_amplitude P Φ D g pi q w a b μ ν f hs
  unfold markedDensity originalDensity
  change _ * markedAmplitude P Φ D C g pi q a b μ w ν (some (.inl f)) =
    ((((2 * Real.pi) ^ (4 * n B) : ℝ) : ℂ)⁻¹) *
      amplitude P Φ D (appendGrading g) pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
        (imaginaryMomenta B po pi (Fin.snoc q 0) θ y) 0
  rw [ha, hw, show n B = n C from h]

/-- Every local propagator or kinetic insertion is the density of an enlarged
proper graph with the stated charge order, weight and affine contour change. -/
theorem marked_density_correspondence :
    MarkedDensityCorrespondence (F := F) (κ := κ) (nf := nf) (na := na) := by
  intro P Φ D C g po pi q a b μ ν m hc he hm hclear hshare hmark
  rcases m with f | t
  · obtain ⟨h, M, c, hM, hB, hd⟩ :=
      ordinary_density_correspondence P Φ D C g po pi q a b μ ν f hc he hm hclear
    refine ⟨N + 1, appendGauge κ, appendInsertion C f, h, appendGrading g, M, c,
      appendInsertion_onePI f hc, hM, hB, gradedOrder_append g, ?_⟩
    intro x
    simpa only [one_mul] using hd x
  · exact contact_marked_density_correspondence P Φ D C g po pi q a b μ ν t hc hclear
      hshare (hmark t rfl)

end

end QED.Textbook.Insertion

end
