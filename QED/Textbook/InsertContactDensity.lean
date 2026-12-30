/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactEntries

/-!
# The density identity for differentiated kinetic counterterms
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open scoped Classical Matrix

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} [Fintype F]

/-- The marked contact density equals the density of the explicitly constructed ordinary
graph with identical loop labels, multiplied by the common kinetic coefficient. -/
theorem contactDensity_eq
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (t : Wick.FermionVertex κ)
    (hclear : LineClear P Φ po pi q C 0)
    (hshare : ∀ f k, 2 * (k + 1) ≤ gradedOrder κ g → D.d₂ f k = D.d₂ Φ.openLine k)
    (ht : κ t.1 = .fermionCt) (x : Loops (n C)) :
    markedDensity P Φ D C g po pi q a b μ ν (.inr t) x =
      ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ Φ.openLine (level g t.1) : ℝ) : ℂ) *
      originalDensity P Φ D (contactGraph t.1 ht C) (contactGrade t.1 g)
        po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) 0
        (fun j => x (Fin.cast (contactLoopCount t.1 ht C) j)) := by
  let B := contactGraph t.1 ht C
  let h := contactLoopCount t.1 ht C
  let g' := contactGrade t.1 g
  have hB := contactClear t.1 ht C P Φ po pi q hclear
  have hcLevel : 2 * (level g t.1 + 1) ≤ gradedOrder κ g := by
    have hh := QED.GradedProof.two_mul_add_two_le g
      (⟨t.1, by simp [ht]⟩ : CtVertex κ)
    have hl : level g t.1 = g ⟨t.1, by simp [ht]⟩ := by simp [level, ht]
    rw [hl]
    omega
  let y : Loops (n B) := fun j => x (Fin.cast h j)
  let w := imaginaryMomenta C po pi q 0 x
  let w' := imaginaryMomenta B po pi (Fin.snoc q 0) 0 y
  have hm : w' = w ∘ (contactLine t.1 ht C).symm := by
    funext i
    obtain ⟨j, rfl⟩ := (contactLine t.1 ht C).surjective i
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact contactImaginaryMomenta t.1 ht C po pi q x j
  have hs : LineSafe P Φ w' :=
    contactImaginarySafe B P Φ po pi (Fin.snoc q 0) 0 hB y
  have ha := contactMarkedAmplitude t.1 ht C pi q P Φ D g ν w a b μ t rfl
    (fun f => hshare f (level g t.1) hcLevel)
  rw [← hm] at ha
  rw [markedAmplitude_none_carried P Φ D g' pi (Fin.snoc q 0) w' a b
    (Fin.snoc μ ν) hs ν] at ha
  unfold markedDensity originalDensity
  change _ * markedAmplitude P Φ D C g pi q a b μ w ν (some (.inr t)) =
    _ * ((((2 * Real.pi) ^ (4 * n B) : ℝ) : ℂ)⁻¹ *
      amplitude P Φ D g' pi (Fin.snoc q 0) a b (Fin.snoc μ ν) w' 0)
  have hn : n B = n C := h
  rw [ha, hn]
  ring

/-- The kinetic contact mark of a proper graph is the density of a graph with
an ordinary vertex at the marked site and an additional photon at zero momentum.
The common kinetic coefficient multiplies this density, and the loop coordinates
are identical since the internal labels and line momenta are preserved. -/
theorem contact_marked_density_correspondence
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (t : Wick.FermionVertex κ)
    (hc : IsOnePI C) (hclear : LineClear P Φ po pi q C 0)
    (hshare : ∀ f k, 2 * (k + 1) ≤ gradedOrder κ g → D.d₂ f k = D.d₂ Φ.openLine k)
    (ht : κ t.1 = .fermionCt) :
    ∃ (N' : ℕ) (κ' : Fin N' → Wick.VertexKind)
      (B : Contraction nf (na + 1) κ') (h : n B = n C)
      (g' : Grading κ') (M : Matrix (Fin (n C)) (Fin (n C)) ℤ)
      (c : Fin (n C) → Vec),
      IsOnePI B ∧ IsUnit M.det ∧
      LineClear P Φ po pi (Fin.snoc q 0) B (fun _ j => c (Fin.cast h j) 0) ∧
      gradedOrder κ' g' = gradedOrder κ g + 1 - 2 * (level g t.1 + 1) ∧
      ∀ x : Loops (n C), markedDensity P Φ D C g po pi q a b μ ν (.inr t) x =
        ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ Φ.openLine (level g t.1) : ℝ) : ℂ) *
        originalDensity P Φ D B g' po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
          (fun _ j => c (Fin.cast h j) 0)
          (fun j => matAct M x (Fin.cast h j) + Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) := by
  let B := contactGraph t.1 ht C
  let h := contactLoopCount t.1 ht C
  let g' := contactGrade t.1 g
  have hB := contactClear t.1 ht C P Φ po pi q hclear
  refine ⟨N, contactKinds κ t.1, B, h, g', 1, 0, contactOnePI t.1 ht C hc,
    by simp, hB, contactGrade_order t.1 ht g, ?_⟩
  intro x
  let y : Loops (n B) := fun j => x (Fin.cast h j)
  have hloop : (fun j : Fin (n B) => matAct 1 x (Fin.cast h j) +
      Fin.cons 0 (Fin.tail ((0 : Fin (n C) → Vec) (Fin.cast h j)))) = y := by
    funext j
    have hh : matAct (1 : Matrix (Fin (n C)) (Fin (n C)) ℤ) x (Fin.cast h j) =
        x (Fin.cast h j) := by
      simp [matAct, Matrix.one_apply, ite_smul]
    rw [hh]
    change x (Fin.cast h j) + Fin.cons 0 (Fin.tail (0 : Vec)) = x (Fin.cast h j)
    rw [show Fin.cons 0 (Fin.tail (0 : Vec)) = 0 by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl, add_zero]
  rw [hloop]
  exact contactDensity_eq P Φ D C g po pi q a b μ ν t hclear hshare ht x

end

end QED.Textbook.Insertion

end
