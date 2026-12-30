/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedResults
public import QED.Textbook.OpenMain
public import QED.GradedProof.Lande.VertexMoment

/-! # The counterterms at every order

For the regulated theory of the electron, at every finite order of perturbation theory: the on-shell
counterterms exist and are unique, and the counterterm of the vertex equals the counterterm of the
electron field (`Z₁ = Z₂`). Both follow from one identity: inserting a photon of momentum zero
at all places of the electron lines of a diagram is a total derivative of the integrand.

The hypothesis `Regulated P` says: the charge is not zero, the electron mass, the photon mass and
the photon cutoff are positive, both regulator fermions are heavier than the electron, and the two
Pauli–Villars conditions on their weights hold.
-/

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine QED.FourLoop QED.LeptonFamilies
open QED.Numerical.Level
open QED.Textbook.Insertion
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

/-- The five correspondences between a diagram with a marked electron line or kinetic
counterterm and the diagram with one more photon vertex, for the electron lines. -/
theorem electronInsertionFacts : ElectronInsertionFacts where
  ordinary := ordinary_insertion
  contact := contact_insertion
  counterterm := counterterm_bookkeeping
  partition := probe_partition
  density := marked_density_correspondence

/-- **`Z₁ = Z₂` at every order.** For regulated parameters and every finite `n`: if the theory is
renormalized on shell through order `e ^ (2 * n)`, then the vertex counterterm equals the field
counterterm at every order through `e ^ (2 * n)`, for the electron and for both regulator
fermions. -/
theorem d₁_eq_d₂_through (P : Params) (hp : Regulated P) (D : Ct) (n : ℕ)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n) :
    ∀ f k, k < n → D.d₁ f k = D.d₂ f k :=
  d₁_eq_d₂_through_of_insertion P hp D n hD electronInsertionFacts

/-- For regulated parameters, two sets of counterterms that are renormalized on shell through order
`e ^ (2 * n)` agree through that order. Nothing is said about their higher orders. -/
theorem counterterms_agree (P : Params) (hp : Regulated P) (n : ℕ) {D E : Ct}
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n)
    (hE : IsRenormalizedThrough P (electronFlavors P) E leptonRep n) : Agree D E n := by
  -- each solution extends by one order, and an extension is unique
  have next : ∀ (G : Ct) (k : ℕ),
      IsRenormalizedThrough P (electronFlavors P) G leptonRep (k + 1) → ∃ G' : Ct,
        Agree G G' (k + 1) ∧ IsRenormalizedThrough P (electronFlavors P) G' leptonRep (k + 2) ∧
        ∀ H : Ct, Agree G H (k + 1) →
          IsRenormalizedThrough P (electronFlavors P) H leptonRep (k + 2) → Agree G' H (k + 2) :=
    fun G k hG => by
      have hb : BlockedBelow G leptonRep (k + 1) := hG.1
      exact QED.Textbook.closed_extension_agree hp hG
        (QED.Textbook.closed_vacuum_polarization_zero P hp (cleared G (k + 1)) (k + 2)
          hb.cleared 2 2)
  have lower : ∀ {G H : Ct} {k N : ℕ}, k ≤ N → Agree G H N → Agree G H k :=
    fun h hGH => ⟨fun f l hl => hGH.1 f l (hl.trans_le h), fun l hl => hGH.2 l (hl.trans_le h)⟩
  have self : ∀ (G : Ct) (k : ℕ), Agree G G k :=
    fun G k => ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  match n, hD, hE with
  | 0, _, _ =>
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | 1, hD, hE =>
    obtain ⟨D₂, hD₂, rD₂, -⟩ := next D 0 hD
    obtain ⟨E₂, hE₂, rE₂, -⟩ := next E 0 hE
    obtain ⟨D₃, hD₃, rD₃, -⟩ := next D₂ 1 rD₂
    obtain ⟨E₃, hE₃, rE₃, -⟩ := next E₂ 1 rE₂
    have h := lower (by decide : 1 ≤ 3) (hp.agree_three rD₃ rE₃)
    exact below_trans (below_trans hD₂ (lower (by decide) hD₃))
      (below_trans h (below_symm (below_trans hE₂ (lower (by decide) hE₃))))
  | 2, hD, hE =>
    obtain ⟨D₃, hD₃, rD₃, -⟩ := next D 1 hD
    obtain ⟨E₃, hE₃, rE₃, -⟩ := next E 1 hE
    exact below_trans hD₃ (below_trans (lower (by decide) (hp.agree_three rD₃ rE₃))
      (below_symm hE₃))
  | k + 3, hD, hE =>
    induction k with
    | zero => exact hp.agree_three hD hE
    | succ k ih =>
      have mono := fun {G : Ct}
          (h : IsRenormalizedThrough P (electronFlavors P) G leptonRep (k + 1 + 3)) =>
        QED.GradedProof.Lande.isRenormalizedThrough_mono (Nat.le_succ (k + 3)) h
      obtain ⟨G, -, -, hu⟩ := next D (k + 2) (mono hD)
      exact below_trans (below_symm (hu D (self D _) hD)) (hu E (ih (mono hD) (mono hE)) hE)

/-- For regulated parameters, on-shell counterterms exist through any order `e ^ (2 * n)`,
and any two solutions agree through that order. -/
theorem counterterms_exist_unique (P : Params) (hp : Regulated P) (n : ℕ) :
    (∃ D, IsRenormalizedThrough P (electronFlavors P) D leptonRep n) ∧
      ∀ D E, IsRenormalizedThrough P (electronFlavors P) D leptonRep n →
        IsRenormalizedThrough P (electronFlavors P) E leptonRep n → Agree D E n :=
  ⟨QED.Textbook.closed_renormalized_all P hp n, fun _ _ => counterterms_agree P hp n⟩

end

end QED.GradedProof.Bridge

end
