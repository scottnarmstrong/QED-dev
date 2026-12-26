/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtProjGraph, for vertex-dependent parameters.
-/
module


public import QED.FourLoop.OpenLine.OpenMotion

/-!
# Ordered integrands at and away from rest
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Motion
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
  (ρ : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool)
variable {O ρ side ext} (r' r₀ : Vec)

/-- The incoming (`σ = -1`) and outgoing (`σ = 1`) momentum at the transfer `t e_a`. -/
theorem kin (R : Route O ext side) (a : Fin 3) (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (l : Fin n) :
    (shifted O Q ρ side r' r₀).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inl l) =
      cx (rowMom ρ ext (r₀ - (t / 2) • axis a) (r' + (t / 2) • axis a)
        ℓ (.inl (O.line l))) := by
  funext μ
  simp only [ProjLines.qx, shifted, projLines, Sum.elim_inl, rowMom, R.hside, cx, Pi.add_apply,
    Finset.sum_apply, OpenData.coef, axis]
  by_cases h : μ = a.succ
  · subst h
    cases side l <;> simp <;> ring
  · cases side l <;> simp [h]

theorem kin_phot (R : Route O ext side) (a : Fin 3) (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (c : Fin L × Bool) (p p' : Fin 4 → ℝ) :
    (shifted O Q ρ side r' r₀).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inr c) =
      cx (rowMom ρ ext p p' ℓ (.inr (O.phot c.1))) := by
  funext μ
  simp [ProjLines.qx, shifted, projLines, rowMom, R.hphot, cx, Finset.sum_apply]

/-- **The entries of the integrand are rational integrands with general offsets.** -/
theorem rational (R : Route O ext side) (a : Fin 3) (ε t : ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (μ i j : Fin 4)
    (hD : ∀ x, (shifted O Q ρ side r' r₀).den a ε t (fun s μ => (ℓ s μ : ℂ)) x ≠ 0) :
    ordered O Q U ρ ext ε ℓ (r' + (t / 2) • axis a)
        (r₀ - (t / 2) • axis a) μ i j =
      (shifted O Q ρ side r' r₀).ratF a (poly O Q U (shifted O Q ρ side r' r₀) a μ i j) ε t
        fun s μ => (ℓ s μ : ℂ) := by
  set p := r₀ - (t / 2) • axis a
  set p' := r' + (t / 2) • axis a
  have hph : ∀ c : Fin L, photonScalar Q.mγ Q.Λ ε (rowMom ρ ext p p' ℓ (.inr (O.phot c))) =
      ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) *
        ∏ b : Bool,
          ((shifted O Q ρ side r' r₀).den a ε t (fun s μ => (ℓ s μ : ℂ)) (.inr (c, b)))⁻¹ := by
    intro c
    have h1 := hD (.inr (c, false))
    have h2 := hD (.inr (c, true))
    simp only [ProjLines.den, kin_phot Q r' r₀ R a t ℓ _ p p'] at h1 h2 ⊢
    rw [Fintype.prod_bool]
    exact photonScalar_eq (by simpa [shifted, projLines] using h1) (by simpa [shifted, projLines] using h2)
  have hel : ∀ l : Fin n, (1 / I) • QED.OneLoop.electronPropagator Q.m ε
      (rowMom ρ ext p p' ℓ (.inl (O.line l))) =
      ((shifted O Q ρ side r' r₀).den a ε t (fun s μ => (ℓ s μ : ℂ)) (.inl l))⁻¹ •
        ((-(1 / I)) • slashV ((shifted O Q ρ side r' r₀).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inl l)) +
          ((1 / I) * Q.m) • 1) := by
    intro l
    simp only [ProjLines.den, kin Q r' r₀ R a t ℓ l]
    unfold QED.OneLoop.electronPropagator
    push_cast
    rw [dot_eq, slash_eq, smul_comm]
    congr 1
    module
  simp only [ordered, Matrix.of_apply, hph, hel, lineProd_smul,
    Matrix.smul_apply, smul_eq_mul, ProjLines.ratF, poly, Finset.prod_mul_distrib,
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hv : ∀ (r : Fin L → Fin 4) (l : Fin (n + 1)),
      vtxM (U (O.ord l)) (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev p (fun l => rowMom ρ ext p p' ℓ (.inl (O.line l))) l) =
      vtxC (U (O.ord l)) (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev 0 (fun l => (shifted O Q ρ side r' r₀).qx a t (fun s μ => (ℓ s μ : ℂ))
          (.inl l)) l) := by
    intro r l
    rw [vtxM_eq_vtxC]
    refine Fin.cases ?_ (fun l => ?_) l
    · have h := O.h0
      unfold vtxC
      split <;> simp_all
    · simp only [OpenData.prev, Fin.cases_succ, kin Q r' r₀ R a t ℓ l]
      rfl
  simp only [hv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring


theorem nonzero {ι : Type} (S : ProjLines L ι) (a : Fin 3) (ε t : ℝ) (hε : 0 < ε)
    (ℓ : Fin L → Vec) (x : ι) :
    S.den a ε t (fun s μ => (ℓ s μ : ℂ)) x ≠ 0 := by
  let y := fun μ => (∑ s, (S.row x s : ℝ) * ℓ s μ) + S.q x μ +
    t * S.c x * if μ = a.succ then (1:ℝ) else 0
  have he : S.qx a t (fun s μ => (ℓ s μ : ℂ)) x = cx y := by
    funext μ
    by_cases h : μ = a.succ <;> simp [ProjLines.qx,cx,y,h]
  have hd : S.den a ε t (fun s μ => (ℓ s μ : ℂ)) x =
      ((Minkowski.dot y y + S.M x ^ 2 : ℝ) : ℂ) - ε * I := by
    push_cast
    rw [ProjLines.den,he,dot_eq]
  intro hz
  rw [hd] at hz
  have e := congrArg Complex.im hz
  simp only [sub_im,ofReal_im,im_ofReal_mul,I_im,mul_one,zero_sub,zero_im,neg_eq_zero] at e
  exact hε.ne' e

end Motion

end
end QED.OpenCatalogue.Routing
end
