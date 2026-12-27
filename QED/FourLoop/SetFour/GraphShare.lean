/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphHost
public import QED.FourLoop.Groups.ShareL

/-!
# The counterterms that a graph reads

* `graphAmplitude_congr`: the amplitude of a graph depends only on the level-`0` coefficients of the
  counterterms that stand at its sites.
* `shareLimitAt_iff_of_congr`: if the amplitude of a selection of graphs does not change when the
  electron counterterms of level `k` are replaced, the statement about its coefficient with a share
  at level `k` is the statement without a share.
-/

@[expose] public section

open QED.WickModel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id)
open QED.ChainPilot.Marked (Rule openNode)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop

namespace QED.FourLoop

namespace Ring

/-- The counterterms `A` and `B` have the same coefficients of the flavour `f` at a site: `d₁` at a
vertex counterterm, `d₂` and `dm` at a self-energy counterterm. -/
def SameAt (A B : Ct) (f : Fields) {b : ℕ} : Rule b → Prop
  | .gauge _ => True
  | .current _ => A.d₁ f 0 = B.d₁ f 0
  | .kinetic => A.d₂ f 0 = B.d₂ f 0 ∧ A.dm f 0 = B.dm f 0

theorem SameAt.of_gauge {A B : Ct} {f : Fields} {b : ℕ} {r : Rule b} (h : ∃ x, r = .gauge x) :
    SameAt A B f r := by
  obtain ⟨x, rfl⟩ := h
  trivial

theorem openNode_congr {A B : Ct} {f : Fields} {b : ℕ} {r : Rule b} (h : SameAt A B f r)
    (P : Params) (l : Option (Fin b) → Id) (k : Momentum) (i j : Id) :
    openNode P A f l k i j r = openNode P B f l k i j r := by
  cases r with
  | gauge a => rfl
  | current a =>
    have h : A.d₁ f 0 = B.d₁ f 0 := h
    simp only [openNode, h]
  | kinetic =>
    obtain ⟨h₁, h₂⟩ : A.d₂ f 0 = B.d₂ f 0 ∧ A.dm f 0 = B.dm f 0 := h
    simp only [openNode, h₁, h₂]

variable {m c w l : ℕ} {line : Fin (m + 1) → Rule (w + w)} {loop : Fin (c + 1) → Rule (w + w)}
  {probe : Fin (m + 1) ⊕ Fin (c + 1)} {k : Fin w → Mixed.Linear l} {q : Fin l}

/-- **The amplitude of a graph reads only the level-`0` counterterms at its sites**: those of the
electron on the open line, those of all flavours on the loop. -/
theorem graphAmplitude_congr {A B : Ct} (P : Params) (h : ∀ s, SameAt A B (.inl 0) (line s))
    (h' : ∀ s f, SameAt A B f (loop s)) :
    graphAmplitude (wordHost line loop probe k q) P A =
      graphAmplitude (wordHost line loop probe k q) P B := by
  have e (P : Params) (p' p : Momentum) (t : Mixed.Ends) :
      raw P A (wordHost line loop probe k q) p' p t =
        raw P B (wordHost line loop probe k q) p' p t := by
    funext ℓ
    obtain ⟨α, β, μ⟩ := t
    rw [raw_wordHost, raw_wordHost]
    have h₁ (d : Fin (w + w) → Id) (u : Momentum) (s : Fin (m + 1)) :
        siteMat P A (.inl 0) μ d u (line s) = siteMat P B (.inl 0) μ d u (line s) :=
      Matrix.ext fun i j => openNode_congr (h s) ..
    have h₂ (d : Fin (w + w) → Id) (u : Momentum) (s : Fin (c + 1)) (f : Fields) :
        siteMat P A f μ d u (loop s) = siteMat P B f μ d u (loop s) :=
      Matrix.ext fun i j => openNode_congr (h' s f) ..
    simp only [h₁, h₂]
  funext p' p ε μ
  simp only [graphAmplitude, e]

end Ring

/-- **A share that a selection does not read.** Let `Sel` be graphs whose amplitude stays the same
if the electron counterterms of level `k` are replaced by any triple. If the share exists for all
counterterms that are renormalized on shell through order `e⁴`, the statement with the share at
level `k` is the statement without a share. -/
theorem shareLimitAt_iff_of_congr
    {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop}
    {Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop} {A : ℝ}
    (k : ℕ)
    (h : ∀ (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ),
      shapeAmplitude Sel P (D.withLevel k (fun _ => s) (D.d₃ k)) = shapeAmplitude Sel P D)
    (hS : ∀ P D, Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
      ∃ s, Share P D s) :
    IsOrderNineShareLimitAt k Sel Share A ↔ IsOrderNineLimit Sel A := by
  have key (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum) :
      Graded.IsFamilyVertexLimit P (electronFlavors P) (D.withLevel k (fun _ => s) (D.d₃ k))
          (fun C g => IsOnePI C ∧ Sel C g) 9 p' p =
        Graded.IsFamilyVertexLimit P (electronFlavors P) D
          (fun C g => IsOnePI C ∧ Sel C g) 9 p' p := by
    funext V
    unfold Graded.IsFamilyVertexLimit
    have e (ε : ℝ) := congrFun (congrFun (congrFun (h P D s) p') p) ε
    simp only [shapeAmplitude] at e
    simp only [show electronFlavors P = flavors P from rfl, e]
  unfold IsOrderNineShareLimitAt IsOrderNineLimit
  refine forall_congr' fun P₀ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun η => forall_congr' fun _ => exists_congr fun RM =>
    forall_congr' fun M₁ => forall_congr' fun M₂ =>
    forall_congr' fun c₁ => forall_congr' fun c₂ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun δ => and_congr_right fun _ => exists_congr fun R => forall_congr' fun mγ =>
    forall_congr' fun Λ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun P => forall_congr' fun _ => and_congr_right fun _ =>
    forall_congr' fun D => forall_congr' fun hD => ?_
  simp only [key]
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    exact h s hs
  · exact fun h => ⟨hS P D hD, fun _ _ => h⟩

end QED.FourLoop

end
