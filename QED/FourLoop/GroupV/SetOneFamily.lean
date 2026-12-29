/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Allocation
public import QED.FourLoop.GroupV.SetThreeFamily

/-!
# Set 1 of group V as a family of graphs

Set 1 has 148 of the 518 graphs of group V: one photon crosses the external vertex and the other
three lie on one side of it. With the graphs that contain counterterms on that side there are 460
graphs. The numbers 148 and 460 = 148 + 312 are proved for the entries of the catalogue
(`Link.setComparison`). No proof in this file uses them.

**`IsSetOneFamilyCoefficient A` is the statement that set 1 contributes `A` to the coefficient of
`(α/π)⁴`. No theorem in this file proves it for any `A`.** The form is that of set 3
(`IsOrderNinePartsLimit`), with the graphs `IsSides 1 0 3`. The counterterms (`IsSetOneData`) differ
from those of set 3 in one point: three photons on one side can be replaced by a counterterm of
level `2`. On each side this occurs in two graphs: with a vertex counterterm at the end of the
crossing photon, and with a counterterm on the electron line inside it. So the counterterms are
renormalized through order `e⁶`, and the parts of the groups II and III are subtracted at the levels
`1` and `2` (`Allocation.remainder`), as in the statement for the whole group V. No counterterm
stands at the external vertex: with it, one photon would cross the external vertex outside the
replaced subgraph and one inside. Proved here are:

* these counterterms exist (`exists_isSetOneData`), and there is at most one such `A`
  (`IsSetOneFamilyCoefficient.unique`);
* the statement is equivalent to that with the frame of `IsGroupVCoefficient` for the graphs of set
  1 (`isSetOneFamilyCoefficient_iff`);
* the statement follows from two others (`isSetOneFamilyCoefficient_of_link`):
  `IsGroupVSetCoefficient 0 A` and `IsSetOneLink`. Both are hypotheses there. The second is proved
  in `Link.isSetOneLink`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine Filter Topology
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.GroupV

/-! ### One selection of open-line graphs with the counterterms of group V -/

/-- `V` is the limit of the vertex of the irreducible graphs of order `e⁹` in `Sel` for the Feynman
prescription `ε → 0⁺`, with counterterms `X`. -/
def IsSelectedVertexLimit (Sel : Selection) (P : Params) (X : Ct) (p' p : Momentum)
    (V : OrderNine.Vertex) : Prop :=
  Graded.IsFamilyVertexLimit P (electronFlavors P) X (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V

/-- The vertex of the graphs in `Sel` has a limit for `ε → 0⁺`; every limit has a pair of form
factors, and for every such pair the anomalous magnetic moment, in units of `(α/π)⁴`, differs from
`z` by less than `η`. -/
def IsSelectedCloseTo (Sel : Selection) (P : Params) (X : Ct) (p' p : Momentum) (z : ℂ)
    (η : ℝ) : Prop :=
  (∃ V, IsSelectedVertexLimit Sel P X p' p V) ∧
  ∀ V, IsSelectedVertexLimit Sel P X p' p V → test P p' p V fun w => ‖w - z‖ < η

/-- **The graphs in `Sel` contribute `A`** to the coefficient of `(α/π)⁴` of the electron `g/2 - 1`,
in the theory with electrons only and with the counterterms of group V. Apart from the selection of
the graphs this is `IsGroupVCoefficient`, with the same order of the limits. -/
def IsSelectedCoefficient (Sel : Selection) (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    Cutoffs P₀ fun P => (∃ D, through P D) ∧ ∀ D, through P D →
      (∃ x : Allocation, x.IsOnShell P D) ∧ ∀ x : Allocation, x.IsOnShell P D →
      ∃ q₀ > 0, ∀ p' p, OrderNine.shell P.m q₀ p' p →
        IsSelectedCloseTo Sel P (x.remainder D) p' p A η

/-- With all open-line graphs this is the statement for group V. -/
theorem isSelectedCoefficient_openLine_iff (A : ℝ) :
    IsSelectedCoefficient (fun C _ => ThreeLoop.IsOpenLineOnly C) A ↔ IsGroupVCoefficient A :=
  Iff.rfl

/-- **At fixed regulators the graphs in `Sel` have the anomalous magnetic moment `f P`**, in units
of `(α/π)⁴` and near zero momentum transfer, with the counterterms of group V. -/
def HasSelectedValue (Sel : Selection) (f : Params → ℂ) : Prop :=
  ∀ P D (x : Allocation), Physical P → through P D → x.IsOnShell P D → ∀ r : ℝ, 0 < r →
    ∃ Q > 0, ∀ p' p, OrderNine.shell P.m Q p' p →
      IsSelectedCloseTo Sel P (x.remainder D) p' p (f P) r

/-- **From the value at fixed regulators to the coefficient.** -/
theorem HasSelectedValue.isSelectedCoefficient {Sel : Selection} {s : SetIndex} {A : ℝ}
    (hL : HasSelectedValue Sel fun P => regulatedValue Reference.values s P.m (P.mγ, P.Λ))
    (hA : IsGroupVSetCoefficient s A) : IsSelectedCoefficient Sel A := by
  intro P he hm η hη
  have hhalf := half_pos hη
  have hlim := cutoffs_of_eventually P (Metric.tendsto_nhds.mp (hA P.m hm).2 _ hhalf)
  apply Cutoffs.zip (ChainPilot.KS.physical he hm) hlim
  intro X _ hmass hp hx
  refine ⟨PowerCounting.Origin.exists_through hp.1.toRegulated, fun D hd =>
    ⟨(existsUnique_allocation hp.1 hd).exists, fun x hs => ?_⟩⟩
  obtain ⟨Q, hQ, ht⟩ := hL X D x hp.1 hd hs _ hhalf
  refine ⟨Q, hQ, fun p' p hpp => ?_⟩
  obtain ⟨hV, hT⟩ := ht p' p hpp
  refine ⟨hV, fun V h => ⟨(hT V h).1, fun F hF => ?_⟩⟩
  have hc := (hT V h).2 F hF
  simp only [hmass] at hc
  have hx' : dist (regulatedValue Reference.values s P.m (X.mγ, X.Λ)) (A : ℂ) < η / 2 := hx
  change ‖observable X F - (A : ℂ)‖ < η
  rw [← dist_eq_norm] at hc ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hc hx').trans_eq (add_halves η))

/-- **A selection of graphs has at most one coefficient.** -/
theorem IsSelectedCoefficient.unique {Sel : Selection} {A B : ℝ} (ha : IsSelectedCoefficient Sel A)
    (hb : IsSelectedCoefficient Sel B) : A = B := by
  by_contra hne
  let η := dist A B / 2
  have hη : 0 < η := half_pos (dist_pos.mpr hne)
  have common := Cutoffs.zip (ha OrderNine.unit one_ne_zero one_pos η hη)
    (hb OrderNine.unit one_ne_zero one_pos η hη) (K := fun X => 0 < X.m ∧
      ∃ D, through X D ∧ ∃ x : Allocation, x.IsOnShell X D ∧
      ∃ Q > 0, ∃ R > 0,
        (∀ p' p, OrderNine.shell X.m Q p' p → IsSelectedCloseTo Sel X (x.remainder D) p' p A η) ∧
        (∀ p' p, OrderNine.shell X.m R p' p → IsSelectedCloseTo Sel X (x.remainder D) p' p B η)) (by
      intro X _ hm h k
      obtain ⟨D, hd⟩ := h.1
      obtain ⟨x, hx⟩ := (h.2 D hd).1
      obtain ⟨Q, hQ, hA⟩ := (h.2 D hd).2 x hx
      obtain ⟨R, hR, hB⟩ := (k.2 D hd).2 x hx
      exact ⟨hm.symm ▸ one_pos, D, hd, x, hx, Q, hQ, R, hR, hA, hB⟩)
  obtain ⟨X, hm, D, _, x, _, Q, hQ, R, hR, hA, hB⟩ := common.witness one_pos
  obtain ⟨p', p, h₁, h₂⟩ := OrderNine.pair hm hQ hR
  obtain ⟨⟨V, hv⟩, h⟩ := hA p' p h₁
  obtain ⟨⟨F, hf⟩, g⟩ := h V hv
  have l := g F hf
  have r := ((hB p' p h₂).2 V hv).2 F hf
  have t := dist_triangle (A : ℂ) (observable X F) (B : ℂ)
  rw [dist_eq_norm (A : ℂ) (B : ℂ), ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm,
    dist_comm (A : ℂ), dist_eq_norm (observable X F) _, dist_eq_norm (observable X F) _] at t
  exact (lt_irrefl (dist A B)) ((t.trans_lt (add_lt_add l r)).trans_eq (add_halves _))

/-! ### Set 1 -/

/-- **The counterterms for set 1**, for counterterms `D` renormalized through order `e⁴`: extend `D`
to counterterms `X` renormalized through order `e⁶`, and subtract the parts of the groups II and III
as for the whole group V. The graphs of set 1 read the electron counterterms of the levels `0`, `1`
and `2`. -/
def IsSetOneData (P : Params) (D : Ct) (E : Unit → Ct) : Prop :=
  ∃ X, through P X ∧ QED.Numerical.Level.Agree D X 2 ∧
    ∃ x : Allocation, x.IsOnShell P X ∧ E = fun _ => x.remainder X

/-- **The counterterms for set 1 exist**, at admissible regulators. -/
theorem exists_isSetOneData {P : Params} {D : Ct} (hp : Physical P) (hd : lower P D) :
    ∃ E, IsSetOneData P D E := by
  obtain ⟨X, hX⟩ := PowerCounting.Origin.exists_through hp.toRegulated
  obtain ⟨x, hx⟩ := (existsUnique_allocation hp hX).exists
  exact ⟨_, X, hX, hp.toRegulated.agree hd hX.lower, x, hx, rfl⟩

/-- **The statement for set 1 of group V**: its 148 graphs and their 312 counterterm graphs, with
the counterterms of group V, contribute `A` to the coefficient of `(α/π)⁴` of the electron
`g/2 - 1` in the theory with electrons only. -/
def IsSetOneFamilyCoefficient (A : ℝ) : Prop :=
  IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSides 1 0 3 C g) IsSetOneData A

/-- **Set 1 has at most one coefficient.** -/
theorem IsSetOneFamilyCoefficient.unique {A B : ℝ} (h : IsSetOneFamilyCoefficient A)
    (h' : IsSetOneFamilyCoefficient B) : A = B :=
  IsOrderNinePartsLimit.unique h h'

/-- The statement for set 1 at regulators `X`, for electron charge `P.e` and mass `P.m`. -/
private def AtRegulators (P : Params) (A η : ℝ) (X : Params) : Prop :=
  (∃ D, lower X D) ∧ ∀ D, lower X D → (∃ E, IsSetOneData X D E) ∧ ∀ E, IsSetOneData X D E →
    ∃ Q > 0, ∀ p' p : Momentum, Minkowski.dot p' p' = -P.m ^ 2 → Minkowski.dot p p = -P.m ^ 2 →
      0 < p' 0 → 0 < p 0 → 0 < Minkowski.dot (p' - p) (p' - p) →
      Minkowski.dot (p' - p) (p' - p) < Q →
      (∃ V, IsPartsVertexLimit X E (fun _ : Unit => fun C g => IsSides 1 0 3 C g) p' p V) ∧
      ∀ V, IsPartsVertexLimit X E (fun _ : Unit => fun C g => IsSides 1 0 3 C g) p' p V →
        (∃ F, OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
        ∀ F, OneLoop.IsFormFactorPair P.e P.m p' p V F →
          ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P.e : ℂ) ^ 8 - (A : ℂ)‖ < η

private theorem frame (A : ℝ) : IsSetOneFamilyCoefficient A ↔
    ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η → Cutoffs P (AtRegulators P A η) := by
  simp only [IsSetOneFamilyCoefficient, IsOrderNinePartsLimit, forall_eq]
  rfl

/-- **The same statement in the frame of the whole group V**, restricted to the graphs of set 1. -/
theorem isSetOneFamilyCoefficient_iff (A : ℝ) :
    IsSetOneFamilyCoefficient A ↔ IsSelectedCoefficient (fun C g => IsSides 1 0 3 C g) A := by
  rw [frame]
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    rintro X h₁ h₂ hp ⟨-, h⟩
    refine ⟨PowerCounting.Origin.exists_through hp.1.toRegulated, fun D hd =>
      ⟨(existsUnique_allocation hp.1 hd).exists, fun x hx => ?_⟩⟩
    obtain ⟨Q, hQ, hq⟩ := (h D hd.lower).2 _
      ⟨D, hd, hp.1.toRegulated.agree hd.lower hd.lower, x, hx, rfl⟩
    refine ⟨Q, hQ, fun p' p hs => ?_⟩
    rw [← h₁, ← h₂] at hq
    have hq := hq p' p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    simp only [IsOrderNinePartsLimit.vertex_unit] at hq
    exact hq
  · intro h P he hm η hη
    apply Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    intro X h₁ h₂ hp h
    refine ⟨hp.1.toRegulated.lower_exists, fun D hd => ⟨exists_isSetOneData hp.1 hd, ?_⟩⟩
    rintro E ⟨U, hU, -, x, hx, rfl⟩
    obtain ⟨Q, hQ, hq⟩ := (h.2 U hU).2 x hx
    refine ⟨Q, hQ, fun p' p k₁ k₂ k₃ k₄ k₅ k₆ => ?_⟩
    rw [← h₂] at k₁ k₂
    have hq := hq p' p ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩
    rw [← h₁, ← h₂]
    simp only [IsOrderNinePartsLimit.vertex_unit]
    exact hq

/-- **The statement that the integral over the four photon parameters is the value of set 1**, at
fixed regulators. This is a definition; `Link.isSetOneLink` proves it. It needs one fact that set 3
does not need: without closed loops the vertex counterterm of level `2` equals the field
counterterm of level `2` (the Ward identity at order `e⁶`). -/
def IsSetOneLink : Prop :=
  HasSelectedValue (fun C g => IsSides 1 0 3 C g) fun P =>
    regulatedValue Reference.values 0 P.m (P.mγ, P.Λ)

/-- **Reduction for set 1.** If the regulated integral is the value of the graphs of set 1 at fixed
regulators, and if it converges to `A`, then set 1 contributes `A`. -/
theorem isSetOneFamilyCoefficient_of_link (hL : IsSetOneLink) {A : ℝ}
    (hA : IsGroupVSetCoefficient 0 A) : IsSetOneFamilyCoefficient A :=
  (isSetOneFamilyCoefficient_iff A).mpr (hL.isSelectedCoefficient hA)

end QED.FourLoop.GroupV

end
