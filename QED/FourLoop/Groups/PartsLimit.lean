/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
public import QED.FourLoop.Groups.LimitsC
public import QED.FourLoop.Statement.KsDomain
public import QED.FourLoop.Statement.OrderNineSplit

/-!
# The statement that a group has a given coefficient, for graphs in several parts

The group statements replace some counterterms of `D` by shares: none (`IsOrderNineLimit`), the
electron counterterms of one level (`IsOrderNineShareLimit`, `IsOrderNineShareLimitAt`), or those of
level `1` and the photon counterterm of level `2` (`IsOrderNinePhotonShareLimit`). A group can also
need two sets of graphs with different shares. The definition `IsOrderNinePartsLimit` contains all
these cases. This file proves the equivalences with the four other forms, and that the coefficient
is unique.
-/

@[expose] public section

open Filter Topology
open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop

/-- **The sum of the parts has the limit `V` as `ε → 0+`.** Part `a` is the sum of the
one-particle-irreducible graphs of graded order `9` in `Sel a`, evaluated at the counterterms `E a`.
The parts are added before the limit is taken. -/
def IsPartsVertexLimit {ι : Type} [Fintype ι] (P : Params)
    (E : ι → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3))
    (Sel : ι → ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ μ i j, Tendsto (fun ε => ∑ a, Graded.familyVertex { P with ε := ε } (electronFlavors P) (E a)
    (fun C g => IsOnePI C ∧ Sel a C g) 9 p' p μ i j) (𝓝[>] 0) (𝓝 (V μ i j))

/-- **The parts `Sel a`, each with its own counterterms, together contribute `A` to the
coefficient of `(α/π)⁴`.** The relation `Data P D E` says which families `E = (E a)` of
counterterms are allowed for the regulators `P` and the counterterms `D`. The statement is, for
every charge `e ≠ 0`, mass `m > 0` and error `η > 0`:
* there is a bound such that for all Pauli–Villars masses `M₁, M₂` above it and above `m`, with
  weights `c₁, c₂` that satisfy the two Pauli–Villars conditions, the following holds for all
  photon masses `mγ > 0` small enough and all photon cutoffs `Λ` large enough; how small and how
  large may depend on `M₁, M₂, c₁, c₂`;
* there are counterterms `D` renormalized on shell through order `e⁴`;
* for each such `D` there is a family `E` with `Data P D E`;
* for each such `D` and each such `E` there is `q₀ > 0` such that at every pair `(p', p)` on the
  mass shell with positive energies and `0 < (p' - p)² < q₀`:
  * the sum over `a` of the one-particle-irreducible graphs of graded order exactly `9` in
    `Sel a`, evaluated at `E a`, has a limit `V` as `ε → 0+` (`IsPartsVertexLimit`);
  * every such limit has a pair of form factors `(F₁, F₂)`, and every such pair satisfies
    `|256 π⁸ F₂ / e⁸ - A| < η`.

Since `α = e² / (4π)`, `F₂ = A (α/π)⁴` is the same as `256 π⁸ F₂ / e⁸ = A`.

What the definition does not check:
* **`Data` is an arbitrary relation.** It is not required that `E a` has anything to do with `D`,
  for example that both agree at level `0`. A statement of this form has a meaning only together
  with its relation, so each use has to name the relation and say why it is the right one.
* The parts should be disjoint sets of graphs. A graph in two parts is counted twice.
* Through order `e⁴` the conditions on `D` determine nothing about its counterterms of level `2`.
  A relation that passes such a counterterm of `D` on to a graph that reads it leaves the value
  of this graph undetermined.

One relation covers all parts because the parts can be linked: one part can have a share of a
counterterm of `D`, and another part the rest. The parts are added before the limits and the form
factors, because a single part can diverge when the regulators are removed. -/
def IsOrderNinePartsLimit {ι : Type} [Fintype ι]
    (Sel : ι → ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (Data : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) →
      (ι → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)) → Prop)
    (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
          (∃ E : ι → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3), Data P D E) ∧
          ∀ E : ι → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3), Data P D E →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, IsPartsVertexLimit P E Sel p' p V) ∧
            ∀ V, IsPartsVertexLimit P E Sel p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η

namespace IsOrderNinePartsLimit

open QED.OrderNine (Ct Selection Amplitude)
open QED.ChainPilot.KS (VertexValue)

variable {Sel : Selection} {A B : ℝ}

/-! ### One part -/

theorem vertex_unit (P : Params) (E : Unit → Ct) (Sel : Selection) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    IsPartsVertexLimit P E (fun _ => Sel) p' p V ↔
      Graded.IsFamilyVertexLimit P (electronFlavors P) (E ())
        (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V := by
  simp only [IsPartsVertexLimit, Graded.IsFamilyVertexLimit, Finset.univ_unique,
    Finset.sum_singleton]

theorem exists_unit {S : Type} (Sh : S → Prop) (w : S → Ct) :
    (∃ E : Unit → Ct, ∃ s, Sh s ∧ E = fun _ => w s) ↔ ∃ s, Sh s :=
  ⟨fun ⟨_, s, h, _⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, s, h, rfl⟩⟩

theorem forall_unit {S : Type} (Sh : S → Prop) (w : S → Ct) (Q : (Unit → Ct) → Prop) :
    (∀ E : Unit → Ct, (∃ s, Sh s ∧ E = fun _ => w s) → Q E) ↔ ∀ s, Sh s → Q fun _ => w s :=
  ⟨fun h s hs => h _ ⟨s, hs, rfl⟩, fun h _ ⟨s, hs, e⟩ => e ▸ h s hs⟩

/-- **No replaced counterterm.** One part, evaluated at `D`, is `IsOrderNineLimit`. -/
theorem iff_limit : IsOrderNinePartsLimit (fun _ : Unit => Sel) (fun _ D E => E = fun _ => D) A ↔
    IsOrderNineLimit Sel A := by
  have h₁ (D : Ct) : (∃ E : Unit → Ct, E = fun _ => D) ↔ True :=
    ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
  have h₂ (D : Ct) (Q : (Unit → Ct) → Prop) :
      (∀ E : Unit → Ct, E = (fun _ => D) → Q E) ↔ Q fun _ => D :=
    ⟨fun h => h _ rfl, fun h _ e => e ▸ h⟩
  simp only [IsOrderNinePartsLimit, h₁, h₂, true_and, vertex_unit]
  rfl

/-- **A share of the electron counterterms of level `k`.** One part, with these counterterms
replaced, is `IsOrderNineShareLimitAt k`. -/
theorem iff_shareLimitAt (k : ℕ) {Share : Params → Ct → ℝ × ℝ × ℝ → Prop} :
    IsOrderNinePartsLimit (fun _ : Unit => Sel) (fun P D E =>
        ∃ s, Share P D s ∧ E = fun _ => D.withLevel k (fun _ => s) (D.d₃ k)) A ↔
      IsOrderNineShareLimitAt k Sel Share A := by
  simp only [IsOrderNinePartsLimit, exists_unit, forall_unit, vertex_unit]
  rfl

/-- **A share of the electron counterterms of level `2`.** This is `IsOrderNineShareLimit`. -/
theorem iff_shareLimit {Share : Params → Ct → ℝ × ℝ × ℝ → Prop} :
    IsOrderNinePartsLimit (fun _ : Unit => Sel) (fun P D E =>
        ∃ s, Share P D s ∧ E = fun _ => D.withLevel 2 (fun _ => s) (D.d₃ 2)) A ↔
      IsOrderNineShareLimit Sel Share A :=
  iff_shareLimitAt 2

/-- **A share of the electron counterterms of level `1` and of the photon counterterm of level
`2`.** This is `IsOrderNinePhotonShareLimit`. -/
theorem iff_photonShareLimit {Share : Params → Ct → (ℝ × ℝ × ℝ) × ℝ → Prop} :
    IsOrderNinePartsLimit (fun _ : Unit => Sel) (fun P D E =>
        ∃ σ, Share P D σ ∧ E = fun _ => withPhotonShare D σ) A ↔
      IsOrderNinePhotonShareLimit Sel Share A := by
  simp only [IsOrderNinePartsLimit, exists_unit, forall_unit, vertex_unit]
  rfl

/-! ### Uniqueness -/

/-- **The coefficient is unique**: for every relation `Data`, the statement holds for at most one
number. -/
theorem unique {ι : Type} [Fintype ι] {Sel : ι → Selection}
    {Data : Params → Ct → (ι → Ct) → Prop} (h : IsOrderNinePartsLimit (fun a => Sel a) Data A)
    (h' : IsOrderNinePartsLimit (fun a => Sel a) Data B) : A = B := by
  classical
  let pick (P : Params) (D : Ct) : ι → Ct := if h : ∃ E, Data P D E then h.choose else fun _ => D
  let Y : Amplitude := fun P D p' p ε μ => Matrix.of fun i j =>
    ∑ a, Graded.familyVertex { P with ε := ε } (electronFlavors P) (pick P D a)
      (fun C g => IsOnePI C ∧ Sel a C g) 9 p' p μ i j
  let P₀ : Params := OrderNine.unit
  have value {A : ℝ} (h : IsOrderNinePartsLimit (fun a => Sel a) Data A) : VertexValue Y P₀ A := by
    intro η hη
    obtain ⟨RM, h⟩ := h P₀ one_ne_zero one_pos η hη
    refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' => ?_⟩
    obtain ⟨hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ' _ rfl
    refine ⟨hD, fun D hl => ?_⟩
    obtain ⟨hs, h⟩ := h D hl
    obtain ⟨Q, hQ, h⟩ := h _ hs.choose_spec
    refine ⟨Q, hQ, fun p' p hp => ?_⟩
    have := h p' p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    dsimp only [Y, pick]
    rw [dite_eq_left hs]
    exact this
  exact (value h).unique one_pos (value h')

end IsOrderNinePartsLimit

end QED.FourLoop

end
