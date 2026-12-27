/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShapesC
public import QED.FourLoop.Groups.LimitsB
public import QED.Frozen.Graded.IsPhotonOnShellAt
public import QED.Frozen.ThreeLoop.IsVPShareOnShell

/-!
# The statement that a group has a given coefficient, with electron and photon counterterm shares

The dressed vacuum polarization of group I(c) is the fourth-order vacuum polarization with a
second-order vacuum polarization on its internal photon. It has two kinds of subtractions. Its
divergent subgraphs are subtracted by a share of the level-`1` electron counterterms, as for II(b).
In addition the polarization as a whole is subtracted at zero momentum, by a share of the level-`2`
photon counterterm `d₃`. The definitions `IsOrderNineShareLimit` and `IsOrderNineShareLimitAt`
replace electron counterterms only. The definition here replaces both.
-/

@[expose] public section

open Filter Topology
open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop

/-! ### Vacuum-polarization graphs -/

section Shapes

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The vertices `s` and `t` of a vacuum-polarization graph are **in the same element**: they are
equal, or they are two fermion vertices on one closed fermion loop. This is `SameElement` for graphs
with two external photons and no external electron. -/
def SamePolarizationElement (C : Contraction 0 2 κ) (s t : Fin N) : Prop :=
  t = s ∨ ∃ v w : Wick.FermionVertex κ, v.1 = s ∧ w.1 = t ∧ (C.1.1).SameCycle (.inr v) (.inr w)

open scoped Classical in
/-- **The fourth-order vacuum polarization with a second-order vacuum-polarization element on its
internal photon**, as a graph with two external photons: there are photon fields `x, y, u, v` and
`u', v'` with:
* the two external photons are contracted with `x` and `y`, two fields of one element;
* `u` and `v` are fields of the same element, `u` is contracted with `u'` and `v'` with `v`;
* `x, y, u, v` are all photon fields of this element;
* `u'` and `v'` are two different fields of another element, and all its photon fields; the orders
  in `e` of its vertices add up to `2`, so it is a one-loop bubble or a level-`0` `photonCt`;
* every vertex is in one of the two elements.

This is the outer element of `IsSetIc`, cut from the open line. -/
def IsDressedPolarization (C : Contraction 0 2 κ) (g : Graded.Grading κ) : Prop :=
  ∃ x y u u' v' v : Wick.PhotonSlot κ,
    C.1.2 (.inl 0) = .inr x ∧ C.1.2 (.inl 1) = .inr y ∧ SamePolarizationElement C x.1 y.1 ∧
    SamePolarizationElement C x.1 u.1 ∧ C.1.2 (.inr u) = .inr u' ∧
    ¬ SamePolarizationElement C x.1 u'.1 ∧ u' ≠ v' ∧ SamePolarizationElement C u'.1 v'.1 ∧
    (∀ z : Wick.PhotonSlot κ, SamePolarizationElement C u'.1 z.1 → z = u' ∨ z = v') ∧
    ∑ t ∈ Finset.univ.filter (SamePolarizationElement C u'.1), vertexOrder g t = 2 ∧
    C.1.2 (.inr v') = .inr v ∧ SamePolarizationElement C x.1 v.1 ∧
    (∀ z : Wick.PhotonSlot κ, SamePolarizationElement C x.1 z.1 → z = x ∨ z = y ∨ z = u ∨ z = v) ∧
    ∀ w : Fin N, SamePolarizationElement C x.1 w ∨ SamePolarizationElement C u'.1 w

/-- **A vacuum-polarization graph that is one element with a counterterm of level at least `1`.**
At order `e⁶` and with the 1PI filter these are the closed loop with one level-`1` electron
counterterm, and the level-`2` `photonCt` alone. This is the element of `IsDressedLoopInsertion`,
cut from the open line. -/
def IsPolarizationInsertion (C : Contraction 0 2 κ) (g : Graded.Grading κ) : Prop :=
  (∀ s t : Fin N, SamePolarizationElement C s t) ∧ ∃ t₀ : Graded.CtVertex κ, 1 ≤ g t₀

end Shapes

/-! ### The photon condition for a selection of graphs -/

section Conditions

variable {F : Type} [Fintype F] [DecidableEq F]

/-- **The vacuum polarization of order `e^{2n}` restricted to the graphs `Sel`**, at fixed
prescription `ε`: `Graded.vacuumPolarizationPart` with `Sel` in place of `IsOnePI`. -/
noncomputable def vacuumPolarizationSelPart (P : Params) (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 0 2 κ → Graded.Grading κ → Prop)
    (n : ℕ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (1 / Complex.I) * Graded.selectedPart P Φ D 0 2 Sel (2 * n) ![] ![] ![k, -k] ![] ![] ![μ, ν]

/-- **The photon on-shell condition of order `e^{2n}` for the graphs `Sel`**: `IsPhotonOnShellAt`
with the vacuum polarization restricted to `Sel`. For the graphs `IsOnePI` it is
`IsPhotonOnShellAt`. -/
def IsPhotonOnShellSelAt (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 0 2 κ → Graded.Grading κ → Prop)
    (n : ℕ) : Prop :=
  ∀ k : Fin 4 → ℝ, Minkowski.dot k k = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => vacuumPolarizationSelPart { P with ε := ε } Φ D Sel n k μ ν) (𝓝[>] 0)
      (𝓝 0)

omit [DecidableEq F] [Fintype F] in
/-- **The counterterms `D` with the share `σ = ((d₁, d₂, d_m), d₃)`**: the level-`1` electron
counterterms of every flavour are `(d₁, d₂, d_m)` and the level-`2` photon counterterm is `d₃`. All
others are those of `D`. -/
def withPhotonShare (D : Graded.Counterterms F) (σ : (ℝ × ℝ × ℝ) × ℝ) : Graded.Counterterms F :=
  (D.withLevel 1 (fun _ => σ.1) (D.d₃ 1)).withLevel 2 (fun f => (D.d₁ f 2, D.d₂ f 2, D.dm f 2)) σ.2

/-- **The counterterm share of the dressed vacuum polarization**, for flavours that are all the
electron or its Pauli–Villars regulators, as in `electronFlavors`. The pair
`σ = ((d₁, d₂, d_m), d₃)` satisfies:
* `(d₁, d₂, d_m)` is the share of the level-`1` electron counterterms that belongs to a second-order
  vacuum polarization on the photon, `ThreeLoop.IsVPShareOnShell`. These subtract the electron
  self-energies and vertices inside the outer loop, with the inner element on their photon;
* with these electron counterterms and the level-`2` photon counterterm `d₃`, the dressed
  fourth-order vacuum polarization together with its insertions satisfies the photon on-shell
  condition of order `e⁶`: for every momentum `k` with `k² = 0` all its components tend to `0` as
  `ε → 0+`.

The triple `(d₁, d₂, d_m)` is the one of the open-line flavour of `Φ`, and it is used on the loops
of every flavour. This is right for the electron and its regulators, which have the same
counterterms. For another lepton in `Φ` it would be the wrong triple.

The share is not all of level `1` and level `2`. The rest of the level-`1` electron counterterms in
the closed loop and the rest of the level-`2` photon counterterm belong to group I(d), the
sixth-order vacuum polarization with a single closed electron loop. -/
def IsDressedVPShareOnShell (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (σ : (ℝ × ℝ × ℝ) × ℝ) : Prop :=
  ThreeLoop.IsVPShareOnShell P Φ D σ.1 ∧
    IsPhotonOnShellSelAt P Φ (withPhotonShare D σ)
      (fun C g => IsOnePI C ∧ (IsDressedPolarization C g ∨ IsPolarizationInsertion C g)) 3

end Conditions

/-! ### The limit -/

/-- **The graphs `Sel` contribute `A` to the coefficient of `(α/π)⁴`, where the level-`1` electron
counterterms and the level-`2` photon counterterm are the share `Share`.** For every charge
`e ≠ 0`, every mass `m > 0` and every `η > 0`, if the Pauli–Villars masses are large enough, then
the photon mass is small enough, and then the photon cutoff is large enough, the following holds.
There are counterterms `D` renormalized on shell through order `e⁴`, and for each such `D`:
* there is a pair `σ = ((d₁, d₂, d_m), d₃)` with `Share P D σ`; and
* for every such pair there is `q₀ > 0` such that for all momenta `p`, `p'` on the mass shell with
  positive energy and `0 < (p' - p)² < q₀`: the sum of the one-particle-irreducible graphs in `Sel`
  of graded order `9`, evaluated at `withPhotonShare D σ`, has a limit as `ε → 0+`; each such limit
  has a pair of form factors `(F₁, F₂)`; and for each such pair `256 π⁸ F₂ / e⁸` is within `η`
  of `A`.

Through order `e⁴` the renormalization conditions say nothing about the level-`2` photon counterterm
of `D`; it is replaced by `σ` before it is used. `Share` is an arbitrary relation, so a statement of
this form has a meaning only together with the relation that is put in its place.

The replacement is made in all graphs of `Sel`. The result is the contribution of a group of
diagrams only if `Sel` is such a group together with the graphs that carry its share, if `Share` is
its own share, and if no other graph of `Sel` has one of the replaced counterterms. -/
def IsOrderNinePhotonShareLimit
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → (ℝ × ℝ × ℝ) × ℝ → Prop)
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
          (∃ σ : (ℝ × ℝ × ℝ) × ℝ, Share P D σ) ∧
          ∀ σ : (ℝ × ℝ × ℝ) × ℝ, Share P D σ →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit P (electronFlavors P) (withPhotonShare D σ)
              (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit P (electronFlavors P) (withPhotonShare D σ)
              (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η

end QED.FourLoop

end
