/-
Released under Apache 2.0.
-/
module

public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.FourLoop.Shares.ReadingsWeak
public import QED.FourLoop.Shares.PortionB
public import QED.FourLoop.Roster.SourceGamma
public import QED.FourLoop.Shares.Families

/-!
# The counterterm shares of group III

Group III has two electron counterterm shares, one of level `1` and one of level `2`:
* the level-`1` share `s` is the three-loop share of the second-order vacuum polarization
  (`ThreeLoop.IsVPShareOnShell`);
* the level-`2` share `σ` is fixed by the on-shell conditions for the graphs of the next order with
  two photons, one of which carries a second-order vacuum polarization, together with their own
  counterterm graphs. For the vertex this is the three-loop set (c), `ThreeLoop.IsSetC`; for the
  self-energy it is `IsSetCSelfEnergy`. Both contain graphs with a level-`1` counterterm, and there
  this counterterm is `s`.

The definition is `IsDressedLineShareOnShell`. At admissible regulators and for counterterms
renormalized through order `e⁴` there is exactly one such pair
(`existsUnique_isDressedLineShareOnShell`).
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)
open QED.OrderNine (Ct Regulated lower flavors electron)
open QED.ChainPilot.KS (Physical)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.Shares

/-- **The two-loop self-energy with a second-order vacuum polarization on one of its two photons,
with its counterterm graphs**: the self-energy analogue of `QED.ThreeLoop.IsSetC`, with the same
three clauses. Every `photonCt` vertex of `C` has level `0`, and one of the following holds:
* there is one `photonCt` vertex, and every other vertex is on the open line;
* there are two `gauge` vertices `u ≠ w` whose fermion fields form a closed loop `u → w → u`, and
  every other vertex is on the open line;
* every vertex is on the open line, there is exactly one counterterm vertex, and it has level `1`.

At total graded order `6`, with the 1PI filter, these are 24 classes (`sigma_setC_count`):
* 21 = 7 · 3 with the bubble or the level-`0` `photonCt`, which has two field pairings: four with
  two photons and no electron counterterm (rainbow and crossed graph, the polarization on either
  photon), and three with one photon and a level-`0` `fermionCt` or `gaugeCt`;
* three with one photon and a level-`1` counterterm: a `fermionCt` on the inner line or a `gaugeCt`
  at either end. -/
def IsSetCSelfEnergy {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ)
    (g : Graded.Grading κ) : Prop :=
  (∀ t : Graded.CtVertex κ, κ t.1 = .photonCt → g t = 0) ∧
  ((∃ t₀ : Fin N, κ t₀ = .photonCt ∧ ∀ t : Fin N, t = t₀ ∨
      ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)) ∨
    (∃ u w : Wick.FermionVertex κ, κ u.1 = .gauge ∧ κ w.1 = .gauge ∧ u ≠ w ∧
      C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u ∧ ∀ t : Fin N, t = u.1 ∨ t = w.1 ∨
        ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)) ∨
    ((∀ t : Fin N, ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)) ∧
      ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀))

/-- `D` with the electron counterterms of level `1` replaced by `s` and those of level `2` by `σ`,
for every flavour. The photon counterterms and all other levels are those of `D`. -/
def withLineShares {F : Type} (D : Graded.Counterterms F) (s σ : ℝ × ℝ × ℝ) :
    Graded.Counterterms F :=
  (D.withLevel 1 (fun _ => s) (D.d₃ 1)).withLevel 2 (fun _ => σ) (D.d₃ 2)

/-- **`(s, σ)` are the shares of the electron counterterms of the levels `1` and `2` that belong to
group III.** Each triple is `(d₁, d₂, d_m)`.
* `s` is the share of the second-order vacuum polarization at level `1`
  (`ThreeLoop.IsVPShareOnShell`): it subtracts the two-loop subgraphs with a polarization on their
  photon.
* With the electron counterterms of level `1` replaced by `s` and those of level `2` by `σ`:
  * the on-shell conditions of order `e⁶`, value and slope at `p̸ = -M`, hold for the self-energy
    graphs `IsSetCSelfEnergy` together with the tree graph;
  * the charge condition of order `e⁷` at zero momentum transfer holds for the vertex graphs
    `ThreeLoop.IsSetC` together with the tree graph.

The tree graph is the contraction with one vertex (`N = 1`); at these orders this vertex has level
`2` and is the `fermionCt` with `d₂`, `d_m`, respectively the `gaugeCt` with `d₁`. The other graphs
read the levels `0` and `1` only, so for given `s` the conditions are affine in `σ`.

The level-`1` counterterms in these graphs are `s` and not those of `D`: they subtract the
subgraph that contains the polarization. The subgraphs without polarization are one-loop graphs, and
their counterterms have level `0`. -/
def IsDressedLineShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (τ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Prop :=
  ThreeLoop.IsVPShareOnShell P Φ D τ.1 ∧
    Graded.IsOnShellSelAt P Φ (withLineShares D τ.1 τ.2)
      (fun {N _} C g => IsOnePI C ∧ (IsSetCSelfEnergy C g ∨ N = 1)) Φ.openLine 3 ∧
    Graded.IsChargeNormalizedSelAt P Φ (withLineShares D τ.1 τ.2)
      (fun {N _} C g => IsOnePI C ∧ (ThreeLoop.IsSetC C g ∨ N = 1)) Φ.openLine 3

variable {P : Params} {D : Ct}

/-- The self-energy and the vertex graphs of the level-`2` share. -/
abbrev selfThree : Selection 1 0 := fun {N _} C g => IsOnePI C ∧ (IsSetCSelfEnergy C g ∨ N = 1)
abbrev vertexThree : Selection 1 1 := fun {N _} C g => IsOnePI C ∧ (ThreeLoop.IsSetC C g ∨ N = 1)

theorem selfThree_proper : Proper selfThree := ⟨fun _ _ h => h.1, fun _ _ h hn => ⟨h, .inr hn⟩⟩
theorem vertexThree_proper : Proper vertexThree := ⟨fun _ _ h => h.1, fun _ _ h hn => ⟨h, .inr hn⟩⟩

theorem dressedLine_iff (τ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    IsDressedLineShareOnShell P (flavors P) D τ ↔ ThreeLoop.IsVPShareOnShell P (flavors P) D τ.1 ∧
      Share P (flavors P) (D.withLevel 1 (fun _ => τ.1) (D.d₃ 1)) selfThree vertexThree τ.2 := by
  have h : (D.withLevel 1 (fun _ => τ.1) (D.d₃ 1)).d₃ 2 = D.d₃ 2 := by
    simp [Graded.Counterterms.withLevel]
  rw [IsDressedLineShareOnShell, Share, h]
  exact Iff.rfl

/-- Replacing level `1` by one triple for all flavours keeps the levels below `2` independent of the
flavour. -/
theorem uniform_withLevel (h : PowerCounting.Uniform (flavors P) D 2) (s : ℝ × ℝ × ℝ) :
    PowerCounting.Uniform (flavors P) (D.withLevel 1 (fun _ => s) (D.d₃ 1)) 2 := by
  intro x j hj
  by_cases h₁ : j = 1
  · simp [Graded.Counterterms.withLevel, h₁]
  · simpa [Graded.Counterterms.withLevel, h₁] using h x j hj

/-- **The shares of group III exist and are unique**, at admissible regulators and for counterterms
renormalized on shell through order `e⁴`. -/
theorem existsUnique_isDressedLineShareOnShell (hp : Physical P) (hd : lower P D) :
    ∃! τ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), IsDressedLineShareOnShell P (flavors P) D τ := by
  obtain ⟨σ, hσ, hu⟩ := Weak.share_exists_unique hp.toRegulated
    (uniform_withLevel (D := D) (PowerCounting.uniform hd _)
      (triple (ChainPilot.Marked.Coil.Panel.Solitary.portion P)))
    selfThree_proper vertexThree_proper
  refine ⟨(triple (ChainPilot.Marked.Coil.Panel.Solitary.portion P), σ), ?_, fun τ hτ => ?_⟩
  · exact (dressedLine_iff _).mpr ⟨(isVPShareOnShell_iff_portion hp hd _).mpr rfl, hσ⟩
  · obtain ⟨s, σ'⟩ := τ
    obtain ⟨h₁, h₂⟩ := (dressedLine_iff _).mp hτ
    obtain rfl := (isVPShareOnShell_iff_portion hp hd s).mp h₁
    rw [hu σ' h₂]

/-! ### The number of graphs -/

/-- The vertex `t` is on the open line. -/
def Reached {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ) (t : Fin N) : Prop :=
  ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

instance {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ) (t : Fin N) :
    Decidable (Reached C t) := by unfold Reached; infer_instance

/-- The three clauses of `ThreeLoop.IsSetC` for any number of external photons. -/
def HasSetC {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ)
    (g : Graded.Grading κ) : Prop :=
  (∀ t : Graded.CtVertex κ, κ t.1 = .photonCt → g t = 0) ∧
  ((∃ t₀ : Fin N, κ t₀ = .photonCt ∧ ∀ t : Fin N, t = t₀ ∨ Reached C t) ∨
    (∃ u w : Wick.FermionVertex κ, κ u.1 = .gauge ∧ κ w.1 = .gauge ∧ u ≠ w ∧
      C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u ∧
      ∀ t : Fin N, t = u.1 ∨ t = w.1 ∨ Reached C t) ∨
    ((∀ t : Fin N, Reached C t) ∧
      ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀))

instance {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ) (g : Graded.Grading κ) :
    Decidable (HasSetC C g) := by unfold HasSetC; infer_instance

instance {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Graded.Grading κ) :
    Decidable (IsSetCSelfEnergy C g) := decidable_of_iff (HasSetC C g) Iff.rfl

instance {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    Decidable (ThreeLoop.IsSetC C g) := decidable_of_iff (HasSetC C g) Iff.rfl

/-- In the complete list of the 73 one-particle-irreducible self-energy graphs of order `e⁶`, 24
have the shape `IsSetCSelfEnergy`, and 3 of these have a level-`1` counterterm. -/
theorem sigma_setC_count :
    ((List.range 7).map fun n => ((OrderNine.Campaign.Source.Sigma.table.rows n).filter fun e =>
      decide (IsSetCSelfEnergy e.rep e.grad)).length).sum = 24 ∧
    ((List.range 7).map fun n => ((OrderNine.Campaign.Source.Sigma.table.rows n).filter fun e =>
      decide (IsSetCSelfEnergy e.rep e.grad ∧ ∃ t, e.grad t = 1)).length).sum = 3 := by
  constructor <;> decide +kernel

/-- In the complete list of the 251 one-particle-irreducible vertex graphs of order `e⁷`, 56 have
the shape `ThreeLoop.IsSetC`, and 5 of these have a level-`1` counterterm. -/
theorem gamma_setC_count :
    ((List.range 8).map fun n => ((OrderNine.Campaign.Source.Gamma.table.rows n).filter fun e =>
      decide (ThreeLoop.IsSetC e.rep e.grad)).length).sum = 56 ∧
    ((List.range 8).map fun n => ((OrderNine.Campaign.Source.Gamma.table.rows n).filter fun e =>
      decide (ThreeLoop.IsSetC e.rep e.grad ∧ ∃ t, e.grad t = 1)).length).sum = 5 := by
  constructor <;> decide +kernel

/-- A graph with `gauge` vertices only and a closed fermion loop with three of them. -/
def HasTriangle {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ) : Prop :=
  (∀ t, κ t = .gauge) ∧ ∃ u : Wick.FermionVertex κ, ¬ Reached C u.1 ∧ C.1.1 (.inr u) ≠ .inr u ∧
    C.1.1 (C.1.1 (C.1.1 (.inr u))) = .inr u

instance {n N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 n κ) :
    Decidable (HasTriangle C) := by unfold HasTriangle; infer_instance

/-- **The families of the level-`2` counterterm for the self-energy.** Each of the 73
one-particle-irreducible self-energy graphs of order `e⁶` is the tree graph, or has a fourth-order
polarization on its photon (the family of II(a)), or two second-order ones (II(c)), or has the shape
`IsSetCSelfEnergy` (III), or is an open-line graph, or has a closed loop with three `gauge`
vertices. The last case is that of the two graphs with a three-photon loop, one for each direction
of the loop; they are in none of the families, and they cancel each other (Furry's theorem,
`QED.CyclePilot.sum_furry_revOne`). The first four cases exclude each other. An open-line graph with
the shape `IsSetCSelfEnergy` has a level-`1` counterterm: these three graphs are in the family of
III with the share `s`, and belong to the open-line group with the rest.

The theorem is about the self-energy graphs only, and its statement does not cover the vertex graphs
of order `e⁷`, which enter the charge condition. There too some graphs are in none of the
corresponding families: 54 graphs with a closed loop with an odd number of photons, which cancel in
the sum, and the six light-by-light graphs, with the external photon on a closed loop with four
photons. -/
theorem sigma_families : ∀ n : Fin 7, ∀ e ∈ (OrderNine.Campaign.Source.Sigma.table.rows n.val),
    (n.val = 1 ∨ TestSelfA e.rep ∨ TestSelfC e.rep ∨ IsSetCSelfEnergy e.rep e.grad ∨
      (∀ t, Reached e.rep t) ∨ HasTriangle e.rep) ∧
    (IsSetCSelfEnergy e.rep e.grad → n.val ≠ 1 ∧ ¬ TestSelfA e.rep ∧ ¬ TestSelfC e.rep) ∧
    (TestSelfA e.rep → n.val ≠ 1 ∧ ¬ TestSelfC e.rep) ∧ (TestSelfC e.rep → n.val ≠ 1) ∧
    (IsSetCSelfEnergy e.rep e.grad → (∀ t, Reached e.rep t) → ∃ t, e.grad t = 1) ∧
    (HasTriangle e.rep → n.val = 6 ∧ ¬ TestSelfA e.rep ∧ ¬ TestSelfC e.rep ∧
      ¬ IsSetCSelfEnergy e.rep e.grad ∧ ¬ ∀ t, Reached e.rep t) := by
  decide +kernel

end QED.FourLoop.Shares

end
