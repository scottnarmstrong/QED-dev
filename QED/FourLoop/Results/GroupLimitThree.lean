/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Groups.PartsLimit
public import QED.FourLoop.Groups.TransferThree
public import QED.FourLoop.Results.GroupLimitC

/-!
# The four-loop group III: the statement and its reduction to one amplitude

Group III has two sets of graphs that need different counterterms (`GroupIIIPart`):
* the 825 graphs `IsSetIII`, among them the 150 diagrams, with the level-`1` electron counterterm
  minus its share `s`;
* the 83 graphs `IsDressedLineInsertion`, with the level-`1` electron counterterm `s` and the
  level-`2` electron counterterm `σ`.
The pair `(s, σ)` is given by `Shares.IsDressedLineShareOnShell`.

**`IsGroupIIICoefficient A` is the statement that group III contributes `A` to the coefficient of
`(α/π)⁴`. No theorem in this file proves it for any `A`.** It is proved with
`A = SetThree.coefficientIII` as `SetThree.isOrderNinePartsLimit_III` in
`QED.FourLoop.SetThree.GroupTheorem`. Proved here are:
* there is at most one such `A` (`IsGroupIIICoefficient.unique`);
* the counterterms in the statement exist and are unique (`existsUnique_isGroupIIIData`);
* the statement follows if the amplitude `markedVertex` has the vertex value `A`
  (`isGroupIIICoefficient_of_value`);
* for `ε > 0` this amplitude is what group III keeps of the graphs with the label III at `D` when
  the 15 insertions at `s` go to group II(b), plus what the graphs with the label V lose when the
  shares are subtracted from their counterterms (`markedVertex_eq`).
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.KS (VertexValue Physical)
open QED.FourLoop.Shares (withLineShares IsDressedLineShareOnShell)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop

/-! ### The statement -/

/-- The two sets of graphs of group III. -/
inductive GroupIIIPart
  /-- The graphs with a second-order vacuum polarization on a photon. -/
  | dressed
  /-- The open-line graphs with a counterterm that subtracts a subgraph with such a photon. -/
  | insertion
  deriving DecidableEq

instance : Fintype GroupIIIPart := ⟨{.dressed, .insertion}, fun a => by cases a <;> decide⟩

theorem GroupIIIPart.sum {M : Type} [AddCommMonoid M] (f : GroupIIIPart → M) :
    ∑ a, f a = f .dressed + f .insertion :=
  Finset.sum_pair (by decide)

/-- The graphs of the two parts. No graph is in both
(`not_isSetIII_and_isDressedLineInsertion`). -/
def GroupIIIPart.graphs : GroupIIIPart → Selection
  | .dressed => fun C g => IsSetIII C g
  | .insertion => fun C g => IsDressedLineInsertion C g

/-- The counterterms of the two parts, for given shares `s` and `σ`. -/
def GroupIIIPart.counterterms (D : Ct) (s σ : ℝ × ℝ × ℝ) : GroupIIIPart → Ct
  | .dressed => noLoopRemainder D s
  | .insertion => withLineShares D s σ

/-- **The counterterms of group III.** `E` is a family of counterterms for the two parts that comes
from `D` and the on-shell shares `(s, σ)` of `IsDressedLineShareOnShell`:
* the graphs with the vacuum polarization have the counterterms of `D`, with `s` subtracted from the
  level-`1` electron counterterms. The part `s` subtracts a subgraph with a second vacuum
  polarization and belongs to group II(b);
* the insertions have the electron counterterms `s` at level `1` and `σ` at level `2`. The rest of
  these counterterms belongs to other groups.

All counterterms of level `0`, and the photon counterterms, are those of `D`. The level-`2` electron
counterterms of `D` are not used: no graph of the first part reads them. -/
def IsGroupIIIData (P : Params) (D : Ct) (E : GroupIIIPart → Ct) : Prop :=
  ∃ τ, IsDressedLineShareOnShell P (electronFlavors P) D τ ∧
    E = GroupIIIPart.counterterms D τ.1 τ.2

/-- **The statement for group III.** It is proved with `A = SetThree.coefficientIII` as
`SetThree.isOrderNinePartsLimit_III` in `QED.FourLoop.SetThree.GroupTheorem`.
Group III, with its counterterm graphs at the on-shell shares `IsGroupIIIData`, contributes `A` to
the coefficient of `(α/π)⁴` of the electron `g/2 - 1` in the theory with electrons only. The order
of the limits is that of `IsOrderNinePartsLimit`. -/
def IsGroupIIICoefficient (A : ℝ) : Prop :=
  IsOrderNinePartsLimit (fun a => a.graphs) IsGroupIIIData A

/-- **Group III has at most one coefficient.** -/
theorem IsGroupIIICoefficient.unique {A B : ℝ} (h : IsGroupIIICoefficient A)
    (h' : IsGroupIIICoefficient B) : A = B :=
  IsOrderNinePartsLimit.unique h h'

/-! ### The shares -/

open scoped Classical in
/-- The shares of group III, and `0` if there are none. -/
noncomputable def dressedLineShare (P : Params) (D : Ct) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  if h : ∃ τ, IsDressedLineShareOnShell P (electronFlavors P) D τ then h.choose else 0

variable {P : Params} {D : Ct} {A : ℝ}

theorem isDressedLineShareOnShell_iff (hp : Physical P) (hd : lower P D)
    (τ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    IsDressedLineShareOnShell P (electronFlavors P) D τ ↔ τ = dressedLineShare P D := by
  obtain ⟨w, hw, hu⟩ := Shares.existsUnique_isDressedLineShareOnShell hp hd
  have h : ∃ τ, IsDressedLineShareOnShell P (electronFlavors P) D τ := ⟨w, hw⟩
  have hs : dressedLineShare P D = w := (dite_eq_left h).trans (hu _ h.choose_spec)
  rw [hs]
  exact ⟨hu τ, fun e => e ▸ hw⟩

theorem isGroupIIIData_iff (hp : Physical P) (hd : lower P D) (E : GroupIIIPart → Ct) :
    IsGroupIIIData P D E ↔
      E = GroupIIIPart.counterterms D (dressedLineShare P D).1 (dressedLineShare P D).2 := by
  simp only [IsGroupIIIData, isDressedLineShareOnShell_iff hp hd, exists_eq_left]

/-- **The counterterms of group III exist and are unique**, at admissible regulators and for
counterterms renormalized on shell through order `e⁴`. -/
theorem existsUnique_isGroupIIIData (hp : Physical P) (hd : lower P D) :
    ∃! E, IsGroupIIIData P D E :=
  ⟨_, (isGroupIIIData_iff hp hd _).mpr rfl, fun _ h => (isGroupIIIData_iff hp hd _).mp h⟩

/-! ### Reduction to one amplitude -/

/-- **From an amplitude `Y` with a known value to a statement with several parts.** At admissible
regulators and renormalized counterterms, `Data` has exactly one solution `f P D`, and the sum of
the parts is `Y` for `ε > 0`. -/
theorem isOrderNinePartsLimit_of_value {ι : Type} [Fintype ι] {Sel : ι → Selection}
    {Data : Params → Ct → (ι → Ct) → Prop} {Y : Amplitude} {f : Params → Ct → ι → Ct}
    (hs : ∀ P D, Physical P → lower P D → ∀ E, Data P D E ↔ E = f P D)
    (hY : ∀ P D, Physical P → lower P D → ∀ p' p ε, 0 < ε →
      ∑ a, shapeAmplitude (Sel a) P (f P D a) p' p ε = Y P D p' p ε)
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue Y P A) :
    IsOrderNinePartsLimit (fun a => Sel a) Data A := by
  have hlim (X : Params) (D : Ct) (hX : Physical X) (hD : lower X D) (p' p : Momentum)
      (W : OrderNine.Vertex) :
      IsPartsVertexLimit X (f X D) (fun a => Sel a) p' p W ↔ Approaches (Y X D p' p) W :=
    forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j =>
      tendsto_congr' (eventually_nhdsWithin_of_forall fun ε hε => by
        have e := congrFun (congrFun (congrFun (hY X D hX hD p' p ε hε) μ) i) j
        simp only [Finset.sum_apply, Matrix.sum_apply] at e
        exact e)
  intro P he hm η hη
  obtain ⟨RM, h⟩ := Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    fun _ _ _ a b => And.intro a.1 b
  refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' X hX => ?_⟩
  subst hX
  obtain ⟨hp, hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ'
  refine ⟨hD, fun D hl => ⟨⟨_, (hs _ D hp hl _).mpr rfl⟩, fun E hE => ?_⟩⟩
  obtain rfl := (hs _ D hp hl E).mp hE
  obtain ⟨Q, hQ, h⟩ := h D hl
  refine ⟨Q, hQ, fun p' p a b c d e k => ?_⟩
  obtain ⟨⟨V, hV⟩, ht⟩ := h p' p ⟨a, b, c, d, e, k⟩
  exact ⟨⟨V, (hlim _ D hp hl p' p V).mpr hV⟩, fun W hW => ht W ((hlim _ D hp hl p' p W).mp hW)⟩

/-- **Group III with its counterterms**, at the shares `dressedLineShare`. -/
noncomputable def markedVertex : Amplitude := fun P D =>
  shapeAmplitude (fun C g => IsSetIII C g) P (noLoopRemainder D (dressedLineShare P D).1) +
    shapeAmplitude (fun C g => IsDressedLineInsertion C g) P
      (withLineShares D (dressedLineShare P D).1 (dressedLineShare P D).2)

/-- The counterterms of the two parts at the shares `dressedLineShare`. -/
noncomputable def markedCounterterms (P : Params) (D : Ct) : GroupIIIPart → Ct :=
  GroupIIIPart.counterterms D (dressedLineShare P D).1 (dressedLineShare P D).2

theorem markedVertex_sum (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) :
    ∑ a : GroupIIIPart, shapeAmplitude a.graphs P (markedCounterterms P D a) p' p ε =
      markedVertex P D p' p ε := by
  rw [GroupIIIPart.sum]
  rfl

/-- **Reduction for group III.** If the amplitude `markedVertex` has the vertex value `A` for every
nonzero charge and positive mass, then group III contributes `A`. -/
theorem isGroupIIICoefficient_of_value
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue markedVertex P A) :
    IsGroupIIICoefficient A := by
  have hs (P : Params) (D : Ct) (hp : Physical P) (hd : lower P D) (E : GroupIIIPart → Ct) :
      IsGroupIIIData P D E ↔ E = markedCounterterms P D := isGroupIIIData_iff hp hd E
  unfold IsGroupIIICoefficient
  exact isOrderNinePartsLimit_of_value (ι := GroupIIIPart) (Sel := GroupIIIPart.graphs)
    (Data := IsGroupIIIData) (Y := markedVertex) (f := markedCounterterms) hs
    (fun P D _ _ p' p ε _ => markedVertex_sum P D p' p ε) h

/-- **The amplitude of group III in terms of the labels**: the graphs with the label III at `D`,
minus the 15 insertions that go to group II(b), plus what the open-line graphs lose when the shares
are subtracted. -/
theorem markedVertex_eq (hp : Regulated P) (hd : lower P D) (p' p : Momentum) {ε : ℝ}
    (hε : 0 < ε) :
    markedVertex P D p' p ε =
      raw (lookup roster) .III P D p' p ε -
        shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P
          (atOne D (dressedLineShare P D).1) p' p ε +
        (raw (lookup roster) .V P D p' p ε - raw (lookup roster) .V P
          (lineRemainder D (dressedLineShare P D).1 (dressedLineShare P D).2) p' p ε) := by
  have h₁ := isSetIII_transfer hp hd (dressedLineShare P D).1 p' p hε
  have h₂ := openLine_transfer hp (PowerCounting.uniform hd _) (dressedLineShare P D).1
    (dressedLineShare P D).2 p' p hε
  rw [raw_III_shape, raw_V]
  exact (congrArg₂ (· + ·) (eq_sub_of_add_eq h₁.symm)
    (eq_sub_of_add_eq' h₂.symm) : _ + _ = _ + _)

end QED.FourLoop

end
