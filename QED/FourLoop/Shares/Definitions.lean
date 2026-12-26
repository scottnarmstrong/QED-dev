/-
Released under Apache 2.0.
-/
module

public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.Frozen.ThreeLoop.IsSetA

/-!
# The on-shell shares of the level-two electron counterterms

The three-loop definition `QED.ThreeLoop.IsVPShareOnShell` fixes the share of the order-`e⁴`
electron counterterms `(d₁, d₂, d_m)` that belongs to the second-order vacuum polarization. This
file states the same conditions one order higher, for the two families that the four-loop groups
II(a) and II(c) subtract:

* `IsTwoLoopVPShareOnShell`: one fourth-order vacuum-polarization element on the photon of the
  one-loop self-energy and of the one-loop vertex;
* `IsVPChainTwoShareOnShell`: a chain of two second-order elements on that photon.

In both, a triple `s = (d₁, d₂, d_m)` (coefficients before the factor `e⁶`) replaces the level-`2`
fermion counterterms, and the on-shell conditions of orders `e⁶` (self-energy, value and slope)
and `e⁷` (charge) are imposed on the family together with its tree graph.
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop.Shares

/-- **The one-loop self-energy with one single-loop insertion on its photon**: the self-energy
analogue of `QED.ThreeLoop.IsSetA`, that is, the same conditions without the middle vertex `b` and
the external photon. There are `gauge` vertices `a`, `c` and photon fields `sa, sc, x, y` such that
the open line is `Ψ̄(y) → c → a → Ψ(x)`; the photon leaves `a` through `sa`, contracted with `x`,
and reaches `c` through `sc`, contracted with `y`; and between `x` and `y` there is either one
`photonCt` vertex, `x` and `y` being its two fields, or one closed fermion loop that carries `x` and
`y` and all the other vertices.

At total graded order `6` the open line has order `2`, so the insertion has order exactly `4`: it is
one fourth-order vacuum-polarization element. The graphs are
* the three two-loop vacuum-polarization graphs: four `gauge` vertices on the loop, the two not
  carrying `x`, `y` joined by an internal photon (a self-energy part on either line of the loop, or
  the vertex-type graph);
* the two loops with two `gauge` vertices and a level-`0` `fermionCt` on either line;
* the two loops with one `gauge` and one level-`0` `gaugeCt` vertex, which carries `x` or `y`;
* the level-`1` `photonCt`, with its two field pairings.
Every flavour of a loop is summed inside the value. No counterterm of the open line occurs. -/
def IsTwoLoopVPSelfEnergy {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) : Prop :=
  ∃ (a c : Wick.FermionVertex κ) (sa sc x y : Wick.PhotonSlot κ),
    κ a.1 = .gauge ∧ κ c.1 = .gauge ∧
    C.1.1 (.inl 0) = .inr a ∧ C.1.1 (.inr a) = .inr c ∧ C.1.1 (.inr c) = .inl 0 ∧
    sa.1 = a.1 ∧ sc.1 = c.1 ∧ C.1.2 (.inr sa) = .inr x ∧ C.1.2 (.inr sc) = .inr y ∧
    ((κ x.1 = .photonCt ∧ y.1 = x.1 ∧ y ≠ x ∧ ∀ t : Fin N, t = a.1 ∨ t = c.1 ∨ t = x.1) ∨
      ∃ u w : Wick.FermionVertex κ, u.1 = x.1 ∧ w.1 = y.1 ∧
        (∀ i : Fin 1, ¬ (C.1.1).SameCycle (.inl i) (.inr u)) ∧
        (C.1.1).SameCycle (.inr u) (.inr w) ∧
        ∀ t : Fin N, t = a.1 ∨ t = c.1 ∨
          ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inr u) (.inr v))

/-- **The one-loop self-energy whose photon carries a chain of `n` second-order elements**: the
self-energy analogue of `QED.VPChain.IsVPChain n`, that is, the same conditions without the middle
vertex `b` and the external photon. The open line is `Ψ̄(y) → c → a → Ψ(x)` with two `gauge`
vertices; the `n + 1` photon lines `src i — dst i` lead from `a` to `c`; and each of the `n`
insertions between them is a closed loop of two `gauge` vertices or one `photonCt` vertex. There is
no other vertex.

For `n = 2` at total graded order `6` every `photonCt` has level `0`, and the graphs are
bubble–bubble, bubble–`δ₃`, `δ₃`–bubble and `δ₃`–`δ₃`; both field pairings of a `photonCt` occur, as
distinct contractions. -/
def IsVPChainSelfEnergy (n : ℕ) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 0 κ) : Prop :=
  ∃ (a c : Wick.FermionVertex κ) (src dst : Fin (n + 1) → Wick.PhotonSlot κ),
    κ a.1 = .gauge ∧ κ c.1 = .gauge ∧
    C.1.1 (.inl 0) = .inr a ∧ C.1.1 (.inr a) = .inr c ∧ C.1.1 (.inr c) = .inl 0 ∧
    (src 0).1 = a.1 ∧ (dst (Fin.last n)).1 = c.1 ∧
    (∀ i, C.1.2 (.inr (src i)) = .inr (dst i)) ∧
    (∀ i : Fin n,
      (κ (dst i.castSucc).1 = .gauge ∧ κ (src i.succ).1 = .gauge ∧
        (dst i.castSucc).1 ≠ (src i.succ).1 ∧
        ∃ u w : Wick.FermionVertex κ, u.1 = (dst i.castSucc).1 ∧ w.1 = (src i.succ).1 ∧
          C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u) ∨
      (κ (dst i.castSucc).1 = .photonCt ∧ (src i.succ).1 = (dst i.castSucc).1 ∧
        src i.succ ≠ dst i.castSucc)) ∧
    ∀ t : Fin N, t = a.1 ∨ t = c.1 ∨
      ∃ i : Fin n, t = (dst i.castSucc).1 ∨ t = (src i.succ).1

/-- **`s = (d₁, d₂, d_m)` is the share of the level-`2` electron counterterms that belongs to the
fourth-order vacuum polarization.** With the level-`2` fermion counterterms of `D` replaced by `s`
(for every flavour, `d₃⁽²⁾` kept):
* the on-shell conditions of order `e⁶`, value and slope at `p̸ = -M`, hold for the self-energy
  graphs `IsTwoLoopVPSelfEnergy` together with the tree graph;
* the charge condition of order `e⁷` at zero momentum transfer holds for the vertex graphs
  `QED.ThreeLoop.IsSetA` together with the tree graph.

The tree graph is the contraction with one vertex (`N = 1`). A single vertex has order `6` or `7`
only at level `2`, so it is the `fermionCt` vertex with `d₂`, `d_m`, respectively the `gaugeCt`
vertex with `d₁`. The clause `∀ t, κ t ≠ .gauge` of the three-loop definition would not do here: at
order `6` it also admits the one-loop self-energy with two level-`0` `gaugeCt` vertices.

The graphs of the family read `D` at the levels `0` and `1` only, so the conditions are affine in
`s`. -/
def IsTwoLoopVPShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) : Prop :=
  Graded.IsOnShellSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (IsTwoLoopVPSelfEnergy C ∨ N = 1)) Φ.openLine 3 ∧
    Graded.IsChargeNormalizedSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (ThreeLoop.IsSetA C ∨ N = 1)) Φ.openLine 3

/-- **`s = (d₁, d₂, d_m)` is the share of the level-`2` electron counterterms that belongs to the
chain of two second-order vacuum polarizations.** The conditions are those of
`IsTwoLoopVPShareOnShell` for the self-energy graphs `IsVPChainSelfEnergy 2` and the vertex graphs
`QED.VPChain.IsVPChain 2`, again together with the tree graph (`N = 1`). -/
def IsVPChainTwoShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) : Prop :=
  Graded.IsOnShellSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (IsVPChainSelfEnergy 2 C ∨ N = 1)) Φ.openLine 3 ∧
    Graded.IsChargeNormalizedSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (VPChain.IsVPChain 2 C ∨ N = 1)) Φ.openLine 3

end QED.FourLoop.Shares

end
