/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.Contraction

@[expose] public section

open QED.WickModel (Contraction)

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

end QED.FourLoop.Shares

end
