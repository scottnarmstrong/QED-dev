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

end QED.FourLoop.Shares

end
