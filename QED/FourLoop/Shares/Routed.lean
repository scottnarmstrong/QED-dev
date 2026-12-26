/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.PortionC

/-!
# The subtractions of groups II(a) and II(c) are the on-shell shares

The scheme `Single.scheme` moves parts of the group-V amplitude to II(a) and II(c) by explicit
formulas. Here the same amplitudes are written with any triples that satisfy the on-shell
definitions; no formula for the shares occurs in the statements.
-/

@[expose] public section
open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked.Coil
open QED.ChainPilot.KS (Physical)
open QED.OrderNine.Campaign.Ledger
noncomputable section

variable {P : Params} {D : Ct} {s t : ℝ × ℝ × ℝ}

/-- `D` with the triple `s = (d₁, d₂, d_m)` subtracted from the level-`2` fermion counterterms of
every flavour; all other counterterms are kept. -/
def subtract (s : ℝ × ℝ × ℝ) (D : Ct) : Ct where
  d₁ f k := D.d₁ f k - if k = 2 then s.1 else 0
  d₂ f k := D.d₂ f k - if k = 2 then s.2.1 else 0
  dm f k := D.dm f k - if k = 2 then s.2.2 else 0
  d₃ := D.d₃

/-- The share of the fourth-order polarization is the portion of group II(a). -/
theorem eq_portionA (hp : Physical P) (hd : lower P D)
    (hs : IsTwoLoopVPShareOnShell P (flavors P) D s) :
    s = triple (Panel.Ports.Single.portion P) :=
  (existsUnique_isTwoLoopVPShareOnShell hp.toRegulated hd).unique hs
    (portion_isTwoLoopVPShareOnShell hp hd)

/-- The share of the chain of two second-order polarizations is the portion of group II(c). -/
theorem eq_portionC (hp : Physical P) (hd : lower P D)
    (hs : IsVPChainTwoShareOnShell P (flavors P) D s) :
    s = triple (Panel.Ports.Balance.portion P) :=
  (existsUnique_isVPChainTwoShareOnShell hp.toRegulated hd).unique hs
    (portion_isVPChainTwoShareOnShell hp hd)

/-- **Group II(a)**: its raw graphs, plus the group-V amplitude at `D` minus the one with the
on-shell share of the fourth-order vacuum polarization subtracted at level `2`. -/
theorem routed_IIa (hp : Physical P) (hd : lower P D)
    (hs : IsTwoLoopVPShareOnShell P (flavors P) D s) :
    routed (lookup roster) Panel.Ports.Single.scheme .IIa P D =
      raw (lookup roster) .IIa P D +
        (raw (lookup roster) .V P D - raw (lookup roster) .V P (subtract s D)) := by
  rw [eq_portionA hp hd hs,two_loop_insertion]
  rfl

/-- **Group II(c)**: its raw graphs, plus the group-V amplitude with the share `s` of II(a)
subtracted minus the one with, in addition, the on-shell share `t` of the chain of two second-order
vacuum polarizations subtracted. -/
theorem routed_IIc (hp : Physical P) (hd : lower P D)
    (hs : IsTwoLoopVPShareOnShell P (flavors P) D s)
    (ht : IsVPChainTwoShareOnShell P (flavors P) D t) :
    routed (lookup roster) Panel.Ports.Single.scheme .IIc P D =
      raw (lookup roster) .IIc P D +
        (raw (lookup roster) .V P (subtract s D) -
          raw (lookup roster) .V P (subtract t (subtract s D))) := by
  rw [eq_portionA hp hd hs,eq_portionC hp hd ht,same_line]
  rfl

end
end QED.FourLoop.Shares
end
