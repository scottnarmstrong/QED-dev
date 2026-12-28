/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTermParts
public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopC.NumC.Conv
public import QED.FourLoop.LoopC.NumC.Point.Rel211.Tables

/-!
# The certificate for the function 211 at `x = 1`

* `S`: the functions;
* `pieces`: the certificate, with one piece for each family. All functions belong to the first one.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

noncomputable section

/-- The labels of the functions. -/
def funs : List ℕ := [
  0x566668878866666, 0x566668878676676, 0x566667986867676, 0x566686776867677,
  0x566668877677676, 0x566667886777676, 0x566678787776666, 0x566667876867776,
  0x566667877867766, 0x566668977767766, 0x566687867867667, 0x666678877696676,
  0x566687667777767, 0x566677876777676, 0x566678776777766, 0x566676877767677,
  0x566687767776677, 0x566677787776667, 0x566687777767667, 0x566677867777676,
  0x566667877767776, 0x566677786777676, 0x566678677767767, 0x566677777686677,
  0x566677776867677, 0x566677777877666, 0x566667876777776, 0x566686776777677,
  0x566687676777767, 0x566677777867667, 0x566667877777676, 0x666676977777676,
  0x666688677777766, 0x566688776777766, 0x566666977777677, 0x666677777696677,
  0x566688777677667, 0x666668777867776, 0x666676877867677, 0x666677777696767,
  0x566697677777667, 0x766666a77777767, 0x666666a77777776, 0x566677776777677,
  0x566677776777776, 0x566677767777677, 0x566677777767767, 0x566677777677677,
  0x566677767777767, 0x666677777777676, 0x566677777777676, 0x566677777777667,
  0x666686777777767, 0x666676877777677, 0x566668777777776, 0x566686777777677,
  0x566677877777676, 0x566687777777676, 0x566677778767767, 0x566677877777667,
  0x666677777867677, 0x666668777777776, 0x666677877777676, 0x666678777777766,
  0x666678777777676, 0x666677777867767, 0x666677877777766, 0x766687677777767,
  0x766687777777667, 0x566677778767776, 0x566677777867767, 0x566677777777677,
  0x566677777777776, 0x566677777777767, 0x666677777777776, 0x666677777777677,
  0x666677777777767, 0x766677777777767, 0x566677777777577, 0x666677777777775,
  0x566677778776667, 0x566678778667767, 0x566676886777677, 0x566678677867767,
  0x566668877777676, 0x566686877767677, 0x666667977867776, 0x666686877867677,
  0x666668877867776, 0x666677777867776, 0x566666a76777777, 0x566666a77767777,
  0x566677777767776, 0x666677777777766, 0x566677776777767, 0x566678767777677,
  0x566687776777776, 0x766677777777757]

/-- The functions of the certificate, each of them one label. -/
def S (j : Fin 98) : Side := LoopB.NumberB.one (funs.getD j 0)

/-- The parameters of the numbers: fields of `416` bits for `14` powers of `d - 4`, with
coefficients below `2 ^ 380`. -/
def box : QED.Algebra.RowCert.Box := ⟨416, 380, 1, 1, 14⟩

/-- **The certificate.** -/
def pieces : Pieces 98 where
  P := box
  tab := tabOneThree (mvPoint.tab 56)
  l := 98
  σ := id
  home _ := 0
  g₀ := one.g0
  g j := one.g.getD j 0
  bp i := packTarget [goal.getD i (0, .nil)]
  m := 4
  ρ := 6

/-- The template with the number `o`. -/
abbrev tpl (o : ℕ) : Src := one.L.at one.L.d (2 ^ one.dS / 2) o

/-- The term with the number `q`. -/
abbrev term (q : ℕ) : ByLabel.Term := one.T.at one.T.d 2048 q

/-- The rows of the part `t` of the table are accepted; it starts with the row `j`, and the sum of
the weights goes from `s` to `s'`. -/
abbrev PartR (t : BT ByLabel.Row) (j s s' : ℕ) : Prop :=
  RowsPart box.cfg (infs partsOneThree mvPoint one.n 0 one.nO tpl) one.rows one.R.d
    t 7 j s s'

/-- The labels above `A` and at most `B` are accepted, and their terms have the weight `W`. -/
abbrev PartL (A B W : ℕ) : Prop :=
  LabelPiece (act box.cfg one.R one.R.d (2 ^ one.d / 2) one.T one.T.d) box.cfg.isZ
    (zeroR zeroLab) ((one.rows + 1) * 2 ^ 20) A B W

end

end QED.FourLoop.LoopC.NumC.Point.Rel211

end
