/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions

/-!
# The charge and the magnetic moment in the hard limit

The photons of a set `S` are hard. In the limit each block of a word is replaced by its number, and
the words without hard photons that are left have given values. This file has only definitions, in
two groups.

The limits of the words:

* `BlockNumbers`: the numbers of the hard blocks as functions of the names of their photons, and
  `HasWardIdentity`, the relation `v = -a` between them.
* `contractBlocks`: the value of a word after all its hard blocks are replaced.
* `reducedValues`: the values of all words of the self-energies and vertices after this replacement.
* `HasWordLimits`, `HasHardWordLimits`: these values are the limits of the words at the scale `τ`.
* `hardSideSeries`, `hardVertexSeries`: the sums of the numbers of the hard words.

Words read from the left, block after block:

* `IsRestWord`: the word can stand behind a cut, for given photons that are open at the cut.
* `restSum`: the sum over all words that can stand behind a cut.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.FourLoop.ProperTime (dimBand)
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- The series of one photon: `1` at the set `{i}`, and `0` at all other sets. -/
def Series.single (i : Photon) : Series := fun T => if T = {i} then 1 else 0

/-- A number times a series. -/
def Series.scale (r : ℂ) (f : Series) : Series := fun T => r * f T

end

end QED.FourLoop.GroupV

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### The value of a word after its hard blocks are replaced -/

/-- A number for each hard word, given by the names of its photons, and each of its lines. -/
abbrev LineFunction := List Photon → ℕ → ℂ

/-- **The numbers of the hard blocks** as complex numbers. The real numbers for a word of points are
in `HardNumbers`. -/
structure BlockNumbers where
  /-- The coefficient of the slashed momentum. -/
  a : LineFunction
  /-- The scalar coefficient. -/
  b : LineFunction
  /-- The number of the word with a unit point in the line. -/
  g : LineFunction
  /-- The number of the word with the external vertex in the line. -/
  v : LineFunction

/-- **The Ward identity for hard words**: `v = -a` for every line of a word with at most three
photons. -/
def HasWardIdentity (D : BlockNumbers) : Prop :=
  ∀ T w, IsIrreducibleWord T w → T.card ≤ 3 → ∀ e, e + 1 < w.length → D.v w e = -D.a w e

/-- The names of the hard photons of a block, in the order of their ends. -/
def hardNames (S : Finset Photon) (B : PhotonWord) : List Photon :=
  B.filterMap fun x => match x with
    | .photon i => if i ∈ S then some i else none
    | _ => none

/-- The sum over the lines of a hard word. -/
def sumOverLines (f : LineFunction) (w : List Photon) : ℂ :=
  ∑ e ∈ Finset.range (w.length - 1), f w e

/-- What the block `B` leaves in the word, with the coefficients. A block without loose points
leaves nothing or a unit point; a block with one loose point leaves this point. -/
def blockReplacements (D : BlockNumbers) (S : Finset Photon) (B : PhotonWord) :
    List (ℂ × PhotonWord) :=
  let w := hardNames S B
  let e := loosePosition S B
  if B.length = 1 then [(1, B)] else
  match loosePoints S B with
  | [] => [(sumOverLines D.a w, []), (sumOverLines D.a w + sumOverLines D.b w, [.unit])]
  | [.unit] => [(D.g w e, [.unit])]
  | [x] => [(D.v w e, [x])]
  | _ => []

/-- **The value of a word after its hard blocks are replaced**, from the list of its blocks and the
values `V` of the words that are left. -/
def contractBlocks (D : BlockNumbers) (S : Finset Photon) (V : PhotonWord → ℂ) :
    List PhotonWord → ℂ
  | [] => V []
  | B :: Bs => ((blockReplacements D S B).map fun x =>
      x.1 * contractBlocks D S (fun y => V (x.2 ++ y)) Bs).sum

/-! ### The limits of the words -/

/-- The values of the words without hard photons. -/
structure SlowValues where
  /-- The self-energy at rest. -/
  selfEnergy : PhotonWord → ℂ
  /-- The magnetic moment, the part at transfer zero. -/
  rest : PhotonWord → ℂ
  /-- The magnetic moment, the part linear in the transfer. -/
  transfer : PhotonWord → ℂ
  /-- The charge. -/
  charge : PhotonWord → ℂ

/-- The self-energy word `v` after its hard blocks are replaced. If the word is one block, its value
is the number of this block. -/
def reducedSelfEnergyWord (D : BlockNumbers) (S : Finset Photon) (V : SlowValues)
    (v : PhotonWord) : ℂ :=
  let w := hardNames S v
  let bs := blocksFrom S [] [] v
  if bs.length = 1 then
    match loosePoints S v with
    | [] => sumOverLines D.a w + sumOverLines D.b w
    | [.unit] => D.g w (loosePosition S v)
    | _ => 0
  else contractBlocks D S V.selfEnergy bs

/-- The vertex word `v` after its hard blocks are replaced. For the magnetic moment the transfer
point is inserted in each line, with the momentum `-1/2` before the external vertex and `1/2` behind
it. -/
def reducedVertexWord (D : BlockNumbers) (S : Finset Photon) (V : SlowValues) (mag : Bool)
    (v : PhotonWord) : ℂ :=
  if mag then
    contractBlocks D S V.rest (blocksFrom S [] [] v) +
      ∑ e ∈ Finset.range (lineCount v),
        (if Point.external ∈ v.take (e + 1) then 1 / 2 else -1 / 2) *
          contractBlocks D S V.transfer (blocksFrom S [] [] (v.insertIdx (e + 1) .transfer))
  else contractBlocks D S V.charge (blocksFrom S [] [] v)

/-- **The words of the self-energies and vertices after their hard blocks are replaced.** -/
def reducedValues (D : BlockNumbers) (S : Finset Photon) (V : SlowValues) : WordValues where
  selfEnergyAt _ _ w j _ :=
    ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
      reducedSelfEnergyWord D S V (insertUnits (markedWord w none) a)
  vertex mag _ _ w p j k :=
    ∑ a ∈ Reference.massOrders (markedWord w (some p)) p j k,
      reducedVertexWord D S V mag (insertUnits (markedWord w (some p)) a)

/-- The values of the words of points at the photon parameters `t`, in dimension `d`. -/
def slowWordValues (d : ℝ) (t : Times) : SlowValues where
  selfEnergy v := ((∏ i ∈ (Finset.univ.filter fun i => Point.photon i ∈ v), t i) *
    massReading v d t 1 : ℝ)
  rest v := ((∏ i ∈ (Finset.univ.filter fun i => Point.photon i ∈ v), t i) *
    pauliRest v d t / (8 * (d - 1) * (d - 2)) : ℝ)
  transfer v := ((∏ i ∈ (Finset.univ.filter fun i => Point.photon i ∈ v), t i) *
    pauliTransfer v d t / (8 * (d - 1) * (d - 2)) : ℝ)
  charge v := ((∏ i ∈ (Finset.univ.filter fun i => Point.photon i ∈ v), t i) *
    chargeReading v d t : ℝ)

/-- **The words have hard limits**: with the photons of `S` at the scale `τ`, the values `W` tend to
the values `L`. This is for the words that occur in one reading (`mag = true`: the magnetic moment,
`mag = false`: the charge) if the photons have the sides `c`. -/
def HasWordLimits (c : Sides) (mag : Bool) (W L : WordValues) (d : ℝ) (t : Times)
    (S : Finset Photon) : Prop :=
  ∀ T w, IsIrreducibleWord T w →
    ((∃ a, (a = Side.before ∨ a = Side.after) ∧ ∀ i ∈ T, c i = a) → ∀ j : ℕ, T.card + j ≤ 3 →
      Tendsto (fun τ => (scaleWeight true d τ S T : ℂ) *
        W.selfEnergy d (rescaledTimes true S τ t) w j) (𝓝[>] 0) (𝓝 (L.selfEnergy d t w j))) ∧
    ∀ p, IsPosition w (some p) → (∀ i ∈ T, c i = sidesAt w p i) → ∀ j k : ℕ, T.card + j + k ≤ 4 →
      Tendsto (fun τ => (scaleWeight true d τ S T : ℂ) *
        W.vertex mag d (rescaledTimes true S τ t) w p j k) (𝓝[>] 0) (𝓝 (L.vertex mag d t w p j k))

/-- **The words of set `s` have hard limits**, for the readings `mag` with `M mag`: there are
numbers of the hard blocks with the Ward identity, and the limits are the words with these numbers.
-/
def HasHardWordLimits (s : SetIndex) (M : Bool → Prop) : Prop :=
  ∀ c, IsInSet s c → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∃ D : BlockNumbers, HasWardIdentity D ∧
    ∀ S mag, M mag → HasWordLimits c mag wickWords (reducedValues D S (slowWordValues d t)) d t S

/-! ### The sums of the numbers of the hard words -/

/-- The sum of the numbers `f` over the lines of all hard words with the photons `U`, if these
photons are in `S` and have the side `a`. -/
def hardSideSeries (f : LineFunction) (S : Finset Photon) (c : Sides) (a : Side) : Series :=
  fun U => if U ⊆ S ∧ (∀ i ∈ U, c i = a) then
    ∑ w ∈ irreducibleWords U, sumOverLines f (List.ofFn w) else 0

/-- **One plus the sum of the numbers of the hard words with the external vertex**, for photons of
`S` with the sides `c`. -/
def hardVertexSeries (D : BlockNumbers) (S : Finset Photon) (c : Sides) : Series :=
  Series.one + fun U =>
    if U ⊆ S then
      ∑ w ∈ irreducibleWords U, ∑ p ∈ Finset.Ico 1 (2 * U.card),
        if ∀ i ∈ U, c i = sidesAt (List.ofFn w) p i then D.v (List.ofFn w) (p - 1) else 0
    else 0

/-! ### Words behind a cut -/

/-- The photons that are open behind the first part `u` of a word. The photons `O` are open at the
beginning, and the photons `T` lie completely in the word. -/
def openAfter (O T : Finset Photon) (u : PhotonWord) : Finset Photon :=
  (O.filter fun i => u.count (.photon i) = 0) ∪ T.filter fun i => u.count (.photon i) = 1

/-- The points before the external vertex. -/
def beforeVertex (v : PhotonWord) : PhotonWord := v.takeWhile fun x => x ≠ .external

/-- **The word `v` can stand behind a cut**, or behind the beginning if `b` is true. The photons `O`
are open at the cut, the photons `T` lie completely in `v`. The external vertex is in `v` if `q` is
true, and the transfer point if `κ` is true. The photons have the sides `c`: a photon behind the
external vertex has the side `a`, and if `q` is false all photons of `T` have this side. -/
def IsRestWord (c : Sides) (a : Side) (b : Bool) (O : Finset Photon) (q κ : Bool)
    (T : Finset Photon) (v : PhotonWord) : Prop :=
  Disjoint O T ∧ (b = true → T.Nonempty) ∧
  (∀ i, v.count (.photon i) = if i ∈ O then 1 else if i ∈ T then 2 else 0) ∧
  v.count .external = (if q then 1 else 0) ∧ v.count .transfer = (if κ then 1 else 0) ∧
  (∀ n < v.length, (b = true → 0 < n) → (openAfter O T (v.take n)).Nonempty) ∧
  (∀ i ∈ T, c i = if q then
    (if (beforeVertex v).count (.photon i) = 0 then a
      else if (beforeVertex v).count (.photon i) = 1 then Side.crossing else Side.before)
    else a) ∧
  ∀ i ∈ O, q = true →
    c i = if (beforeVertex v).count (.photon i) = 0 then Side.crossing else Side.before

/-- All points. -/
def allPoints : Finset (Point 4) :=
  {.external, .unit, .transfer} ∪ Finset.univ.image fun i : Photon => (.photon i : Point 4)

/-- All words with at most `n` points. -/
def wordsUpTo : ℕ → Finset PhotonWord
  | 0 => {[]}
  | n + 1 => {[]} ∪ (allPoints ×ˢ wordsUpTo n).image fun x => x.1 :: x.2

/-- The momentum of the transfer point: `-1/2` before the external vertex and `1/2` behind it. A
word without transfer point has the factor `1`. -/
def transferSign (q : Bool) (v : PhotonWord) : ℂ :=
  if .transfer ∈ v then (if q = true ∧ Point.transfer ∈ beforeVertex v then -1 / 2 else 1 / 2)
  else 1

/-- The masses of the unit points of a word, for the mass shifts `m` of the two sides. -/
def unitMasses (m : Side → Series) (a : Side) (q : Bool) (v : PhotonWord) : Series :=
  if q then Series.mul (Series.pow (m Side.before) ((beforeVertex v).count .unit))
    (Series.pow (m a) (v.count .unit - (beforeVertex v).count .unit))
  else Series.pow (m a) (v.count .unit)

/-- **The sum over all words that can stand behind a cut**, with the hard blocks replaced. `m` are
the mass shifts of the unit points, `V` is the value of the word without hard photons that is left.
The other arguments are those of `IsRestWord`. -/
def restSum (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side) (m : Side → Series)
    (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) : Series := fun T =>
  ∑ U ∈ T.powerset, ∑ v ∈ (wordsUpTo 14).filter (IsRestWord c a b O q κ U),
    transferSign q v * contractBlocks D S V (blocksFrom S [] [] v) * unitMasses m a q v (T \ U)

/-- The value of a word with the point `x` before it. -/
def consValue (V : PhotonWord → ℂ) (x : Point 4) : PhotonWord → ℂ := fun y => V (x :: y)

/-- The side of the photons at a cut: before the external vertex if this vertex is still to come,
otherwise `a`. -/
def currentSide (a : Side) (q : Bool) : Side := if q then Side.before else a

/-- The values of the words that are left of a self-energy word. If the word is one hard block, its
value is the number of this block, so nothing has the value `0` and one unit point the value `1`. -/
def selfEnergyEnd (V : PhotonWord → ℂ) : PhotonWord → ℂ := fun y =>
  if y = [] then 0 else if y = [.unit] then 1 else V y

end

end QED.FourLoop.GroupV.Word

end
