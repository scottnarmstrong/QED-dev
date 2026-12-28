/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Words

/-!
# Group IV(d): the diagrams as words

The integrand of the group is a sum of products of two traces: the closed loop of mass `1` with
four photons, and the electron line with the insertions of the Pauli projection.

* `ord`, `ring`, `loopWord`: the three orders of the photons on the loop;
* `line`, `wordsP`, `wordsE`, `wordsM`: the open line with one and with two insertions;
* `gramF`, `powers`, `valueF`: the value of a product in the families `0, 1, 2`;
* `bareAt`: **the eighteen diagrams in the dimension `d`**: their contribution to the Pauli form
  factor at momentum transfer zero, as a finite sum of dimensionally regularized integrals.

These are definitions only, with tests of the powers.
-/

@[expose] public section

noncomputable section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom ix sl el numer)

namespace QED.FourLoop.LoopD

/-! ### Words. Momenta `k₀, k₁, k₂, l` and the external momentum. Indices: `0, …, 3` the photons,
`4` and `5` the insertions. -/

/-- The momenta `k₀, k₁, k₂`: sums of photon momenta. -/
def k : Fin 3 → Mom := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]
/-- The loop momentum. -/
def l : Mom := ![0, 0, 0, 1, 0]

/-- The order of the photons on the loop in the families `0, 1, 2`. -/
def ord : Fin 3 → Fin 4 → ℕ := ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]]

/-- The lines `8, 9, 10, 7` of the loop. -/
def ring (F : Fin 3) : Fin 4 → Mom :=
  ![l - k 0, ![l - k 1, l - k 1, l - k 0 + k 1 - k 2] F, ![l - k 2, l - k 1 + k 2, l - k 2] F, l]

/-- The loop, read in the direction of its lines. -/
def loopWord (F : Fin 3) : List (Factor Mom) :=
  (List.finRange 4).flatMap fun j => [ix (ord F j), .prop (ring F j)]

/-- The open line; `A j` are the insertions on the line `j`. -/
def line (A : Fin 3 → List (Factor Mom)) : List (Factor Mom) :=
  ((List.finRange 3).flatMap fun j : Fin 3 =>
    ix j :: el (k j) :: (A j).flatMap fun z => [z, el (k j)]) ++ [ix 3]

/-- One insertion. -/
def places₁ (z : Factor Mom) : List (Fin 3 → List (Factor Mom)) :=
  (List.finRange 3).map fun j i => if i = j then [z] else []

/-- Two insertions, `z` to the left of `z'`. -/
def places₂ (z z' : Factor Mom) : List (Fin 3 → List (Factor Mom)) :=
  (List.finRange 3).flatMap fun j => ((List.finRange 3).filter (j ≤ ·)).map fun j' i =>
    (if i = j then [z] else []) ++ if i = j' then [z'] else []

/-- An insertion along the spatial directions: an index, and the external momentum twice. -/
def spatial (q : ℕ) : List (Factor Mom) := [ix q, sl LoopC.ext]

/-- The words with one insertion along the external momentum: weight `1 / 4`. -/
def wordsP : List (List (Factor Mom)) :=
  (places₁ (sl LoopC.ext)).map fun A => .prop LoopC.ext :: line A

/-- The words with one spatial insertion: weight `-1 / (4 (d - 1))`. -/
def wordsE : List (List (Factor Mom)) :=
  (spatial 4).flatMap fun z => (places₁ z).map fun A => z :: line A

/-- The words with two spatial insertions: weight `-1 / (2 (d - 1) (d - 2))`. -/
def wordsM : List (List (Factor Mom)) :=
  ((spatial 4).flatMap fun z => (spatial 5).flatMap fun z' => (places₂ z z').map fun A =>
    .prop LoopC.ext :: z :: z' :: line A) ++
  (spatial 4).flatMap fun z => (places₂ z z).map fun A => .prop LoopC.ext :: line A

/-! ### Values in the families `0, 1, 2` -/

/-- The scalar products as functions of the fourteen variables of the family `F`; the loop mass is
`1`. -/
def gramF {R : Type*} [CommRing R] [Algebra ℝ R] (F : Fin 3) (X : Fin 14 → R) (a b : Fin 5) : R :=
  let h : R := algebraMap ℝ R (1 / 2)
  let k11 := X 5 - 2 * X 11
  let k01 := h * (X 0 + k11 - X 1)
  let k12 := h * (k11 + X 3 - X 2)
  let k02 := X 13
  let k0l := h * (X 7 + X 0 - X 8)
  let k1l' := h * (X 7 + k11 - X 9)
  let k2l := if F = 1 then h * (X 10 - X 7 - k11 - X 3) + k1l' + k12 else h * (X 7 + X 3 - X 10)
  let k1l := if F = 2 then h * (X 9 - X 7 - X 0 - k11 - X 3) + k0l + k2l + k01 - k02 + k12
    else k1l'
  let k0p := h * (X 4 - X 0)
  let k2p := h * (X 6 - X 3)
  (![![X 0, k01, k02, k0l, k0p], ![k01, k11, k12, k1l, X 11], ![k02, k12, X 3, k2l, k2p],
    ![k0l, k1l, k2l, X 7 - 1, X 12], ![k0p, X 11, k2p, X 12, -1]] : Fin 5 → Fin 5 → R) a b

/-- The power of an electron line: `1` and one more for each insertion on it. -/
def powers (w : List (Factor Mom)) (h : ℕ) : ℕ :=
  if 4 ≤ h ∧ h ≤ 6 then propCount (fun v => decide (v = LoopC.ext + ![1, 0, 0, 0, 0] ∧ h = 4 ∨
    v = LoopC.ext + ![0, 1, 0, 0, 0] ∧ h = 5 ∨ v = LoopC.ext + ![0, 0, 1, 0, 0] ∧ h = 6)) w
  else if h ≤ 10 then 1 else 0

/-- The value of the loop `F` with the word `w` of the open line. -/
def valueF (F : Fin 3) (d : ℝ) (w : List (Factor Mom)) : ℂ :=
  ((LoopB.Families.prob.sec F).form 4 1).polyVal (LoopB.Families.prob.sec F).lines d (-1)
    (fun h => (powers w h.val : ℤ))
    (numer (.C d) 1 (gramF F fun h => MvPolynomial.X (Fin.cast (by fin_cases F <;> rfl) h))
      (loopWord F, ⟨1, w, []⟩))

/-- **The eighteen diagrams in the dimension `d`**: their contribution to the Pauli form factor at
momentum transfer zero, in units of `(α / π) ^ 4`. It is a finite sum of dimensionally regularized
values (`GaussForm.val`) of four-loop integrals, with the external momentum on the mass shell and
all fermion masses equal to `1`.

* The sum over `F` is over three orders of the photons on the closed loop. The factor `2` counts
  their reflections, which have the same values. The three places of the external photon on the
  electron line are in the lists of words.
* `wordsP`, `wordsE`, `wordsM` with the weights `1 / 4`, `-1 / (4 (d - 1))` and
  `-1 / (2 (d - 1) (d - 2))` are the projection on the Pauli form factor in the dimension `d`.
* The factor `-1 / 256` is the sign `-1` of the closed fermion loop times `(1 / 4) ^ 4`. Each of
  the four photons brings the square of the charge, `4 π α`, and one loop integral, which has the
  factor `1 / (16 π ^ 2)` in four dimensions with the normalization of the values used here. The
  product is `(1 / 4) (α / π)`. -/
def bareAt (d : ℝ) : ℂ := -(1 / 256) * ∑ F : Fin 3, 2 *
  ((1 / 4) * (wordsP.map (valueF F d)).sum -
    ((1 / (4 * (d - 1)) : ℝ) : ℂ) * (wordsE.map (valueF F d)).sum -
    ((1 / (2 * (d - 1) * (d - 2)) : ℝ) : ℂ) * (wordsM.map (valueF F d)).sum)

/-! ### Tests of the definitions -/

/-- The electron lines have together the power `3` and one more for each insertion. -/
example : (wordsP.map fun w => (powers w 4, powers w 5, powers w 6)) =
    [(2, 1, 1), (1, 2, 1), (1, 1, 2)] := by decide +kernel
example : (wordsE.all fun w => powers w 4 + powers w 5 + powers w 6 = 4) = true := by
  decide +kernel
example : (wordsM.all fun w => powers w 4 + powers w 5 + powers w 6 = 5) = true := by
  decide +kernel

example : (wordsP.length, wordsE.length, wordsM.length) = (3, 6, 36) := by decide +kernel

end QED.FourLoop.LoopD

end

end
