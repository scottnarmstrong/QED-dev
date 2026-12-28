/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Words
public import QED.FourLoop.LoopC.LinkShift

/-!
# Group IV(d): the convergent products

The diagrams of `Words.lean`, written as products which converge one by one near `d = 4`.

* `secs`, `shellU`, `formU`, `gramU`, `valueU`: for each order of the photons the union of eleven
  lines with the three lines `k_j ^ 2 + 1`, and the value of a product;
* `boxes`: the closed loop with a photon momentum at the vertices `0` and `3`, and with the indices
  of these vertices inserted into the lines of the loop;
* `oneTerms`: the open line with one insertion, with propagators expanded at the external momentum
  zero. The products with the weight zero and the odd products are left out;
* `twoTerms`: the open line with two insertions, with a photon momentum for each insertion;
* `subAt`: the combination of values; `bareU`: the eighteen diagrams, written with the lines of the
  union;
* `lineD`, `boxV`, `ringV`: the lines and the closed loop at complex momenta;
* `sumV`: the same combination as a function of complex momenta in four dimensions, `integrand`:
  its values on the path where the energy of each photon momentum `k₀, k₁, k₂` is moved by
  `r / (4 (1 + r))`, with the length `r` of its spatial part;
* `prefactor`: the powers of `π`.

No relation between `subAt` and `bareAt` is proved here.
-/

@[expose] public section

noncomputable section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.TotalProof.Lbl (restE)
open QED.FourLoop.LoopC (Mom Term ix sl el numer gramC sqAt wordMat)

namespace QED.FourLoop.LoopD

/-! ### The union of the lines

The numbers are those of the families for `0, …, 10`: the photons `0, …, 3`, the electrons
`4, 5, 6`, the loop `7, …, 10`. The lines `k_j ^ 2 + 1` have the numbers `11, 12, 13`, the three
numerators `14, 15, 16`. -/

/-- The two lines of the loop which depend on the order. -/
def ringRows : Fin 3 → List (List ℤ) := ![[[0, -1, 0, 1, 0], [0, 0, -1, 1, 0]],
  [[0, -1, 0, 1, 0], [0, -1, 1, 1, 0]], [[-1, 1, -1, 1, 0], [0, 0, -1, 1, 0]]]

/-- The lines and numerators for one order. All masses are `1`. -/
def secU (F : Fin 3) : Sec :=
  let q (a : ℤ) (u : List ℤ) : Var := ⟨a, 0, u, u⟩
  ⟨14, 3, [q 0 [1, 0, 0, 0, 0], q 0 [-1, 1, 0, 0, 0], q 0 [0, -1, 1, 0, 0], q 0 [0, 0, 1, 0, 0],
    q 1 [1, 0, 0, 0, 1], q 1 [0, 1, 0, 0, 1], q 1 [0, 0, 1, 0, 1],
    q 1 [0, 0, 0, 1, 0], q 1 [-1, 0, 0, 1, 0]] ++ (ringRows F).map (q 1) ++
    [q 1 [1, 0, 0, 0, 0], q 1 [0, 1, 0, 0, 0], q 1 [0, 0, 1, 0, 0],
    ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩,
    ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The three orders. -/
def probU : Prob := ⟨4, -1, 0, [secU 0, secU 1, secU 2]⟩

theorem shellU_zero : probU.Shell 0 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)

theorem shellU_one : probU.Shell 1 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)

theorem shellU_two : probU.Shell 2 0 1 :=
  Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)

/-- **The conditions for values** hold for each order. -/
theorem shellU : ∀ F : Fin 3, probU.Shell F 0 1
  | 0 => shellU_zero
  | 1 => shellU_one
  | 2 => shellU_two

/-- The quadratic forms of the variables. -/
def formU (F : Fin 3) : GaussForm 4 17 := (secU F).form 4 1

/-- The lines among the variables. -/
def linesU : Fin 14 ↪ Fin 17 := Fin.castAddEmb 3

/-- The variables of the family among those of the union. -/
def toUnion (h : Fin 14) : Fin 17 := if h < 11 then h.castLE (by omega) else h.natAdd 3

/-- The scalar products as functions of the variables of the union. -/
def gramU {R : Type*} [CommRing R] [Algebra ℝ R] (F : Fin 3) (X : Fin 17 → R) (a b : Fin 5) : R :=
  gramF F (fun h => X (toUnion h)) a b

/-- The powers of the lines of a product. -/
def powersU (τ : List (Factor Mom) × Term) (h : Fin 17) : ℕ := τ.2.den.count h.val

/-- The value of a product on the union. -/
def valueU (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) : ℂ :=
  (formU F).polyVal linesU d (-1) (fun h => (powersU τ h : ℤ))
    (numer (.C d) 1 (gramU F MvPolynomial.X) τ)

/-! ### The closed loop -/

/-- The number of the line after the vertex `j` of the loop. -/
def ringNo : Fin 4 → ℕ := ![8, 9, 10, 7]

/-- The vertices: the photon momenta `k₀` and `k₂` at the photons `0` and `3`. -/
def corner (n : ℕ) : Factor Mom := if n = 0 then sl (k 0) else if n = 3 then sl (k 2) else ix n

/-- The loop with the index `0` inserted into the line `a` and the index `3` into the line `b`. -/
def boxTerm (F : Fin 3) (a b : Fin 4) : Term where
  coef := 1
  word := (List.finRange 4).flatMap fun j => corner (ord F j) :: .prop (ring F j) ::
    ((if j = a then [ix 0, .prop (ring F j)] else []) ++
      if j = b then [ix 3, .prop (ring F j)] else [])
  den := [8, 9, 10, 7, ringNo a, ringNo b]

/-- The lines between the photons `0` and `2`, and between the photons `3` and `2`. -/
def arcs : Fin 3 → List (Fin 4 × Fin 4) := ![[(0, 2), (1, 2)], [(3, 2)], [(0, 1), (0, 2)]]

/-- **The closed loop with two factors of photon momenta.** The signs of the derivatives and of the
momentum `-k₂` cancel. -/
def boxes (F : Fin 3) : List Term := (arcs F).map fun a => boxTerm F a.1 a.2

/-! ### The open line with one insertion -/

/-- The product of two terms. -/
def join (a b : Term) : Term := ⟨a.coef * b.coef, a.word ++ b.word, a.den ++ b.den⟩

/-- The open line with the parts `S j` in place of the propagators. -/
def openTerm (front : List (Factor Mom)) (S : Fin 3 → Term) : Term :=
  join ⟨1, front, []⟩ ((List.finRange 3).foldr
    (fun (j : Fin 3) t => join ⟨1, [ix j], []⟩ (join (S j) t)) ⟨1, [ix 3], []⟩)

/-- The external momentum as a slashed vector. -/
def pp : Factor Mom := sl LoopC.ext

/-- The parts of the propagator `j`: at external momentum zero, with one factor of the external
momentum, the remainder with two factors, and the derivative of this remainder. -/
def part (j : Fin 3) : Fin 4 → Term :=
  let o : Factor Mom := .prop (k j)
  let e : Factor Mom := el (k j)
  let a := 11 + j.val
  let n := 4 + j.val
  ![⟨1, [o], [a]⟩, ⟨-1, [o, pp, o], [a, a]⟩, ⟨1, [o, pp, o, pp, e], [a, a, n]⟩,
    ⟨-1, [o, pp, o, pp, e, pp, e], [a, a, n, n]⟩]

/-- All choices of parts. -/
def choices : List (Fin 3 → Fin 4) :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b => (List.finRange 4).map
    fun c => ![a, b, c]

/-- The choices without derivative, except those with fewer than two factors of the external
momentum. -/
def powerChoices : List (Fin 3 → Fin 4) :=
  choices.filter fun c => decide ((∀ j, c j ≠ 3) ∧ 2 ≤ ∑ j, (c j).val)

/-- The choices with the derivative of one remainder. -/
def derivChoices : List (Fin 3 → Fin 4) :=
  choices.filter fun c => decide ((List.finRange 3).countP (fun j => c j = 3) = 1)

/-- **The open line with one insertion**: weight `1 / 4`. With the external momentum in front a
product with `n` factors has the coefficient `n - 1`, and without it `-n`. -/
def oneTerms : List Term :=
  let t (front : List (Factor Mom)) (c : Fin 3 → Fin 4) (n : ℤ) : Term :=
    join ⟨n, [], []⟩ (openTerm front fun j => part j (c j))
  powerChoices.map (fun c => t [pp] c ((∑ j, (c j).val : ℕ) - 1)) ++
    derivChoices.map (fun c => t [pp] c 1) ++
    powerChoices.map (fun c => t [] c (-(∑ j, (c j).val : ℕ))) ++
    derivChoices.map fun c => t [] c (-1)

/-! ### The open line with two insertions -/

/-- A propagator. -/
def plain (j : Fin 3) : Term := ⟨1, [el (k j)], [4 + j.val]⟩

/-- A spatial insertion between two propagators. -/
def gain (j : Fin 3) (z : Factor Mom) : List Term :=
  let n := 4 + j.val
  [⟨-1, [sl (k j), z, el (k j)], [n, n]⟩, ⟨-1, [.prop LoopC.ext, z, sl (k j)], [n, n]⟩]

/-- Two spatial insertions between three propagators. -/
def gainTwo (j : Fin 3) (z z' : Factor Mom) : List Term :=
  (gain j z).map fun t => join t ⟨1, [z', el (k j)], [4 + j.val]⟩

/-- The open line with two spatial insertions, `z` to the left of `z'`. -/
def pairTerms (front : List (Factor Mom)) (z z' : Factor Mom) : List Term :=
  (List.finRange 3).flatMap fun i => ((List.finRange 3).filter (i ≤ ·)).flatMap fun j =>
    if i = j then (gainTwo i z z').map fun t => openTerm front (Function.update plain i t)
    else (gain i z).flatMap fun t => (gain j z').map fun t' =>
      openTerm front (Function.update (Function.update plain i t) j t')

/-- **The open line with two insertions**: weight `-1 / (2 (d - 1) (d - 2))`. -/
def twoTerms : List Term :=
  ((spatial 4).flatMap fun z => (spatial 5).flatMap fun z' =>
    pairTerms [.prop LoopC.ext, z, z'] z z') ++
  (spatial 4).flatMap fun z => pairTerms [.prop LoopC.ext] z z

/-! ### The combinations -/

/-- The photons, the closed loop and the open line together. The first word is that of the loop. -/
def full (F : Fin 3) (L : List Term) : List (List (Factor Mom) × Term) :=
  (boxes F).flatMap fun a => L.map fun b =>
    (a.word, ⟨a.coef * b.coef, b.word, [0, 1, 2, 3] ++ a.den ++ b.den⟩)

/-- The weight of the products with two insertions. -/
def pairWeight (d : ℝ) : ℝ := -(1 / (2 * (d - 1) * (d - 2)))

/-- The combination of a function of the products, with the factor `2` for the reflected orders. -/
def combine (d : ℝ) (f : Fin 3 → List (Factor Mom) × Term → ℂ) : ℂ :=
  -(1 / 256) * ∑ F : Fin 3, 2 * ((1 / 4) * ((full F oneTerms).map (f F)).sum +
    pairWeight d * ((full F twoTerms).map (f F)).sum)

/-- **The combination of values of the convergent products.** -/
def subAt (d : ℝ) : ℂ := combine d fun F => valueU F d

/-- A word of the open line of `Words.lean` as a product on the union. -/
def plainTerm (F : Fin 3) (w : List (Factor Mom)) : List (Factor Mom) × Term :=
  (loopWord F, ⟨1, w, [0, 1, 2, 3, 8, 9, 10, 7] ++ List.replicate (powers w 4) 4 ++
    List.replicate (powers w 5) 5 ++ List.replicate (powers w 6) 6⟩)

/-- **The eighteen diagrams on the union.** -/
def bareU (d : ℝ) : ℂ :=
  let v (F : Fin 3) (L : List (List (Factor Mom))) : ℂ := (L.map fun w =>
    valueU F d (plainTerm F w)).sum
  ∑ F : Fin 3, -(1 / 256) * (2 * ((1 / 4) * v F wordsP -
    ((1 / (4 * (d - 1)) : ℝ) : ℂ) * v F wordsE -
    ((1 / (2 * (d - 1) * (d - 2)) : ℝ) : ℂ) * v F wordsM))

/-! ### Four dimensions, complex momenta -/

/-- The momenta of the lines of the union. -/
def rowU (F : Fin 3) (n : ℕ) : Mom :=
  [k 0, k 1 - k 0, k 2 - k 1, k 2, LoopC.ext + k 0, LoopC.ext + k 1, LoopC.ext + k 2,
    ring F 3, ring F 0, ring F 1, ring F 2, k 0, k 1, k 2].getD n 0

/-- **The lines at complex momenta** `m`: the photons without mass, the others with mass `1`. -/
def lineD (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (n : ℕ) : ℂ :=
  sqAt m (rowU F n) + if n < 4 then 0 else 1

/-- A word divided by its lines, for the values `i` of the indices. -/
def termV (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (τ : Term) : ℂ :=
  τ.coef * (wordMat 1 m i τ.word).trace * (τ.den.map fun n => (lineD F m n)⁻¹).prod

/-- **The integrand of the closed loop** with two factors of photon momenta, one order, at complex
momenta. -/
def boxV (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) : ℂ :=
  ((boxes F).map (termV F m i)).sum

/-- One order of the loop with four plain vertices. -/
def ringV (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) : ℂ :=
  termV F m i ⟨1, loopWord F, [8, 9, 10, 7]⟩

/-- **A product at complex momenta** `m`: `k₀, k₁, k₂, l` and the external momentum. -/
def fracV (F : Fin 3) (d : ℝ) (m : Fin 5 → Fin 4 → ℂ) (τ : List (Factor Mom) × Term) : ℂ :=
  numer (d : ℂ) 1 (gramC m) τ / ∏ h, (formU F).lineAt (gramC m) h ^ powersU τ h

/-- **The combination of the products at complex momenta.** -/
def sumV (m : Fin 5 → Fin 4 → ℂ) : ℂ := combine 4 fun F => fracV F 4 m

/-- The length of the spatial part. -/
def lengthS (q : Fin 3 → ℝ) : ℝ := √(∑ b, q b ^ 2)

/-- The shift `r / (4 (1 + r))` of an energy, with the length `r` of the spatial part: half of the
shift `r / (2 (1 + r))` which is used for the groups IV(b) and IV(c). -/
def shiftS (q : Fin 3 → ℝ) : ℝ := lengthS q / (4 * (1 + lengthS q))

/-- **The path**: the energies of `k₀, k₁, k₂` are moved, the loop momentum stays real. -/
def pathD (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ := if i = 3 then 0 else -shiftS (q i)

/-- The five momenta on the path. -/
def momD (q : Fin 4 → Fin 4 → ℝ) : Fin 5 → Fin 4 → ℂ :=
  Fin.snoc (α := fun _ => Fin 4 → ℂ) (fun i => Fin.cons (α := fun _ => ℂ)
    ((q i 0 : ℂ) - Complex.I * pathD (QED.DimReg.spatial q) i) fun b => (q i b.succ : ℂ)) (restE 1)

/-- The integrand of the coefficient. -/
def integrand (q : Fin 4 → Fin 4 → ℝ) : ℂ := sumV (momD q)

/-- **The powers of `π`**: the factor of the coefficient, and the factor `π⁻²` of the loop. -/
theorem prefactor (I : ℂ) : -(1 / (256 * (Real.pi : ℂ) ^ 6)) * (((Real.pi : ℂ) ^ 2)⁻¹ * I) =
    ((Real.pi : ℂ) ^ 8)⁻¹ * (-(1 / 256) * I) := by
  have h : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### Tests -/

example : (oneTerms.length, twoTerms.length) = (100, 108) := by decide +kernel

example : ((List.finRange 3).map fun F => (boxes F).length) = [2, 1, 2] := by decide +kernel

/-- All products have lines of the union only. -/
theorem den_lt : ∀ F : Fin 3, ∀ τ ∈ full F (oneTerms ++ twoTerms), ∀ n ∈ τ.2.den, n < 14 := by
  decide +kernel

end QED.FourLoop.LoopD

end

end
