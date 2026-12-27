/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMeasure
public import QED.DimReg.GaussCert.LineSector
public import QED.FourLoop.LoopB.LinkWords
public import QED.FourLoop.SetFour.OuterLimitB
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Group IV(b): the combination of values, and the integrand

The electron has the mass `1` and the closed loop the mass `M`.

* `sec E`, `form E M`, `lines`: eleven lines and three numerators for the arrangement `E`. These
  are the families `4`, `3`, `4` of `Families`;
* `secX E`, `formX E M`, `linesX`: the same with one more line, the momentum of the inner photon
  with the mass `M`;
* `gramOf`: the scalar products as linear functions of the fourteen variables;
* `numer`: the numerator of a word; `powers`, `powersX`: the powers of the lines;
* `bareAt d M`: **the combination of values of labels** for the diagrams and the mass counterterm
  in the dimension `d`;
* `subAt d M`: the combination of values for the subtracted products;
* `integrand d M`: the integrand of the subtracted products in the scalar products; `IsTerm`: its
  products;
* `loopValue M`: the function whose value at `M = 1` is the coefficient of the group.

These are definitions only.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopB.Link

/-! ### The lines -/

/-- The photons `0, 1, 2, 3` and the electrons `4, 5`. -/
def outerVars : List Var := [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [1, -1, 0, 0, 0], [1, -1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩]

/-- The lines of the closed loop if the inner photon goes around the outer photon `k₀ - k₁`. -/
def loopVars₁ : List Var := [
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, -1, 0], [1, 0, 0, -1, 0]⟩,
  ⟨0, 1, [1, 0, 1, -1, 0], [1, 0, 1, -1, 0]⟩, ⟨0, 1, [0, 1, 1, -1, 0], [0, 1, 1, -1, 0]⟩,
  ⟨0, 1, [0, 1, 0, -1, 0], [0, 1, 0, -1, 0]⟩]

/-- The lines of the closed loop if the inner photon goes around the outer photon `k₀`. -/
def loopVars₀ : List Var := [
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [0, 0, 1, -1, 0], [0, 0, 1, -1, 0]⟩,
  ⟨0, 1, [1, 0, 1, -1, 0], [1, 0, 1, -1, 0]⟩, ⟨0, 1, [1, 0, 0, -1, 0], [1, 0, 0, -1, 0]⟩,
  ⟨0, 1, [0, 1, 0, -1, 0], [0, 1, 0, -1, 0]⟩]

/-- The numerators `k₂·p`, `k₃·p` and `k₀·k₂` or `k₁·k₂`. -/
def numVars (E : Fin 3) : List Var := [
  ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩,
  if E = 1 then ⟨0, 0, [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]⟩ else
    ⟨0, 0, [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]⟩]

/-- The lines of the closed loop. -/
def loopVars (E : Fin 3) : List Var := if E = 1 then loopVars₁ else loopVars₀

/-- The family of the arrangement `E`. -/
def sec (E : Fin 3) : Sec := ⟨11, 3, outerVars ++ loopVars E ++ numVars E⟩

/-- The family with the additional line `11`. -/
def secX (E : Fin 3) : Sec :=
  ⟨12, 3, outerVars ++ loopVars E ++ ⟨0, 1, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩ :: numVars E⟩

/-- The variables as a `GaussForm`. The loop mass is `M`. -/
noncomputable def form (E : Fin 3) (M : ℝ) : GaussForm 4 14 := (sec E).form 4 (M ^ 2)

/-- The lines among the fourteen variables. -/
def lines : Fin 11 ↪ Fin 14 := Fin.castAddEmb 3

/-- The fifteen variables as a `GaussForm`. -/
noncomputable def formX (E : Fin 3) (M : ℝ) : GaussForm 4 15 := (secX E).form 4 (M ^ 2)

/-- The lines among the fifteen variables. -/
def linesX : Fin 12 ↪ Fin 15 := Fin.castAddEmb 3

/-- The fourteen variables among the fifteen. -/
def skip : Fin 14 → Fin 15 := Fin.succAbove 11

/-! ### The numerators -/

section Gram

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **The scalar products** of `k₀, k₁, k₂, k₃` and the external momentum as functions of the
variables `X`. -/
noncomputable def gramOf (E : Fin 3) (M : ℝ) (X : Fin 14 → R) (a b : Fin 5) : R :=
  let h : R := algebraMap ℝ R (1 / 2)
  let t : R := algebraMap ℝ R (M ^ 2)
  let k03 := h * (X 0 + X 6 - (if E = 1 then X 7 else X 9))
  let k13 := h * (X 2 + X 6 - X 10)
  let k23 := if E = 1 then h * (X 0 + X 3 + X 6 - X 8) + X 13 - k03 else h * (X 3 + X 6 - X 7)
  let k02 := if E = 1 then X 13 else h * (X 8 - X 0 - X 3 - X 6) + k03 + k23
  let k12 := if E = 1 then h * (X 9 - X 2 - X 3 - X 6) + k13 + k23 else X 13
  let k01 := h * (X 0 + X 2 - X 1)
  let k0p := h * (X 4 - X 0)
  let k1p := h * (X 5 - X 2)
  (![![X 0, k01, k02, k03, k0p], ![k01, X 2, k12, k13, k1p], ![k02, k12, X 3, k23, X 11],
    ![k03, k13, k23, X 6 - t, X 12], ![k0p, k1p, X 11, X 12, -1]] : Fin 5 → Fin 5 → R) a b

omit [Algebra ℝ R] in
/-- The scalar product of two combinations of the momenta. -/
def dotOf (G : Fin 5 → Fin 5 → R) (v w : Mom) : R := ∑ a, ∑ b, (v a : R) * (w b : R) * G a b

omit [Algebra ℝ R] in
/-- The coefficient of a word of the electron line. -/
def wordCoef (E : Fin 3) (w : Fin 27) (G : Fin 5 → Fin 5 → R) : R :=
  let k := photonMom E
  (((electronWords.getD w ([], [])).2).map fun c => (c.1 : R) *
    (dotOf G k.1 k.1 ^ c.2.getD 0 0 * dotOf G k.1 k.2 ^ c.2.getD 1 0 *
      dotOf G k.2 k.2 ^ c.2.getD 2 0 * dotOf G k.1 ext ^ c.2.getD 3 0 *
        dotOf G k.2 ext ^ c.2.getD 4 0)).sum

omit [Algebra ℝ R] in
/-- **The numerator of a word** of the closed loop, with the word `w` of the electron line, in the
dimension `d` and for the loop mass `M`. -/
def numer (E : Fin 3) (w : Fin 27) (d M : R) (G : Fin 5 → Fin 5 → R)
    (s : List (Factor Mom)) : R :=
  wordCoef E w G * wordTrace d (dotOf G) M s

end Gram

/-! ### The powers of the lines -/

/-- The numbers of the lines of the closed loop, for the momenta `line E`. -/
def lineNo (E : Fin 3) : Fin 5 → ℕ :=
  ![![6, 7, 8, 9, 10], ![7, 8, 9, 10, 6], ![9, 8, 7, 6, 10]] E

/-- The number of propagators in a word on the line `h` of the closed loop. -/
def loopPower (E : Fin 3) (s : List (Factor Mom)) (h : ℕ) : ℕ :=
  ∑ i, if lineNo E i = h then propCount (fun v => decide (v = line E i)) s else 0

/-- The powers for a word with inner photon: `1` for the photons and the electrons. -/
def powers (E : Fin 3) (s : List (Factor Mom)) (h : Fin 14) : ℕ :=
  if h.val < 6 then 1 else loopPower E s h

/-- The powers for a product of the subtracted loop. The line `11` has the momentum of the inner
photon. -/
def powersX (E : Fin 3) (s : List (Factor Mom)) (h : Fin 15) : ℕ :=
  if h.val < 6 then 1 else
    if h.val = 11 then propCount (fun v => decide (v = inner)) s else loopPower E s h

/-- The powers for a word with a mass insertion. The inner photon is absent, and the line `7` is a
tadpole with the power `2`. -/
def powersMass (s : List (Factor Mom)) (h : Fin 14) : ℕ :=
  if h.val = 3 then 0 else if h.val < 6 then 1 else if h.val = 7 then 2 else loopPower 0 s h

/-- The same with a tadpole on the line `11` with the power `3`. -/
def powersMassX (s : List (Factor Mom)) (h : Fin 15) : ℕ :=
  if h.val = 3 then 0 else if h.val < 6 then 1 else if h.val = 11 then 3 else loopPower 0 s h

/-! ### The combinations of values -/

/-- The value of a word with the fourteen variables: the numerator is one polynomial. -/
noncomputable def wordValue (E : Fin 3) (w : Fin 27) (d M : ℝ) (n : Fin 14 → ℕ)
    (s : List (Factor Mom)) : ℂ :=
  (form E M).polyVal lines d (-1) (fun h => (n h : ℤ))
    (numer E w (.C d) (.C M) (gramOf E M MvPolynomial.X) s)

/-- The value of a word with the fifteen variables. -/
noncomputable def wordValueX (E : Fin 3) (w : Fin 27) (d M : ℝ) (n : Fin 15 → ℕ)
    (s : List (Factor Mom)) : ℂ :=
  (formX E M).polyVal linesX d (-1) (fun h => (n h : ℤ))
    (numer E w (.C d) (.C M) (gramOf E M fun h => MvPolynomial.X (skip h)) s)

/-- The common factor: `3072 * 4 = 12288`. -/
noncomputable def factor : ℝ := -(1 / 12288)

/-- **The combination of values of labels**: the sum over the `81` traces, one for each arrangement
`E` and each word `w`, and the mass counterterm on the mass shell. -/
noncomputable def bareAt (d M : ℝ) : ℂ := factor *
  (∑ E : Fin 3, ∑ w : Fin 27, ∑ p ∈ places,
      p.sign * wordValue E w d M (powers E (bareWord E w p)) (bareWord E w p) +
    ((d - 1) / (d - 3) * M : ℝ) * ∑ w : Fin 27, ∑ p ∈ massPlaces,
      p.sign * wordValue 0 w d M (powersMass (massWord w p)) (massWord w p))

/-- The coefficient of the mass insertion that is left after the subtraction. The tadpole with the
power `3` has the value `1 / (2 M²)` at `d = 4`, so its factor is `2 M²`; the other factor is
`5 / 2 * M` at `d = 4`. -/
noncomputable def massCoef (d M : ℝ) : ℝ :=
  2 * (d ^ 2 - 3 * d + 6) / (d * (d - 2) * (d - 3)) * (2 * M ^ 2) * M

/-- **The combination of values for the subtracted products.** -/
noncomputable def subAt (d M : ℝ) : ℂ := factor *
  (∑ E : Fin 3, ∑ w : Fin 27, ∑ p ∈ places, ((subWords E w p).map fun s =>
      (s.1 : ℂ) * wordValueX E w d M (powersX E s.2) s.2).sum +
    massCoef d M * ∑ w : Fin 27, ∑ p ∈ massPlaces,
      p.sign * wordValueX 0 w d M (powersMassX (massWord w p)) (massWord w p))

/-! ### The integrand -/

/-- A word over its lines, at the scalar products `G`. -/
noncomputable def wordFrac (E : Fin 3) (w : Fin 27) (d M : ℝ) (n : Fin 15 → ℕ)
    (G : Fin 5 → Fin 5 → ℂ) (s : List (Factor Mom)) : ℂ :=
  numer E w (d : ℂ) (M : ℂ) G s / ∏ h, (formX E M).lineAt G h ^ n h

/-- **The integrand** of the subtracted products and of the mass insertion. -/
noncomputable def integrand (d M : ℝ) (G : Fin 5 → Fin 5 → ℂ) : ℂ := factor *
  (∑ E : Fin 3, ∑ w : Fin 27, ∑ p ∈ places, ((subWords E w p).map fun s =>
      (s.1 : ℂ) * wordFrac E w d M (powersX E s.2) G s.2).sum +
    massCoef d M * ∑ w : Fin 27, ∑ p ∈ massPlaces,
      p.sign * wordFrac 0 w d M (powersMassX (massWord w p)) G (massWord w p))

/-- The products of the subtracted loop and of the mass insertion, with the powers of their
lines. -/
def IsTerm (E : Fin 3) (w : Fin 27) (n : Fin 15 → ℕ) (s : List (Factor Mom)) : Prop :=
  (∃ p ∈ places, s ∈ (subWords E w p).map Prod.snd ∧ n = powersX E s) ∨
    (E = 0 ∧ ∃ p ∈ massPlaces, s = massWord w p ∧ n = powersMassX s)

/-- The shift of the energies on the path: only the two outer momenta are moved. -/
noncomputable def pathShift : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ := pathShiftOn {0, 1}

/-! ### The function of the loop mass -/

/-- **The group as a function of the loop mass** `M`, for the electron mass `1` and with the mass
counterterm of a fermion of mass `M`. -/
noncomputable def loopValue (M : ℝ) : ℝ :=
  -(M⁻¹ / (3072 * Real.pi ^ 4)) * outerValue M⁻¹ renTensor

end QED.FourLoop.LoopB.Link

end
