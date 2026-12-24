/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossSum
public import QED.ThreeLoopE.SetECtDens

/-!
# The crossed remainder from the letters: definitions

The identity `crossB ct d a = (crossSum b g).val d a` at fixed photon parameters is divided into
independent statements. **This file has only definitions; none of the statements is proved here.**

* `LetterEq T L`: the electron integral of one letter `T` converges and is the finite sum `L`.
* `FamEq S B L`: for one family, the electron integral of the subtracted density `S` minus that of
  the unsubtracted density `B` is `L`, after the mean over the photon names. `FamA`, ..., `FamJ`.
* `LowJ₁`, ..., `LowA₂`: the values of the six lower functions in the products `crossProd`.
* `DataEq`: the data of Theorem R are the subtracted density up to a factor (f3b, f3g, f3i).
* `LetterAlg`: the algebraic statement. The letters of all families plus the products are the
  counterterm density `ct`.

All statements are for almost every `a` and for all irrational real `d` in one interval
`(4, 4 + r)`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossMaj

/-! ### The form of the statements -/

/-- The property `P d a` for almost every `a` and all irrational real `d` in some `(4, 4 + r)`. -/
def PhAll {p : ℕ} (P : ℂ → (Fin p → ℝ) → Prop) : Prop :=
  ∃ r > 0, ∀ᵐ a ∂volume.restrict (orth (Fin p)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r → P d a

/-- **The value of a letter**: a coefficient times a product of functions of separate photons. The
first factor has the photon `0`; the order does not matter, because the mean follows. -/
inductive LVal
  /-- One function of one photon and one function of two. -/
  | two (c : ℂ → ℂ) (f : ℂ → ℝ → ℂ) (g : ℂ → ℝ → ℝ → ℂ)
  /-- Three functions of one photon. -/
  | three (c : ℂ → ℂ) (f g h : ℂ → ℝ → ℂ)

/-- The value at the photon parameters `a`. -/
def LVal.val : LVal → ℂ → (Fin 3 → ℝ) → ℂ
  | .two c f g, d, a => c d * (f d (a 0) * g d (a 1) (a 2))
  | .three c f g h, d, a => c d * (f d (a 0) * g d (a 1) * h d (a 2))

/-- A finite sum of values. -/
def lsum (L : List LVal) (d : ℂ) (a : Fin 3 → ℝ) : ℂ := (L.map fun v => v.val d a).sum

/-- **One letter** `T` with `q` electron parameters, with its sign in the subtracted density: its
electron integral converges, and its mean over the photon names is that of `L`. -/
def LetterEq {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) (L : List LVal) : Prop :=
  PhAll (fun d a => IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q))) ∧
    PhAll fun d a => photonSym (eInt (T d)) a = photonSym (lsum L d) a

/-- **One family**: the subtracted density `S` minus the unsubtracted density `B`. -/
def FamEq {q : ℕ} (S B : ℂ → (Fin (3 + q) → ℝ) → ℂ) (L : List LVal) : Prop :=
  PhAll fun d a => photonSym (fun a => eInt (S d) a - eInt (B d) a) a = photonSym (lsum L d) a

/-- The value of a term in the sum `crossSum` is `w` times the integral of the density `S`. -/
def DataEq {q : ℕ} (T : ETerm 3) (w : ℂ) (S : ℂ → (Fin (3 + q) → ℝ) → ℂ) : Prop :=
  PhAll fun d a => T.val d a = w * eInt (S d) a

/-- The mean over the names of two photons. -/
noncomputable def photonSym₂ (g : (Fin 2 → ℝ) → ℂ) (a : Fin 2 → ℝ) : ℂ :=
  1 / 2 * (g a + g ![a 1, a 0])

/-- **A lower function of one photon** with the data `T`. -/
def LowEq₁ (T : ETerm 1) (f : ℂ → ℝ → ℂ) : Prop := PhAll fun d a => T.val d a = f d (a 0)

/-- **A lower function of two photons** with the data `A` (f2a) and `B` (f2b). -/
def LowEq₂ (A B : ETerm 2) (g : ℂ → ℝ → ℝ → ℂ) : Prop :=
  PhAll fun d a => photonSym₂ (fun a => A.val d a + B.val d a) a =
    photonSym₂ (fun a => g d (a 0) (a 1)) a

/-! ### The values -/

/-- **The values**: for each family the list of the values of its letters, and the six lower
functions, with their own normalization. -/
structure LetterVals where
  /-- The letters of f3a. -/
  a : List LVal
  /-- The letters of f3b, also for f3e. -/
  b : List LVal
  /-- The letters of f3c. -/
  c : List LVal
  /-- The letters of f3d, also for f3f. -/
  d : List LVal
  /-- The letters of f3g. -/
  g : List LVal
  /-- The letters of f3h. -/
  h : List LVal
  /-- The letters of f3i. -/
  i : List LVal
  /-- The letters of f3j. -/
  j : List LVal
  /-- The function `j₁`. -/
  j₁ : ℂ → ℝ → ℂ
  /-- The one-loop form factor `F`. -/
  F : ℂ → ℝ → ℂ
  /-- Its derivative `F′` in the internal mass. -/
  F' : ℂ → ℝ → ℂ
  /-- The function `j₂`. -/
  j₂ : ℂ → ℝ → ℝ → ℂ
  /-- The function `y₂`. -/
  y₂ : ℂ → ℝ → ℝ → ℂ
  /-- The function `a₂`. -/
  a₂ : ℂ → ℝ → ℝ → ℂ

/-! ### One statement for each family -/

/-- Hypothesis for f3a. -/
def FamA (W : LetterVals) : Prop := FamEq (q := 5) SetEF3a.aSharp (SetEF3a.aTerm .one) W.a

/-- Hypothesis for f3b. -/
def FamB (W : LetterVals) : Prop := FamEq (q := 4) SetEF3b.bSharp (SetEF3b.bTerm .one false) W.b

/-- Hypothesis for f3c. -/
def FamC (W : LetterVals) : Prop := FamEq (q := 5) SetEF3c.cSharp SetEF3c.cBare W.c

/-- Hypothesis for f3d. -/
def FamD (W : LetterVals) : Prop := FamEq (q := 5) SetEF3d.dSharp (SetEF3d.dTerm .one) W.d

/-- Hypothesis for f3g. -/
def FamG (W : LetterVals) : Prop := FamEq (q := 4) SetEF3g.fgSharp (SetEF3g.fgTerm .one) W.g

/-- Hypothesis for f3h. -/
def FamH (W : LetterVals) : Prop := FamEq (q := 3) SetEF3h.fhSharp SetEF3h.fhBare W.h

/-- Hypothesis for f3i. -/
def FamI (W : LetterVals) : Prop := FamEq (q := 4) SetEF3i.iSharp (SetEF3i.iTerm .one false) W.i

/-- Hypothesis for f3j. -/
def FamJ (W : LetterVals) : Prop := FamEq (q := 3) SetEF3j.jSharp SetEF3j.jBare W.j

/-! ### One statement for each lower function -/

/-- Hypothesis for `j₁`; the data are `-8 j₁`. -/
def LowJ₁ (W : LetterVals) : Prop := LowEq₁ ⟨1, fun _ => -1 / 8, ThmR.J1.data.dens⟩ W.j₁

/-- Hypothesis for `F`. -/
def LowF (W : LetterVals) : Prop := LowEq₁ ⟨1, 1, ThmR.F1.data.dens⟩ W.F

/-- Hypothesis for `F′`. -/
def LowF' (W : LetterVals) : Prop := LowEq₁ ⟨1, 1, ThmR.F1p.data.dens⟩ W.F'

/-- Hypothesis for `j₂`; the data are `16 j₂`. -/
def LowJ₂ (W : LetterVals) : Prop :=
  LowEq₂ ⟨3, fun _ => 1 / 16, ThmR.J2a.data.dens⟩ ⟨2, fun _ => 1 / 16, ThmR.J2b.data.dens⟩ W.j₂

/-- Hypothesis for `y₂`; the data are `4 y₂`. -/
def LowY₂ (W : LetterVals) : Prop :=
  LowEq₂ ⟨3, fun _ => 1 / 4, ThmR.Y2a.data.dens⟩ ⟨2, fun _ => 1 / 4, ThmR.Y2b.data.dens⟩ W.y₂

/-- Hypothesis for `a₂`; the data are `4 a₂`. -/
def LowA₂ (W : LetterVals) : Prop :=
  LowEq₂ ⟨3, fun _ => 1 / 4, ThmR.A2a.data.dens⟩ ⟨2, fun _ => 1 / 4, ThmR.A2b.data.dens⟩ W.a₂

/-! ### The algebraic statement -/

/-- The letters of the ten families, with the weights of `bareRho`. -/
noncomputable def LetterVals.fam (W : LetterVals) (d : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  lsum W.a d x + lsum W.b d x + lsum W.c d x + 2 * lsum W.d d x + 1 / 2 * lsum W.g d x +
    1 / 6 * lsum W.h d x + 1 / 2 * lsum W.i d x + 1 / 4 * lsum W.j d x

/-- The products `-projP d * (j₁ a₂ + j₂ F - y₂ F′)`. -/
noncomputable def LetterVals.low (W : LetterVals) (d : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  -projP d * (W.j₁ d (x 0) * W.a₂ d (x 1) (x 2) + W.F d (x 0) * W.j₂ d (x 1) (x 2) -
    W.F' d (x 0) * W.y₂ d (x 1) (x 2))

/-- **The algebraic statement**: letters plus products are the counterterm density. No integral is
left; it is an identity between the named functions of one and two photons. -/
def LetterAlg (ct : ℂ → (Fin 3 → ℝ) → ℂ) (W : LetterVals) : Prop :=
  PhAll fun d a => photonSym (fun x => W.fam d x + W.low d x) a = photonSym (ct d) a

/-- **All hypotheses.** `b` and `g` are the terms of f3b and f3g in `crossSum`. -/
structure LetterIds (ct : ℂ → (Fin 3 → ℝ) → ℂ) (b g : ETerm 3) (W : LetterVals) : Prop where
  famA : FamA W
  famB : FamB W
  famC : FamC W
  famD : FamD W
  famG : FamG W
  famH : FamH W
  famI : FamI W
  famJ : FamJ W
  lowJ₁ : LowJ₁ W
  lowF : LowF W
  lowF' : LowF' W
  lowJ₂ : LowJ₂ W
  lowY₂ : LowY₂ W
  lowA₂ : LowA₂ W
  datB : DataEq (q := 4) b 1 SetEF3b.bSharp
  datG : DataEq (q := 4) g (1 / 2) SetEF3g.fgSharp
  datI : DataEq (q := 4) ⟨4, fun _ => 1 / 4, SetEF3i.R.data.dens⟩ (1 / 2) SetEF3i.iSharp
  alg : LetterAlg ct W

/-- **The conclusion** of the deduction. It is the hypothesis `hS` of `crossB_dom_of_sum`. -/
def CrossEq (ct : ℂ → (Fin 3 → ℝ) → ℂ) (b g : ETerm 3) : Prop :=
  PhAll fun d a => crossB ct d a = (crossSum b g).val d a

end QED.ChainProof.SetECrossMaj
