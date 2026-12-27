/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTactics
public import QED.FourLoop.SetOneD.Num.InnerWeight
public import QED.FourLoop.SetOneD.Num.Statement
public import QED.FourLoop.SetOneD.Num.TableWords
import Mathlib.Tactic.FinCases

/-!
# The tables with one photon and one mass insertion as loops in the dimension `d`

A table with one photon has five electron lines. With a second photon and a sixth line, on which
nothing depends, it is a table with two photons and six lines (`lift`), so that the check of
`QED.FourLoop.SetOneD.Num.InnerCheck` applies.

* `oneForm_of`: from the form of a term of `lift S` to the form of the term of `S`;
* `one00113`, ..., `one03110`: the two terms of the twelve tables. Term 0 is the loop of the word.
  Term 1 is the weight of the inner loop times a loop without photon.
-/

@[expose] public section

open QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (only nine allParams)

/-! ### Weights -/

/-- The weight one. -/
macro "fits_one" c:ident d:ident : tactic => `(tactic| simp [$c:ident, $d:ident, Sparse.val_cons])

/-- The weight of an inner loop around a mass insertion. -/
macro "fits_inside" u:term:max p:ident y:ident e:ident
    hp:ident c:ident d:ident : tactic => `(tactic|
  (lines_pos $hp
   have hD : Sparse.val (pointD $p $y $e)
       (QED.FourLoop.QuenchedLoop.Electron.TermData.inn $d) = $u := by
     vals $c $d
     ring
   have h0 : $u ≠ 0 := by positivity
   rw [hD]
   simp only [insideWeight]
   generalize $u ^ (-$e / 2 : ℝ) = E
   vals $c $d
   field_simp
   ring))

/-! ### A second photon and a sixth line -/

/-- The exponents of a monomial in the variables of the tables with two photons. -/
def liftM (m : List ℕ) : List ℕ := [m.getD 0 0, 0, m.getD 1 0, m.getD 2 0, m.getD 3 0, m.getD 4 0,
  m.getD 5 0, 0, m.getD 6 0]

/-- A polynomial in the variables of the tables with two photons. -/
def liftP (p : Poly) : Poly := p.map fun m => (liftM m.1, m.2)

/-- **The table with one photon as a table with two photons**, on the second of which nothing
depends. -/
def lift (S : Data) : Data where
  P := S.P.map liftP
  atoms := S.atoms.map fun a => (liftP a.1, a.2)
  nu := [1, 1, 1, 1, 1, 1, 1, 1, 1]
  terms := S.terms

/-- The polynomials of the table are written with all seven variables. -/
def sevenOK (S : Data) : Bool := decide (S.nu = [1, 1, 1, 1, 1, 1, 1]) &&
  (S.P.all fun p => p.all fun m => decide (m.1.length = 7)) &&
  (S.atoms.all fun a => a.1.all fun m => decide (m.1.length = 7))

noncomputable section

/-- The parameters with a second photon and a sixth line. -/
def liftPoint (β : Fin 6 → ℝ) : (ℝ × ℝ) × (Fin 6 → ℝ) :=
  ((β 0, 1), ![β 1, β 2, β 3, β 4, β 5, 1])

theorem liftPoint_mem {β : Fin 6 → ℝ} (h : β ∈ posT 6) : liftPoint β ∈ allParams 6 := by
  have h' : ∀ i, 0 < β i := h
  refine ⟨⟨h' 0, one_pos⟩, fun i => ?_⟩
  fin_cases i <;> first | exact h' _ | exact one_pos

theorem evM_lift (β : Fin 6 → ℝ) (y : ℝ) {m : List ℕ} (h : m.length = 7) :
    evM (liftM m) (ThmR.ext (nine (liftPoint β) y)) = evM m
      (ThmR.ext (Electron.Fan.point β y)) := by
  obtain ⟨a, b, c, d, e, f, g, rfl⟩ : ∃ a b c d e f g, m = [a, b, c, d, e, f, g] := by
    match m, h with
    | [a, b, c, d, e, f, g], _ => exact ⟨a, b, c, d, e, f, g, rfl⟩
  have k0 : Electron.Fan.point β y 0 = β 0 := rfl
  have k1 : Electron.Fan.point β y 1 = β 1 := rfl
  have k2 : Electron.Fan.point β y 2 = β 2 := rfl
  have k3 : Electron.Fan.point β y 3 = β 3 := rfl
  have k4 : Electron.Fan.point β y 4 = β 4 := rfl
  have k5 : Electron.Fan.point β y 5 = β 5 := rfl
  have k6 : Electron.Fan.point β y 6 = y := rfl
  simp [liftM, evM, ThmR.ext, nine, liftPoint, k0, k1, k2, k3, k4, k5, k6]

theorem ev_lift (β : Fin 6 → ℝ) (y : ℝ) {p : Poly} (h : ∀ m ∈ p, m.1.length = 7) :
    ev (liftP p) (ThmR.ext (nine (liftPoint β) y)) = ev p (ThmR.ext (Electron.Fan.point β y)) := by
  rw [ev, ev, liftP, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact congrArg _ (evM_lift β y (h m hm))

theorem dens_lift {S : Data} (h : sevenOK S = true) (k : ℕ) (d : ℂ) (β : Fin 6 → ℝ) (y : ℝ) :
    (only (lift S) k).dens d (nine (liftPoint β) y) =
      (only S k).dens d (Electron.Fan.point β y) := by
  simp only [sevenOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hP (i : ℕ) : ev ((lift S).p i) (ThmR.ext (nine (liftPoint β) y)) =
      ev (S.p i) (ThmR.ext (Electron.Fan.point β y)) := by
    have e : (lift S).p i = liftP (S.p i) := by
      simp only [Data.p, lift, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases S.P[i]? <;> rfl
    rw [e]
    refine ev_lift β y fun m hm => ?_
    rw [Data.p, List.getD_eq_getElem?_getD] at hm
    cases hi : S.P[i]? with
    | none => rw [hi] at hm; simp at hm
    | some q => rw [hi] at hm; exact h2 q (List.mem_of_getElem? hi) m hm
  have hA (i : ℕ) : ev ((lift S).at i).1 (ThmR.ext (nine (liftPoint β) y)) =
      ev (S.at i).1 (ThmR.ext (Electron.Fan.point β y)) ∧ ((lift S).at i).2 = (S.at i).2 := by
    have e : (lift S).at i = (liftP (S.at i).1, (S.at i).2) := by
      simp only [Data.at, lift, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases S.atoms[i]? <;> rfl
    rw [e]
    refine ⟨ev_lift β y fun m hm => ?_, rfl⟩
    rw [Data.at, List.getD_eq_getElem?_getD] at hm
    cases hi : S.atoms[i]? with
    | none => rw [hi] at hm; simp at hm
    | some q => rw [hi] at hm; exact h3 q (List.mem_of_getElem? hi) m hm
  have e1 : (only (lift S) k).dens d (nine (liftPoint β) y) =
      (∏ i : Fin 9, (nine (liftPoint β) y i : ℂ) ^ ((lift S).nu.getD i 0 - 1)) *
        ([S.tm k].map fun T => (lift S).tval T d (ThmR.ext (nine (liftPoint β) y))).sum := rfl
  have e2 : (only S k).dens d (Electron.Fan.point β y) =
      (∏ i : Fin 7, (Electron.Fan.point β y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
        ([S.tm k].map fun T => S.tval T d (ThmR.ext (Electron.Fan.point β y))).sum := rfl
  have p1 : ∏ i : Fin 9, (nine (liftPoint β) y i : ℂ) ^ ((lift S).nu.getD i 0 - 1) = 1 :=
    Finset.prod_eq_one fun i _ => by fin_cases i <;> simp [lift]
  have p2 : ∏ i : Fin 7, (Electron.Fan.point β y i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
    rw [h1]
    exact Finset.prod_eq_one fun i _ => by fin_cases i <;> simp
  rw [e1, e2, p1, p2, one_mul, one_mul]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [Data.tval, Data.evA, hP, (hA _).1, (hA _).2]

/-- **A term of a table with one photon** has the form of the term of the lifted table. -/
theorem oneForm_of {d : ℝ} {S : Data} {k : ℕ} {T : Term} (hS : sevenOK S = true)
    (h : TermForm d (lift S) k T) {β : Fin 6 → ℝ} (hβ : β ∈ posT 6) {y : ℝ} (hy : 0 < y) :
    ((only S k).dens d (Electron.Fan.point β y)).re =
      T.sum (fun W => W.second d (y ^ 2)) (liftPoint β) := by
  rw [← h _ (liftPoint_mem hβ) y hy, dens_lift hS]

/-! ### The terms -/

section Terms

local notation "a'" => Letter.light 0
local notation "e" => Letter.leg
local notation "x" => Letter.mass

variable (d : ℝ)

/-- The two terms of the table `00113`. -/
def one00113 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [e, a', a', x] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 2), wordLoop [e, x, x] ![] ![α 0, α 1, α 3, α 4]),
    (waveWeight d a (α 2), cutLoop 1 (wordLoop [e, x] ![] ![α 0, α 1 + α 3, α 4]))]⟩]

/-- The two terms of the table `00131`. -/
def one00131 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [e, a', x, a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (insideWeight d a (α 2 + α 3), wordLoop [e, x] ![] ![α 0, α 1, α 4])]⟩]

/-- The two terms of the table `00311`. -/
def one00311 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [e, x, a', a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 3), wordLoop [e, x, x] ![] ![α 0, α 1, α 2, α 4]),
    (waveWeight d a (α 3), cutLoop 2 (wordLoop [e, x] ![] ![α 0, α 1, α 2 + α 4]))]⟩]

/-- The two terms of the table `01013`. -/
def one01013 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', e, a', x] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (vertexWeight d a (α 1 + α 2), wordLoop [e, x] ![] ![α 0, α 3, α 4])]⟩]

/-- The two terms of the table `01031`. -/
def one01031 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', e, x, a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (vertexWeight d a (α 4 + α 0), wordLoop [e, x] ![] ![α 1, α 2, α 3])]⟩]

/-- The two terms of the table `01103`. -/
def one01103 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', a', e, x] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 1), wordLoop [x, e, x] ![] ![α 0, α 2, α 3, α 4]),
    (waveWeight d a (α 1), cutLoop 0 (wordLoop [e, x] ![] ![α 0 + α 2, α 3, α 4]))]⟩]

/-- The two terms of the table `01130`. -/
def one01130 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', a', x, e] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 1), wordLoop [x, x, e] ![] ![α 0, α 2, α 3, α 4]),
    (waveWeight d a (α 1), cutLoop 0 (wordLoop [x, e] ![] ![α 0 + α 2, α 3, α 4]))]⟩]

/-- The two terms of the table `01301`. -/
def one01301 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', x, e, a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (vertexWeight d a (α 4 + α 0), wordLoop [x, e] ![] ![α 1, α 2, α 3])]⟩]

/-- The two terms of the table `01310`. -/
def one01310 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [a', x, a', e] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (insideWeight d a (α 1 + α 2), wordLoop [x, e] ![] ![α 0, α 3, α 4])]⟩]

/-- The two terms of the table `03011`. -/
def one03011 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [x, e, a', a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 3), wordLoop [x, e, x] ![] ![α 0, α 1, α 2, α 4]),
    (waveWeight d a (α 3), cutLoop 2 (wordLoop [x, e] ![] ![α 0, α 1, α 2 + α 4]))]⟩]

/-- The two terms of the table `03101`. -/
def one03101 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [x, a', e, a'] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (vertexWeight d a (α 2 + α 3), wordLoop [x, e] ![] ![α 0, α 1, α 4])]⟩]

/-- The two terms of the table `03110`. -/
def one03110 : List Term := [
  ⟨fun _ _ => 0, fun a _ α => [
    (1, wordLoop [x, a', a', e] ![a] ![α 0, α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a _ => a, fun a _ α => [
    (markWeight d a (α 2), wordLoop [x, x, e] ![] ![α 0, α 1, α 3, α 4]),
    (waveWeight d a (α 2), cutLoop 1 (wordLoop [x, e] ![] ![α 0, α 1 + α 3, α 4]))]⟩]

end Terms

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
