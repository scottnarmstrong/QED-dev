/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerOneCheck
public import QED.FourLoop.SetOneD.ElectronMassTable00113
public import QED.FourLoop.SetOneD.ElectronMassTable00131
public import QED.FourLoop.SetOneD.ElectronMassTable00311
public import QED.FourLoop.SetOneD.ElectronMassTable01013
public import QED.FourLoop.SetOneD.ElectronMassTable01031
public import QED.FourLoop.SetOneD.ElectronMassTable01103
public import QED.FourLoop.SetOneD.ElectronMassTable01130
public import QED.FourLoop.SetOneD.ElectronMassTable01301
public import QED.FourLoop.SetOneD.ElectronMassTable01310
public import QED.FourLoop.SetOneD.ElectronMassTable03011
public import QED.FourLoop.SetOneD.ElectronMassTable03101
public import QED.FourLoop.SetOneD.ElectronMassTable03110

/-!
# The subtraction terms of the 12 tables with one photon and one mass insertion

For each table the inner lines, the word that remains with its lines, and the weights with their
tables. `InnerTerm D S` says that this describes term 1 of the table `S`; it is checked in the
kernel for the 12 tables.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron

/-- Term 1 of the table `S` is described by `D`. -/
def InnerTerm (D : InnerData) (S : Data) : Prop :=
  ∀ (a : ℝ) (α : Fin 5 → ℝ), D.top a α ≠ 0 → total (D.rest α) ≠ 0 → ∀ y : ℝ,
    ((only S 1).dens 4 ![a, α 0, α 1, α 2, α 3, α 4, y]).re =
      8 * iteratedDeriv 2 (expCurve (massRate D.word ![] (D.rest α)) (D.coeff a α)) (y ^ 2)

/-- The lines `j` and `j + 1` become the line `j`. -/
def joinLine (j i : Fin 9) : Fin 9 := if i ≤ j then i else i - 1

/-- Term 1 of the table `00113`. -/
def inner00113 : InnerData where
  word := [.leg, .mass]
  block := [2]
  outer := ![[0], [1, 3], [4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 1)
      (massTable (n := 0) [.leg, .mass, .mass])),
    ([(2, [0, 1])], cutTable 1 (massTable (n := 0) [.leg, .mass]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], some [(1, []),
    (1, [3])], some [(1, [3])], some [(1, [2])], none, some [(1, [0, 1, 3])], some [(1, [0, 1, 2])]]

theorem term00113 : InnerTerm inner00113 M00113.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `00131`. -/
def inner00131 : InnerData where
  word := [.leg, .mass]
  block := [2, 3]
  outer := ![[0], [1], [4]]
  parts := [([(8, [1])], massTable (n := 0) [.leg, .mass])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, some [(1, [4])], some [(1,
    [1])], some [(1, []), (1, [3])], some [(1, [3])]]

theorem term00131 : InnerTerm inner00131 M00131.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `00311`. -/
def inner00311 : InnerData where
  word := [.leg, .mass]
  block := [3]
  outer := ![[0], [1], [2, 4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 2)
      (massTable (n := 0) [.leg, .mass, .mass])),
    ([(2, [0, 1])], cutTable 2 (massTable (n := 0) [.leg, .mass]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], some [(1, []),
    (1, [3])], some [(1, [3])], some [(1, [2])], none, some [(1, [0, 1, 3])], some [(1, [0, 1, 2])]]

theorem term00311 : InnerTerm inner00311 M00311.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01013`. -/
def inner01013 : InnerData where
  word := [.leg, .mass]
  block := [1, 2]
  outer := ![[0], [3], [4]]
  parts := [([(2, [1])], massTable (n := 0) [.leg, .mass])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, none, some [(1, [4])], some
    [(1, [1])], some [(1, []), (1, [3])], some [(1, [3])], some [(1, [2])]]

theorem term01013 : InnerTerm inner01013 M01013.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01031`. -/
def inner01031 : InnerData where
  word := [.leg, .mass]
  block := [4, 0]
  outer := ![[1], [2], [3]]
  parts := [([(2, [1])], massTable (n := 0) [.leg, .mass])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, none, some [(1, [4])], some
    [(1, [1])], some [(1, [2])], some [(1, [3])], some [(1, []), (1, [3])]]

theorem term01031 : InnerTerm inner01031 M01031.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01103`. -/
def inner01103 : InnerData where
  word := [.leg, .mass]
  block := [1]
  outer := ![[0, 2], [3], [4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 0)
      (massTable (n := 0) [.mass, .leg, .mass])),
    ([(2, [0, 1])], cutTable 0 (massTable (n := 0) [.leg, .mass]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], none, some [(1,
    []), (1, [3])], some [(1, [0, 1]), (1, [0, 1, 3])], some [(1, [2])], some [(1, [0, 1, 2])], some
    [(1, [3])]]

theorem term01103 : InnerTerm inner01103 M01103.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01130`. -/
def inner01130 : InnerData where
  word := [.mass, .leg]
  block := [1]
  outer := ![[0, 2], [3], [4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 0)
      (massTable (n := 0) [.mass, .mass, .leg])),
    ([(2, [0, 1])], cutTable 0 (massTable (n := 0) [.mass, .leg]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], none, some [(1,
    []), (1, [3])], some [(1, [0, 1]), (1, [0, 1, 3])], some [(1, [2])], some [(1, [0, 1, 2])], some
    [(1, [3])]]

theorem term01130 : InnerTerm inner01130 M01130.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01301`. -/
def inner01301 : InnerData where
  word := [.mass, .leg]
  block := [4, 0]
  outer := ![[1], [2], [3]]
  parts := [([(2, [1])], massTable (n := 0) [.mass, .leg])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, none, some [(1, [4])], some
    [(1, [1])], some [(1, [2])], some [(1, []), (1, [3])], some [(1, [3])]]

theorem term01301 : InnerTerm inner01301 M01301.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `01310`. -/
def inner01310 : InnerData where
  word := [.mass, .leg]
  block := [1, 2]
  outer := ![[0], [3], [4]]
  parts := [([(8, [1])], massTable (n := 0) [.mass, .leg])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, some [(1, [4])], some [(1,
    [1])], some [(1, []), (1, [3])], none, some [(1, [3])]]

theorem term01310 : InnerTerm inner01310 M01310.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `03011`. -/
def inner03011 : InnerData where
  word := [.mass, .leg]
  block := [3]
  outer := ![[0], [1], [2, 4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 2)
      (massTable (n := 0) [.mass, .leg, .mass])),
    ([(2, [0, 1])], cutTable 2 (massTable (n := 0) [.mass, .leg]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], some [(1, []),
    (1, [3])], some [(1, [2])], some [(1, [3])], none, some [(1, [0, 1, 3])], some [(1, [0, 1, 2])]]

theorem term03011 : InnerTerm inner03011 M03011.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `03101`. -/
def inner03101 : InnerData where
  word := [.mass, .leg]
  block := [2, 3]
  outer := ![[0], [1], [4]]
  parts := [([(2, [1])], massTable (n := 0) [.mass, .leg])]
  atoms := [some [(1, [5])], none, none, none, none, none, none, none, none, some [(1, [4])], some
    [(1, [1])], some [(1, []), (1, [3])], some [(1, [2])], some [(1, [3])]]

theorem term03101 : InnerTerm inner03101 M03101.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

/-- Term 1 of the table `03110`. -/
def inner03110 : InnerData where
  word := [.mass, .leg]
  block := [2]
  outer := ![[0], [1, 3], [4]]
  parts := [([(-4, []), (2, [0, 1])], mapTable (joinLine 1)
      (massTable (n := 0) [.mass, .mass, .leg])),
    ([(2, [0, 1])], cutTable 1 (massTable (n := 0) [.mass, .leg]))]
  atoms := [some [(1, [5])], none, none, none, none, none, none, some [(1, [4])], some [(1, []),
    (1, [3])], some [(1, [2])], none, some [(1, [0, 1]), (1, [0, 1, 3])], some [(1, [0, 1, 2])],
    some [(1, [3])]]

theorem term03110 : InnerTerm inner03110 M03110.data := fun _ _ hT hS y =>
  InnerData.term_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hT hS y

end QED.FourLoop.QuenchedLoop.Electron
end
