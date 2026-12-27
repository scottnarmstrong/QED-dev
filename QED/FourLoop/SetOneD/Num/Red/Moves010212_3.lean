/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.Sectors

/-!
# Relations of the sectors, part 3

The changes of the momenta which give the relations by integration by parts (`m`), the changes of
routing (`r`) and the vanishing labels (`z`) of the reduction of the word 010212, each with its
finite check.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Num.Rel


namespace QED.FourLoop.QuenchedLoop.Num.Moves010212

def z143 : prob.Zer := ⟨⟨14, 0, [1, 3], [2, 4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0], [0, 0,
  -1], [0, -1, 0]]⟩, by decide +kernel⟩

def z145 : prob.Zer := ⟨⟨14, 0, [2, 3], [1, 4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0], [0, 0,
  -1], [0, -1, 0]]⟩, by decide +kernel⟩

def z147 : prob.Zer := ⟨⟨14, 0, [3, 4], [1, 2, 5, 6, 7, 8], [1, 0, 1], -1, [[-1, 0, 0], [0, -1,
  0], [-1, 0, 1]]⟩, by decide +kernel⟩

def z148 : prob.Zer := ⟨⟨14, 0, [1, 2, 3], [4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0], [0, 0,
  0, -1], [0, -1, 0, 0]]⟩, by decide +kernel⟩

def z205 : prob.Zer := ⟨⟨20, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z211 : prob.Zer := ⟨⟨21, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z250 : prob.Zer := ⟨⟨23, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z252 : prob.Zer := ⟨⟨23, 0, [1, 2, 3, 5], [4, 6, 7, 8], [0, 1, 0], -1, [[0, -1, 0, 0, 0], [-1,
  0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩

def z274 : prob.Zer := ⟨⟨25, 1, [0, 2, 3], [4, 5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0], [0, 1, 0,
  0], [0, 0, 1, 0]]⟩, by decide +kernel⟩

def z299 : prob.Zer := ⟨⟨28, 0, [1, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0, 0], [0,
  0, 0, -1, 0], [0, -1, 0, 0, 0]]⟩, by decide +kernel⟩

def z378 : prob.Zer := ⟨⟨34, 1, [0, 2, 3, 4, 5], [6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0, 0], [0,
  1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩, by decide +kernel⟩

def z422 : prob.Zer := ⟨⟨36, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z614 : prob.Zer := ⟨⟨42, 1, [0, 2, 3, 4, 5], [6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0, 0], [0,
  1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩, by decide +kernel⟩

def z620 : prob.Zer := ⟨⟨42, 1, [0, 2, 3, 5], [4, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z626 : prob.Zer := ⟨⟨42, 0, [1, 2, 3, 7], [4, 5, 6, 8], [0, 1, 0], -1, [[0, -1, 0, 0, 0], [-1,
  0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩

def z627 : prob.Zer := ⟨⟨42, 1, [0, 2, 4, 5], [3, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z638 : prob.Zer := ⟨⟨42, 1, [0, 3, 4, 5], [2, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1,
  0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def z649 : prob.Zer := ⟨⟨42, 0, [1, 4, 5, 6], [2, 3, 7, 8], [0, 1, 1], 1, [[0, 1, 0, 0, 0], [1, 0,
  0, 0, 0], [1, 0, -1, 0, 0]]⟩, by decide +kernel⟩

def z673 : prob.Zer := ⟨⟨42, 1, [2, 3, 4, 5], [0, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0, 0], [0,
  -1, 0, -1, 0], [0, -1, 0, 0, 0]]⟩, by decide +kernel⟩

end QED.FourLoop.QuenchedLoop.Num.Moves010212
