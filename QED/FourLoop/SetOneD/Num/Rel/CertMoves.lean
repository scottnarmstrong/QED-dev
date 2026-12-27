/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.Rel.CertMoves_2

/-!
# Relations of the sectors

The changes of the momenta which give the relations by integration by parts (`cm`), the changes of
routing (`cr`), the vanishing labels (`cz`), each with its finite check, and the scaling of the
external momentum (`sl`).
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def cz140 : prob.Zer := ⟨⟨14, 0, [1, 2, 3], [4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0], [0, 0,
  0, -1], [0, -1, 0, 0]]⟩, by decide +kernel⟩

def cz145 : prob.Zer := ⟨⟨14, 0, [2, 3], [1, 4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0], [0, 0,
  -1], [0, -1, 0]]⟩, by decide +kernel⟩

def cz148 : prob.Zer := ⟨⟨14, 0, [1, 2, 3], [4, 5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0], [0, 0,
  0, -1], [0, -1, 0, 0]]⟩, by decide +kernel⟩

def cz181 : prob.Zer := ⟨⟨17, 2, [0, 1, 4], [2, 3, 5, 6, 7, 8], [0, 1, 0], -1, [[0, -1, 0, 0],
  [-1, 0, 0, 0], [0, 0, -1, 0]]⟩, by decide +kernel⟩

def cz185 : prob.Zer := ⟨⟨17, 0, [3, 4], [1, 2, 5, 6, 7, 8], [1, 1, 1], 1, [[1, 0, 0], [1, -1, 0],
  [1, 0, -1]]⟩, by decide +kernel⟩

def cz205 : prob.Zer := ⟨⟨20, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0,
  1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def cz211 : prob.Zer := ⟨⟨21, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0,
  1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def cz231 : prob.Zer := ⟨⟨22, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0,
  1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def cz233 : prob.Zer := ⟨⟨22, 0, [1, 2, 3, 5], [4, 6, 7, 8], [0, 1, 0], -1, [[0, -1, 0, 0, 0],
  [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩

def cz250 : prob.Zer := ⟨⟨23, 1, [0, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0,
  1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩

def cz252 : prob.Zer := ⟨⟨23, 0, [1, 2, 3, 5], [4, 6, 7, 8], [0, 1, 0], -1, [[0, -1, 0, 0, 0],
  [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩

def cz272 : prob.Zer := ⟨⟨24, 0, [2, 3, 4, 5], [1, 6, 7, 8], [1, 1, 0], 1, [[1, 1, 0, 1, 0], [1,
  0, 0, 0, 0], [0, 1, 0, 0, 0]]⟩, by decide +kernel⟩

def cz273 : prob.Zer := ⟨⟨24, 1, [2, 3, 4, 5], [0, 6, 7, 8], [1, 1, 0], 1, [[1, 0, 0, 0, 0], [1,
  -1, 0, -1, 0], [0, 1, 0, 0, 0]]⟩, by decide +kernel⟩

def cz299 : prob.Zer := ⟨⟨28, 0, [1, 2, 3, 4], [5, 6, 7, 8], [1, 0, 0], -1, [[-1, 0, 0, 0, 0], [0,
  0, 0, -1, 0], [0, -1, 0, 0, 0]]⟩, by decide +kernel⟩

def cz378 : prob.Zer := ⟨⟨34, 1, [0, 2, 3, 4, 5], [6, 7, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩, by decide +kernel⟩

end QED.FourLoop.QuenchedLoop.Num.Rel
