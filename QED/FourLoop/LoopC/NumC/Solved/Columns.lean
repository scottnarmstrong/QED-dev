/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Base
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion2
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion5
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion7
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion8
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion9
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion10

/-!
# The columns of the tables of certificates
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

solved_columns A1 T Solution.portion1

solved_columns A2 T Solution.portion2

solved_columns A3 T Solution.portion3

solved_columns A4 T Solution.portion4

solved_columns A5 T Solution.portion5

solved_columns A6 T Solution.portion6

solved_columns A7 T Solution.portion7

solved_columns A8 T Solution.portion8

solved_columns A9 T Solution.portion9

solved_columns A10 T Solution.portion10

end QED.FourLoop.LoopC.NumC.Solved
