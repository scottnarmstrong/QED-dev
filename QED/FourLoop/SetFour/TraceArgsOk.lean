/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgs
public import QED.FourLoop.SetFour.TracePassCheck
import all QED.FourLoop.SetFour.TraceArgs

/-!
# The numbers of the runs are those of the traces

* `passCheck_eq`: the comparison of a pass is `checkRun` for a list of steps;
* `Run0.args_ok`, `Run1.args_ok`, `Run2.args_ok`: the packed scalar products;
* `Run0.lines_ok`, ...: the factors of the lines;
* `Run0.layout`, ...: the numbers for the reading of a label.
-/

public section

open QED.FourLoop.LoopB.Link
open QED.FourLoop.TraceKernel (Read Tabs Vec Dot Steps Col)

namespace QED.FourLoop.TraceModel

/-- **The comparison of a pass** without the intermediate values. -/
theorem passCheck_eq (N e h mk : ℕ) (rd : Read) (basis : ℕ → Vec) (k1 k3 pv : Vec)
    (lineV : ℕ → Vec) (lineD : ℕ → ℕ → Dot) (kx sx : ℕ → ℕ) (l : Steps) (start : Col) (n : ℕ)
    (t : Tabs) : passCheck N e h mk rd basis k1 k3 pv lineV lineD kx sx l start n t =
      TraceKernel.checkRun (2 ^ N - 1) (2 ^ h) (3 ^ e % (2 ^ N - 1)) rd n
        (TraceKernel.run (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
          (TraceKernel.dmM (2 ^ N - 1) h) basis k1 k3 pv mk 0 lineV lineD kx sx l
          (passStart (2 ^ N - 1) (3 ^ e % (2 ^ N - 1)) start)) t := by
  have hN : Nat.sub (Nat.shiftLeft 1 N) 1 = 2 ^ N - 1 := by
    change 1 <<< N - 1 = _
    rw [Nat.shiftLeft_eq, one_mul]
  rw [← hN]
  rfl

/-- The unit of a run. -/
theorem cast_unit (N e : ℕ) :
    ((3 ^ e % (2 ^ N - 1) : ℕ) : ZMod (2 ^ N - 1)) = 3 ^ e := by
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

theorem read_mk {K m a₁ c₁ w₁ a₂ c₂ w₂ A K' m' a₁' c₁' w₁' a₂' c₂' w₂' A' : ℕ} (h1 : K = K')
    (h2 : m = m') (h3 : a₁ = a₁') (h4 : c₁ = c₁') (h5 : w₁ = w₁') (h6 : a₂ = a₂') (h7 : c₂ = c₂')
    (h8 : w₂ = w₂') (h9 : A = A') :
    Read.mk K m a₁ c₁ w₁ a₂ c₂ w₂ A = Read.mk K' m' a₁' c₁' w₁' a₂' c₂' w₂' A' := by
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### The arrangement `0` -/

theorem Run0.stepsV_eq : Run0.stepsV = TraceModel.stepsV 0 := rfl

theorem Run0.stepsS_eq : Run0.stepsS = TraceModel.stepsS 0 := rfl

/-- **The packed scalar products of the run are those of the momenta.** -/
theorem Run0.args_ok : argsOk (2 ^ 12529 - 1) (colKey 0) (colWidth 0 58) (gramC 0) 0
    Run0.basis Run0.k1 Run0.k3 Run0.pv Run0.lineV Run0.lineD = true := by
  decide +kernel

/-- The factors of the lines. -/
theorem Run0.lines_ok : ∀ i < 6, Run0.kx i = colKey 0 (varT 0 i).castSucc ∧
    Run0.sx i = colWidth 0 58 (varT 0 i).castSucc := by
  decide +kernel

/-- **The numbers for the reading of a label.** -/
theorem Run0.layout : Layout 0 58 12529 Run0.rd Run0.lo Run0.up where
  read := read_mk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  up_le := by decide +kernel
  lo_one := by decide +kernel
  lo_two := by decide +kernel
  odd := by decide +kernel
  lt := by decide +kernel

/-! ### The arrangement `1` -/

theorem Run1.stepsV_eq : Run1.stepsV = TraceModel.stepsV 1 := rfl

theorem Run1.stepsS_eq : Run1.stepsS = TraceModel.stepsS 1 := rfl

/-- **The packed scalar products of the run are those of the momenta.** -/
theorem Run1.args_ok : argsOk (2 ^ 12529 - 1) (colKey 1) (colWidth 1 58) (gramC 1) 1
    Run1.basis Run1.k1 Run1.k3 Run1.pv Run1.lineV Run1.lineD = true := by
  decide +kernel

/-- The factors of the lines. -/
theorem Run1.lines_ok : ∀ i < 6, Run1.kx i = colKey 1 (varT 1 i).castSucc ∧
    Run1.sx i = colWidth 1 58 (varT 1 i).castSucc := by
  decide +kernel

/-- **The numbers for the reading of a label.** -/
theorem Run1.layout : Layout 1 58 12529 Run1.rd Run1.lo Run1.up where
  read := read_mk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  up_le := by decide +kernel
  lo_one := by decide +kernel
  lo_two := by decide +kernel
  odd := by decide +kernel
  lt := by decide +kernel

/-! ### The arrangement `2` -/

theorem Run2.stepsV_eq : Run2.stepsV = TraceModel.stepsV 2 := rfl

theorem Run2.stepsS_eq : Run2.stepsS = TraceModel.stepsS 2 := rfl

/-- **The packed scalar products of the run are those of the momenta.** -/
theorem Run2.args_ok : argsOk (2 ^ 12529 - 1) (colKey 2) (colWidth 2 58) (gramC 2) 2
    Run2.basis Run2.k1 Run2.k3 Run2.pv Run2.lineV Run2.lineD = true := by
  decide +kernel

/-- The factors of the lines. -/
theorem Run2.lines_ok : ∀ i < 6, Run2.kx i = colKey 2 (varT 2 i).castSucc ∧
    Run2.sx i = colWidth 2 58 (varT 2 i).castSucc := by
  decide +kernel

/-- **The numbers for the reading of a label.** -/
theorem Run2.layout : Layout 2 58 12529 Run2.rd Run2.lo Run2.up where
  read := read_mk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  up_le := by decide +kernel
  lo_one := by decide +kernel
  lo_two := by decide +kernel
  odd := by decide +kernel
  lt := by decide +kernel

end QED.FourLoop.TraceModel

end
