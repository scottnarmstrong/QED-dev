/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel4
public import QED.FourLoop.SetTwoB.TwinPanel4Read1
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualFormFast

/-!
# The system in `u`: the integral over `[1/64, 1/32]`

The finite tests of the primitive of the integrand. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel4

open Value

namespace Read

theorem side_test : (Nat.ble 1 2048 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0x3a29a253f97796fd7931dc30e60e4b7077cb5e91f400dfb1d30f87a162da8c6319a4000000000]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x4000000000000000000000000000000 &&
    decide ((0 : ℤ) < 1) &&
    Nat.beq (Nat.add 372 372) (Nat.add 372 372)) = true := by decide +kernel

theorem integral_test : bilinear 223 382 382 366 1007 0 494 577 372
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast 223 0x4000000000000000000000000000000
    48 16 2048 390 (2 ^ 47) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll 223 0x4000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 2048 den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm 478 471 54 2 32 1 2048
    (join 352 [
    0x3a29a253f97796fd7931dc30e60e4b7077cb5e91f400dfb1d30f87a162da8c6319a4000000000])
    6344415003493312320358482641987459662032
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll 54 2 32 1 2048
    (join 352 [
    0x3a29a253f97796fd7931dc30e60e4b7077cb5e91f400dfb1d30f87a162da8c6319a4000000000])
    6344415003493312320358482641987459662032
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll 382 372 20 54 sol size = true := by decide +kernel

theorem bound_two_test : sizeAll 382 372 20 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ 7 * (e + (248395220170 : ℕ) / scale *
      (2 * (1 : ℤ) * (16 : ℕ) / (2048 : ℕ))) ≤ E) (hE' : E * 2 ^ 20 ≤ 1)
    (hε : (E * ((6344415003493312320358482641987459662032 : ℕ) /
      (1000 : ℕ) / 2 ^ 20) + (494 : ℕ) * 2 ^ 577 / 2 ^ (372 + 372) /
        ((1 : ℤ) * (16 : ℕ) / (2048 : ℕ) * ((2048 : ℕ) *
          ((join 352 [
    0x3a29a253f97796fd7931dc30e60e4b7077cb5e91f400dfb1d30f87a162da8c6319a4000000000]) : ℕ) /
          (0x4000000000000000000000000000000 : ℕ)))) *
      ((1 : ℤ) * (16 : ℕ) / (2048 : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place 32 1 16 2048 Xu) (place 32 1 16 2048 Xv)
      (fun i => valueAt 382 372 (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt 382 372 (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt 366 372 Read.prim Xv - valueAt 366 372 Read.prim Xu) ε :=
  panel_passage (c := 7) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε

end QED.ChainPilot.Twin.Space.Path.Panel4

end
