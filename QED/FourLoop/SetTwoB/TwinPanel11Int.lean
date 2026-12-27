/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel11
public import QED.FourLoop.SetTwoB.TwinPanel11Read1
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualFormFast

/-!
# The system in `u`: the integral over `[7/8, 15/16]`

The finite tests of the primitive of the integrand. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel11

open Value

namespace Read

theorem side_test : (Nat.ble 1 512 && Nat.ble 1 1000 &&
    Nat.ble 1 0xbb8da3ed10f88972376808f9c3312c70eb39848f3866c4ef51e6c7ff00000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x4000000000000000000000000000000 &&
    decide ((0 : ℤ) < 1) &&
    Nat.beq (Nat.add 372 372) (Nat.add 372 372)) = true := by decide +kernel

theorem integral_test : bilinear 176 390 390 354 975 0 341 528 372
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast 176 0x4000000000000000000000000000000
    464 16 512 355 (2 ^ 47) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll 176 0x4000000000000000000000000000000
    (448 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 512 den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm 412 405 54 2 448 1 512
    0xbb8da3ed10f88972376808f9c3312c70eb39848f3866c4ef51e6c7ff00000000
    10538731384222377349163350469282768558131
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll 54 2 448 1 512
    0xbb8da3ed10f88972376808f9c3312c70eb39848f3866c4ef51e6c7ff00000000
    10538731384222377349163350469282768558131
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll 390 372 20 54 sol size = true := by decide +kernel

theorem bound_two_test : sizeAll 390 372 20 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

attribute [local irreducible] scale in
/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ 11 * (e + (16285855866436 : ℕ) / scale *
      (2 * (1 : ℤ) * (16 : ℕ) / (512 : ℕ))) ≤ E) (hE' : E * 2 ^ 20 ≤ 1)
    (hε : (E * ((10538731384222377349163350469282768558131 : ℕ) /
      (1000 : ℕ) / 2 ^ 20) + (341 : ℕ) * 2 ^ 528 / 2 ^ (372 + 372) /
        ((1 : ℤ) * (16 : ℕ) / (512 : ℕ) * ((512 : ℕ) *
          (0xbb8da3ed10f88972376808f9c3312c70eb39848f3866c4ef51e6c7ff00000000 : ℕ) /
          (0x4000000000000000000000000000000 : ℕ)))) *
      ((1 : ℤ) * (16 : ℕ) / (512 : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place 448 1 16 512 Xu) (place 448 1 16 512 Xv)
      (fun i => valueAt 390 372 (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt 390 372 (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt 354 372 Read.prim Xv - valueAt 354 372 Read.prim Xu) ε :=
  panel_passage (c := 11) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε

end QED.ChainPilot.Twin.Space.Path.Panel11

end
