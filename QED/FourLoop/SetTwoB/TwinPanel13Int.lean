/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel13
public import QED.FourLoop.SetTwoB.TwinPanel13Read1
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualFormFast

/-!
# The system in `u`: the integral over `[31/32, 63/64]`

The finite tests of the primitive of the integrand. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel13

open Value

namespace Read

theorem side_test : (Nat.ble 1 2048 && Nat.ble 1 1000 &&
    Nat.ble 1 0x504828ed18c9ffb37b906ee8286fd3f4c5a7f7f48301439be18dfa85f3e47c4798000000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x4000000000000000000000000000000 &&
    decide ((0 : ℤ) < 1) &&
    Nat.beq (Nat.add 372 372) (Nat.add 372 372)) = true := by decide +kernel

theorem integral_test : bilinear 235 401 401 347 1056 0 318 573 372
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast 235 0x4000000000000000000000000000000
    2000 16 2048 418 (2 ^ 47) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll 235 0x4000000000000000000000000000000
    (1984 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 2048 den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm 482 475 54 2 1984 1 2048
    0x504828ed18c9ffb37b906ee8286fd3f4c5a7f7f48301439be18dfa85f3e47c4798000000000
    2911609293978725829990125306493207432579322239
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll 54 2 1984 1 2048
    0x504828ed18c9ffb37b906ee8286fd3f4c5a7f7f48301439be18dfa85f3e47c4798000000000
    2911609293978725829990125306493207432579322239
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll 401 372 20 54 sol size = true := by decide +kernel

theorem bound_two_test : sizeAll 401 372 20 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

attribute [local irreducible] scale in
/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ 12 * (e + (151853823491417 : ℕ) / scale *
      (2 * (1 : ℤ) * (16 : ℕ) / (2048 : ℕ))) ≤ E) (hE' : E * 2 ^ 20 ≤ 1)
    (hε : (E * ((2911609293978725829990125306493207432579322239 : ℕ) /
      (1000 : ℕ) / 2 ^ 20) + (318 : ℕ) * 2 ^ 573 / 2 ^ (372 + 372) /
        ((1 : ℤ) * (16 : ℕ) / (2048 : ℕ) * ((2048 : ℕ) *
          (0x504828ed18c9ffb37b906ee8286fd3f4c5a7f7f48301439be18dfa85f3e47c4798000000000 : ℕ) /
          (0x4000000000000000000000000000000 : ℕ)))) *
      ((1 : ℤ) * (16 : ℕ) / (2048 : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place 1984 1 16 2048 Xu) (place 1984 1 16 2048 Xv)
      (fun i => valueAt 401 372 (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt 401 372 (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt 347 372 Read.prim Xv - valueAt 347 372 Read.prim Xu) ε :=
  panel_passage (c := 12) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε

end QED.ChainPilot.Twin.Space.Path.Panel13

end
