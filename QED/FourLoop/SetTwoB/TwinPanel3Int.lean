/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel3
public import QED.FourLoop.SetTwoB.TwinPanel3Read1
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualFormFast

/-!
# The system in `u`: the integral over `[1/128, 1/64]`

The finite tests of the primitive of the integrand. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel3

open Value

namespace Read

theorem side_test : (Nat.ble 1 4096 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0x364a33b343fcd8c0e0945d2839f9b4d53282fab542d7f84411e903aa5aa3c699bad14d1580000000000]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x4000000000000000000000000000000 &&
    decide ((0 : ℤ) < 1) &&
    Nat.beq (Nat.add 372 372) (Nat.add 372 372)) = true := by decide +kernel

theorem integral_test : bilinear 252 383 383 366 1038 0 494 603 372
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast 252 0x4000000000000000000000000000000
    48 16 4096 420 (2 ^ 47) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll 252 0x4000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 4096 den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm 512 505 54 2 32 1 4096
    (join 352 [
    0x364a33b343fcd8c0e0945d2839f9b4d53282fab542d7f84411e903aa5aa3c699bad14d1580000000000])
    791442295698626774878806873505716060223209
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll 54 2 32 1 4096
    (join 352 [
    0x364a33b343fcd8c0e0945d2839f9b4d53282fab542d7f84411e903aa5aa3c699bad14d1580000000000])
    791442295698626774878806873505716060223209
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll 383 372 20 54 sol size = true := by decide +kernel

theorem bound_two_test : sizeAll 383 372 20 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ 7 * (e + (575763614804 : ℕ) / scale *
      (2 * (1 : ℤ) * (16 : ℕ) / (4096 : ℕ))) ≤ E) (hE' : E * 2 ^ 20 ≤ 1)
    (hε : (E * ((791442295698626774878806873505716060223209 : ℕ) /
      (1000 : ℕ) / 2 ^ 20) + (494 : ℕ) * 2 ^ 603 / 2 ^ (372 + 372) /
        ((1 : ℤ) * (16 : ℕ) / (4096 : ℕ) * ((4096 : ℕ) *
          ((join 352 [
    0x364a33b343fcd8c0e0945d2839f9b4d53282fab542d7f84411e903aa5aa3c699bad14d1580000000000]) : ℕ) /
          (0x4000000000000000000000000000000 : ℕ)))) *
      ((1 : ℤ) * (16 : ℕ) / (4096 : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place 32 1 16 4096 Xu) (place 32 1 16 4096 Xv)
      (fun i => valueAt 383 372 (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt 383 372 (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt 366 372 Read.prim Xv - valueAt 366 372 Read.prim Xu) ε :=
  panel_passage (c := 7) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε

end QED.ChainPilot.Twin.Space.Path.Panel3

end
