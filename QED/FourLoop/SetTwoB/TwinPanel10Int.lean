/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel10
public import QED.FourLoop.SetTwoB.TwinPanel10Read1
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualFormFast

/-!
# The system in `u`: the integral over `[3/4, 7/8]`

The finite tests of the primitive of the integrand. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel10

open Value

namespace Read

theorem side_test : (Nat.ble 1 256 && Nat.ble 1 1000 &&
    Nat.ble 1 0x2cc95fa07966dacbc86734647a4dc9fe1bb5795ca56aacb4a5300000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x4000000000000000000000000000000 &&
    decide ((0 : ℤ) < 1) &&
    Nat.beq (Nat.add 372 372) (Nat.add 372 372)) = true := by decide +kernel

theorem integral_test : bilinear 145 384 384 358 932 0 365 504 372
    den prim read sol (sol.take 2) = true := by decide +kernel

theorem match_fast : matchFast 145 0x4000000000000000000000000000000
    208 16 256 323 (2 ^ 47) den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem match_test : matchAll 145 0x4000000000000000000000000000000
    (192 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 256 den
    (read.map fun l => ⟨0, nil, l⟩)
    (readDen ++ List.replicate 0 0) readNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem form_fast : quickForm 377 370 54 2 192 1 256
    0x2cc95fa07966dacbc86734647a4dc9fe1bb5795ca56aacb4a5300000000
    11802331227288022794958534224938007144
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true := by decide +kernel

theorem form_test : formAll 54 2 192 1 256
    0x2cc95fa07966dacbc86734647a4dc9fe1bb5795ca56aacb4a5300000000
    11802331227288022794958534224938007144
    1000 16 size wt
    (size.take 2) (wt.take 2) (readDen ++ List.replicate 0 0) readNum = true :=
  formAll_of_quick form_fast

theorem bound_test : sizeAll 384 372 20 54 sol size = true := by decide +kernel

theorem bound_two_test : sizeAll 384 372 20 2 (sol.take 2) (size.take 2) = true := by
  decide +kernel

end Read

attribute [local irreducible] scale in
/-- **The passage inside the panel**, from the point `X = Xu` to the point `X = Xv`. -/
theorem passage {Xu Xv e E ε : ℚ} (hu : |Xu| ≤ 1) (hv : |Xv| ≤ 1) (he : 0 ≤ e)
    (hE : 3 ^ 11 * (e + (3196861800321 : ℕ) / scale *
      (2 * (1 : ℤ) * (16 : ℕ) / (256 : ℕ))) ≤ E) (hE' : E * 2 ^ 20 ≤ 1)
    (hε : (E * ((11802331227288022794958534224938007144 : ℕ) /
      (1000 : ℕ) / 2 ^ 20) + (365 : ℕ) * 2 ^ 504 / 2 ^ (372 + 372) /
        ((1 : ℤ) * (16 : ℕ) / (256 : ℕ) * ((256 : ℕ) *
          (0x2cc95fa07966dacbc86734647a4dc9fe1bb5795ca56aacb4a5300000000 : ℕ) /
          (0x4000000000000000000000000000000 : ℕ)))) *
      ((1 : ℤ) * (16 : ℕ) / (256 : ℕ) * |Xv - Xu|) ≤ ε) :
    Passage (place 192 1 16 256 Xu) (place 192 1 16 256 Xv)
      (fun i => valueAt 384 372 (sol.getD i nil) Xu) (fun i => (wt.getD i 0 : ℚ)) e
      (fun i => valueAt 384 372 (sol.getD i nil) Xv) (fun i => (wt.getD i 0 : ℚ)) E
      (valueAt 358 372 Read.prim Xv - valueAt 358 372 Read.prim Xu) ε :=
  panel_passage (c := 11) (by decide +kernel) (by norm_num) (by norm_num) side_test residual_test
    match_test rate_test size_test Read.side_test Read.integral_test Read.match_test
    Read.form_test Read.bound_test Read.bound_two_test hu hv he (by norm_num) hE hE' hε

end QED.ChainPilot.Twin.Space.Path.Panel10

end
