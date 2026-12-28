/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MatrixTest

/-!
# The row of the target from one certificate

The target at `x = 1` is a factor times a combination of labels, and one certificate expresses the
combination by the functions. No certificate for the derivatives of the functions is used.

* `Cert.tarRow`: the row of the target for each `d`;
* `Cert.Ok.tendsto_target`: the target is this row applied to the functions, up to a small
  remainder;
* `Cert.tendsto_tarRow`: the expansion of the row in `d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.LoopB.Families (OpOne)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims)

variable {N : ℕ} {C : Cert N} {k : Fin N → ℕ} {h : ℝ → ℝ}

/-- The row of the target at `x = 1`, for the factor `h`. -/
noncomputable def Cert.tarRow (C : Cert N) (k : Fin N → ℕ) (h : ℝ → ℝ) (d : ℝ) (j : Fin N) : ℝ :=
  h d * C.coeff k 0 d 1 j

/-- **The target is a row applied to the functions**, up to a remainder that tends to zero. -/
theorem Cert.Ok.tendsto_target {S : Fin N → Side} {tgt : Side} (hC : C.Ok S tgt 0)
    (hA : C.tab.All (OpOne C.P))
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) {T : ℝ → ℝ} {h₀ : ℝ}
    (table : ∀ d ∈ Dims, T d = h d * (sideVal (lab d 1) 1 ((d : ℂ) - 4) tgt).re)
    (factor : Tendsto h toFour (𝓝 h₀)) (k : Fin N → ℕ) :
    Tendsto (fun d => T d - C.tarRow k h d ⬝ᵥ fam S k d 1) toFour (𝓝 0) := by
  have h3 := factor.mul (hC.tendsto_one hA h0 k)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [toFour_dims] with d hd
  rw [table d hd, pow_zero, div_one, mul_sub, dotProduct, dotProduct, Finset.mul_sum]
  simp only [Cert.tarRow, mul_assoc]

/-- **The expansion of the row of the target.** The factor `h` has an expansion with the
coefficients `β`; the row has the coefficients of the product. -/
theorem Cert.tendsto_tarRow {P : ℕ} {β : ℕ → ℝ}
    (hβ : ∀ n ≤ P, Tendsto (fun d => expRem (d - 4) β (h d) n) toFour (𝓝 (β n)))
    (hlow : C.P.low C.ρ C.g₀ = true)
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) {i : Fin N}
    {e : List ℤ} {a : List (List ℤ)} (ht : C.entTest i (P + k i) 0 P e a = true)
    (he : evp e 1 ≠ 0) (n : ℕ) (hn : n ≤ P) :
    Tendsto (fun d => expRem (d - 4) (conv (fun l => evp (a.getD l []) 1 / evp e 1) β)
      ((d - 4) ^ P * C.tarRow k h d i) n) toFour
        (𝓝 (conv (fun l => evp (a.getD l []) 1 / evp e 1) β n)) := by
  have h1 := tendsto_expRem_mul (l := toFour) (h := fun d => d - 4)
    (toFour_dims.mono fun d hd => (sub_pos.2 hd.1).ne')
    (α := fun l _ => evp (a.getD l []) 1 / evp e 1) (β := fun l _ => β l)
    (u := fun d => C.quot d 1 i * (d - 4) ^ (P + k i) / (d - 4) ^ 0) (v := h)
    (a := fun l => evp (a.getD l []) 1 / evp e 1) (b := β) (n := n)
    (fun _ _ => tendsto_const_nhds)
    (Cert.tendsto_one_of_test ht hlow h0 he hn) fun k hk => hβ k (hk.trans hn)
  refine h1.congr fun d => ?_
  congr 1
  rw [Cert.tarRow, Cert.coeff, Cert.quot, pow_add]
  ring

end QED.FourLoop.LoopB.Passage
