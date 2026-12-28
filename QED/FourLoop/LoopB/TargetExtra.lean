/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TargetRow

/-!
# Further functions in the certificate of the target

The certificate of the target may use more functions than the row, if their coefficients vanish at
`d = 4`.

* `tendsto_target_castAdd`: **the target is a row on the first functions**, if the coefficients of
  the others tend to zero and these functions are bounded;
* `Cert.tendsto_tarRow_zero`: a coefficient tends to zero, from one test of the certificate.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour)

/-- **Further functions in the certificate of the target.** The certificate uses `N + M` functions;
the coefficients of the last `M` tend to zero, and these functions are bounded. Then the target is
the row of the first `N` functions, up to a remainder that tends to zero. -/
theorem tendsto_target_castAdd {N M : ℕ} {T : ℝ → ℝ} {a f : ℝ → Fin (N + M) → ℝ}
    (h : Tendsto (fun d => T d - a d ⬝ᵥ f d) toFour (𝓝 0))
    (ha : ∀ j : Fin M, Tendsto (fun d => a d (j.natAdd N)) toFour (𝓝 0))
    (hf : ∀ j : Fin M, (fun d => f d (j.natAdd N)) =O[toFour] fun _ => (1 : ℝ)) :
    Tendsto (fun d => T d - (fun i : Fin N => a d (i.castAdd M)) ⬝ᵥ
      fun i : Fin N => f d (i.castAdd M)) toFour (𝓝 0) := by
  have h1 : Tendsto (fun d => ∑ j : Fin M, a d (j.natAdd N) * f d (j.natAdd N)) toFour
      (𝓝 (∑ _j : Fin M, (0 : ℝ))) :=
    tendsto_finsetSum _ fun j _ => (ha j).zero_mul_isBoundedUnder_le (hf j).isBoundedUnder_le
  have h2 := h.add h1
  rw [Finset.sum_const_zero, add_zero] at h2
  refine h2.congr fun d => ?_
  simp only [dotProduct, Fin.sum_univ_add]
  ring

/-- **A coefficient of the target that vanishes at `d = 4`**: the test with the numerator zero. -/
theorem Cert.tendsto_tarRow_zero {N : ℕ} {C : Cert N} {h : ℝ → ℝ} {h₀ : ℝ}
    (factor : Tendsto h toFour (𝓝 h₀)) (hlow : C.P.low C.ρ C.g₀ = true)
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) {j : Fin N}
    (ht : C.entTest j 0 0 0 [1] [[]] = true) :
    Tendsto (fun d => C.tarRow (fun _ => 0) h d j) toFour (𝓝 0) := by
  have h1 := Cert.tendsto_tarRow (C := C) (k := fun _ => 0) (P := 0)
    (β := fun l => if l = 0 then h₀ else 0) (fun n hn => by
      obtain rfl := Nat.le_zero.1 hn
      exact factor) hlow h0 ht (by norm_num [evp]) 0 le_rfl
  simpa [expRem, QED.FourLoop.Passage.conv, evp] using h1

end QED.FourLoop.LoopB.Passage

end
