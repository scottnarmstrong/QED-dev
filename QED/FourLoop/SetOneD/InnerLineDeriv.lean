/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerLineBound
public import QED.FourLoop.SetOneD.InnerFubini
import Mathlib.Tactic.Linarith

/-!
# The loops with at most one photon can be integrated by parts in the parameter of each line

`Fits N m T`: the products of the table `T` have at most `N` factors, less than `m`, and only the
first `m` lines.

* `loopPart_lineDeriv`: for `Fits 2 m T` the function `loopPart l T t s` has the derivative
  `loopPart l (cutTable j T) t s` in the parameter of the line `j`, in the sense of `LineDeriv`.
* `loopPart_fits`: for `Fits 3 m T` the function `loopPart l T t s` is integrable.
* `loopPart_twice`, `loopPart_twice_deriv`: what `LineDeriv.merged` needs for a second line.

They hold for every word with at most one photon and two to six lines.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

/-- The products of the table have at most `N` factors, less than `m`, and only the first `m`
lines. -/
def Fits (N m : ℕ) (T : Pairs) : Prop :=
  ∀ r ∈ T, r.2.length ≤ N ∧ r.2.length < m ∧ ∀ p ∈ r.2, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

instance (N m : ℕ) (T : Pairs) : Decidable (Fits N m T) := by
  unfold Fits
  infer_instance

section

variable {n m N : ℕ} (l : List (Letter n)) {t : Fin n → ℝ} {T : Pairs} {s : ℝ}

theorem Fits.short (h : Fits N m T) (hm : m ≤ 6) : Short N T := fun r hr =>
  ⟨(h r hr).1, fun p hp => ⟨((h r hr).2.2 p hp).1.trans_le hm, ((h r hr).2.2 p hp).2.trans_le hm⟩⟩

theorem cutTable_length {j : Fin 9} {M : ℕ} (h : ∀ r ∈ T, r.2.length < M) :
    ∀ r ∈ cutTable j T, r.2.length < M + 1 := by
  intro r hr
  obtain ⟨q, hq, h1⟩ := List.mem_flatMap.mp hr
  have h2 := h q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl
  · exact h2.trans (Nat.lt_succ_self M)
  · simpa using h2

/-- **A loop with at most one photon is integrable over the parameters of its lines.** -/
theorem loopPart_fits (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (hT : Fits 3 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) : IntegrableOn (loopPart l T t s) (posT m) :=
  loopPart_integrable l t hn h2 hm ht (hT.short hm) (fun r hr => (hT r hr).2.1) hs

private theorem det_ne (hm : m ≤ 6) (h2 : 2 ≤ m) (ht : ∀ i, 0 < t i) {α : Fin m → ℝ}
    (hα : α ∈ posT m) : detR l t α hm ≠ 0 := by
  have hα' : ∀ i, 0 < α i := hα
  obtain ⟨x0, x1, -⟩ := sums_le l hm fun i => (hα' i).le
  exact ((mul_pos (lightParam_pos t ht) (sumT_pos hm (by omega) hα')).trans_le
    (Two.det_ge x0 x1)).ne'

private theorem cut_short (hm : m ≤ 6) (j : Fin m) (hT : Short N T) :
    Short (N + 1) (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) :=
  cutTable_short (j := Fin.castLE (hm.trans (by norm_num)) j) (j.2.trans_le hm) hT

private theorem line_le {α : Fin m → ℝ} (hα : α ∈ posT m) (i : Fin m) : |α i| ≤ ∑ k, α k := by
  have hα' : ∀ i, 0 < α i := hα
  rw [abs_of_pos (hα' i)]
  exact Finset.single_le_sum (fun k _ => (hα' k).le) (Finset.mem_univ i)

/-- **The derivative of a loop with at most one photon in the parameter of the line `j`** is the
loop with the table `cutTable j T`, with the integrability that integration by parts needs. -/
theorem loopPart_lineDeriv (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (hT : Fits 2 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) (j : Fin m) :
    LineDeriv j (loopPart l T t s)
      (loopPart l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s) where
  deriv _ hβ := loopPart_deriv hm hn (hT.short hm) j (det_ne l hm h2 ht hβ) s
  int := loopPart_integrable l t hn h2 hm ht ((hT.short hm).mono (by norm_num))
    (fun r hr => (hT r hr).2.1) hs
  weighted := loopPart_weighted l t hn h2 hm ht (cut_short hm j (hT.short hm))
    (a := 1) (cutTable_length fun r hr => (hT r hr).2.1) (measurable_pi_apply j)
    (fun α hα => by simpa using line_le hα j) hs

/-- The derivative in a second line `i`, for `LineDeriv.merged`. -/
theorem loopPart_twice_deriv (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (hT : Fits 1 m T)
    (ht : ∀ i, 0 < t i) (i j : Fin m) : ∀ β ∈ posT m, HasDerivAt
      (fun x => loopPart l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s
        (Function.update β i x))
      (loopPart l (cutTable (Fin.castLE (hm.trans (by norm_num)) i)
        (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T)) t s β) (β i) := fun _ hβ =>
  loopPart_deriv hm hn (cut_short hm j (hT.short hm)) i (det_ne l hm h2 ht hβ) s

/-- The second derivative with the weights of both lines is integrable, for `LineDeriv.merged`. -/
theorem loopPart_twice (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (hT : Fits 1 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) (i j : Fin m) :
    IntegrableOn (fun β => β i * (β j * loopPart l
      (cutTable (Fin.castLE (hm.trans (by norm_num)) i)
        (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T)) t s β)) (posT m) := by
  have h := loopPart_weighted l t hn h2 hm ht (cut_short hm i
    (cut_short hm j (hT.short hm))) (a := 2)
    (cutTable_length (cutTable_length fun r hr => (hT r hr).2.1))
    ((measurable_pi_apply i).mul (measurable_pi_apply j)) (fun α hα => by
      rw [Pi.mul_apply, abs_mul, pow_two]
      exact mul_le_mul (line_le hα i) (line_le hα j) (abs_nonneg _)
        ((abs_nonneg _).trans (line_le hα i))) hs
  exact h.congr (.of_forall fun β => by simp only [Pi.mul_apply, mul_assoc])

end

/-! ### The words that occur -/

theorem fits_plain_two : ∀ l ∈ ([[.leg, .light 0, .light 0], [.light 0, .leg, .light 0],
    [.light 0, .light 0, .leg]] : List (List (Letter 1))), Fits 2 4 (plainTable l) := by
  decide +kernel

theorem fits_plain_none : Fits 1 2 (plainTable ([.leg] : List (Letter 0))) := by
  decide +kernel

theorem fits_mass_none : ∀ l ∈ loopWords 0 1, Fits 2 3 (massTable l) := by
  decide +kernel

theorem fits_mass_double : ∀ l ∈ loopWords 0 2, Fits 3 4 (massTable l) := by
  decide +kernel

theorem fits_mass_photon : ∀ l ∈ loopWords 1 1, Fits 3 5 (massTable l) := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Electron
end
