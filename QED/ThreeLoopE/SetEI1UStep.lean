/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1UStepFamily
public import QED.ThreeLoopE.SetEI1UStepInput
public import QED.ThreeLoopE.SetEI1UStepPV
public import QED.ThreeLoopE.SetEI1UStepWords
import Mathlib.Tactic.FieldSimp

/-!
# The integration in `u` for group zero of `J₃`

`i1uF p q t` is the explicit sum of 279 iterated integrals with five rational prefactors.
`i1u_principalValue`: for all `p, q, t > 0` it is the principal value at `u = p / q`, as a finite
part in `dlog u`, of the density `i1UDensity p q t` of group `0` of `J₃`.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The sum of 279 terms. -/
noncomputable def i1uF (p q t : ℝ) : ℝ :=
  q / (2 * (t + 1) * i1UDen p q t) * i1uSum i1uWords1 p q t +
    p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * i1uSum i1uWords2 p q t +
    q * t / (2 * (t + 1) * i1UDen p q t) * i1uSum i1uWords3 p q t +
    p * q / (2 * i1UDen p q t) * i1uSum i1uWords4 p q t +
    p * t * (q * t + q + t) * (p * q * t + p * q + p * t + p + q) /
      (2 * (t + 1) * i1UDen p q t ^ 2) * i1uSum i1uWords5 p q t

/-! ### Values of the symbolic words -/

variable {p q t : ℝ}

theorem i1uInP_eq (hq : 0 < q) (ht : 0 < t) (w : List ℕ) : i1uInP p q t w =
    wordCode i1uCodeP (fun u => mwordK (i7FibKernel (i1uRootP q t)) 0 u p) w := by
  have hK (u : List ℕ) : mwordK (i7FibKernel (i1uRootP q t)) 0 u p =
      mword (u.map (i1uRootP q t)) p := by
    refine mwordK_eq_mword (fun k _ => ⟨fun h => by rw [h]; rfl, fun h => ?_⟩) (fun _ _ _ => rfl) p
    by_contra h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (i1uRootP_pos hq ht k).ne' h
  simp only [hK]
  refine wordCode_ite (g := i1uLetP q t) (r := i1uRootP q t) (S := [2, 6, 7, 8])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v p) w
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uLetP, i1uRootP]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1uCodeP; split <;> simp_all

theorem i1uInQ_eq (ht : 0 < t) (w : List ℕ) : i1uInQ q t w =
    ((fun u => wordCode i1uCodeQ (fun u => mwordK (i1uKerQ t) 0 u q) u) w) := by
  -- only the kernels `0, 1, 2` occur
  let r : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 2 then t / (t + 1) else 1
  have h1 : i1uInQ q t w = wordCode i1uCodeQ (fun u => mword (u.map r) q) w := by
    refine wordCode_ite (g := i1uLetQ t) (r := r) (S := [0, 3, 5, 7, 8])
      (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v q) w
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uLetQ, r]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      unfold i1uCodeQ; split <;> simp_all
  rw [h1]
  refine wordCode_congr (S := {0, 1, 2}) (fun i k hk => ?_) (fun u hu => ?_) w
  · unfold i1uCodeQ at hk
    split at hk <;> simp_all
  · refine (mwordK_eq_mword (fun k hk => ?_) (fun k hk y => ?_) q).symm
    all_goals
      have h := hu k hk
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl <;> simp [r, i1uKerQ, ht.ne', (by linarith : t + 1 ≠ 0)]

theorem i1uInT_eq (w : List ℕ) : i1uInT t w =
    wordCode i1uCodeT (fun u => mwordK (i7FibKernel i1uRootT) 0 u t) w := by
  have hK (u : List ℕ) : mwordK (i7FibKernel i1uRootT) 0 u t = mword (u.map i1uRootT) t :=
    mwordK_eq_mword (fun k _ => by simp [i1uRootT]) (fun _ _ _ => rfl) t
  simp only [hK]
  refine wordCode_ite (g := i1uLetT) (r := i1uRootT) (S := [1, 4, 5, 8])
    (fun i hi => ?_) (fun i hi => ?_) (fun v => mword v t) w
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [i1uLetT, i1uRootT]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    unfold i1uCodeT; split <;> simp_all

/-- Value of a target. -/
noncomputable def i1uTargetValue (p q t : ℝ) (E : MwordTarget) : ℝ :=
  (E.map fun e => mwordK (i7FibKernel (i1uRootP q t)) 0 e.1 p * (mwordK (i1uKerQ t) 0 e.2.1 q *
    (MwordSum.poly 0 e.2.2.2 * MwordSum.keyValue i1uRootT
      (fun w => mwordK (i7FibKernel i1uRootT) 0 w t) e.2.2.1))).sum

theorem i1uTargetValue_append (E E' : MwordTarget) : i1uTargetValue p q t (E ++ E') =
    i1uTargetValue p q t E + i1uTargetValue p q t E' := by
  simp [i1uTargetValue]

theorem i1uTarget_value (hq : 0 < q) (ht : 0 < t) (m : ℤ) (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    i1uTargetValue p q t (i1uTarget m L) = m * i1uSum L p q t := by
  have flat {α : Type} (l : List α) (f : α → MwordTarget) : i1uTargetValue p q t (l.flatMap f) =
      (l.map fun a => i1uTargetValue p q t (f a)).sum := by
    induction l with
    | nil => simp [i1uTargetValue]
    | cons a l ih => rw [List.flatMap_cons, i1uTargetValue_append, ih, List.map_cons, List.sum_cons]
  rw [i1uTarget, flat, i1uSum, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hP : i1uInP p q t = _ := funext (i1uInP_eq hq ht)
  have hQ : i1uInQ q t = _ := funext (i1uInQ_eq ht)
  have hT : i1uInT t = _ := funext i1uInT_eq
  rw [i1uTerm, flat, i1uWord, hP, mwordConv_code, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [flat, hQ, mwordConv_code, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  rw [flat, hT, wordCode_eq, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [i1uTargetValue, MwordSum.poly, MwordSum.keyValue, i1uRootT, mwordInf_c01, mwordInf_c011]
  ring

/-- The checks give identities between functions of `p, q, t`. -/
theorem i1u_checked (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {F : MwordTable.Input}
    {E : MwordTarget} (h : i1uCheck F E = true) : MwordTable.inputValue 0
      (fun i => i1uRat (i1uRatP q t i)) (i7FibKernel (i1uRootP q t)) F p =
        i1uTargetValue p q t E :=
  mwordChain_sound (i1u_familyP hq ht (p + 1)) (i1u_familyQ ht (q + 1)) (i1u_familyT (t + 1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨hp, by linarith⟩
    ⟨hq, by linarith⟩ ⟨ht, by linarith⟩ (by decide +kernel) (by decide +kernel) h

/-- The letters in the chart. -/
theorem i1u_letter (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (i : ℕ) :
    i1uRat (i1uRatP q t i) p = (i1UData hp hq ht).letter p i := by
  rcases Nat.lt_or_ge i 28 with hi | hi
  · interval_cases i
    case «18» =>
      rw [I1UData.letter, i1UData_l, exp_log (by positivity)]
      i1u_unfold [i1uRatP]
      ring
    all_goals
      simp only [I1UData.letter, i1UData_a, i1UData_b, i1UData_c₂, i1UData_c₃, i1UData_c₄,
        i1UData_c₅, i1UData_k, i1UData_x, i1uRatP, i1uRat, i1uQuad]
      first
        | (field_simp; done)
        | (field_simp; ring)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp [i1uRatP, I1UData.letter, i1uRat, i1uQuad]

/-- The value of the principal value is the sum of 279 terms. -/
theorem i1UValue_eq (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    i1UValue (i1UData hp hq ht) p q t = i1uF p q t := by
  have h := i1u_letter hp hq ht
  have h1 := (i1UData hp hq ht).M_zero_eq (s := 0) (K := i7FibKernel (i1uRootP q t))
    (C := fun i => i1uRat (i1uRatP q t i)) h
  have h2 := (i1UData hp hq ht).valLa_eq (s := 0) (K := i7FibKernel (i1uRootP q t))
    (C := fun i => i1uRat (i1uRatP q t i)) h
  have h3 := (i1UData hp hq ht).valLa_sub_eq (s := 0) (K := i7FibKernel (i1uRootP q t))
    (C := fun i => i1uRat (i1uRatP q t i)) h
  have h4 := (i1UData hp hq ht).valY_eq (s := 0) (K := i7FibKernel (i1uRootP q t))
    (C := fun i => i1uRat (i1uRatP q t i)) h
  have h5 := (i1UData hp hq ht).valMc_add_valN_eq (s := 0) (K := i7FibKernel (i1uRootP q t))
    (C := fun i => i1uRat (i1uRatP q t i)) hp h
  rw [i1u_checked hp hq ht i1u_check₁, i1uTarget_value hq ht] at h1
  rw [i1u_checked hp hq ht i1u_check₂, i1uTarget_value hq ht] at h2
  rw [i1u_checked hp hq ht i1u_check₃, i1uTarget_value hq ht] at h3
  rw [i1u_checked hp hq ht i1u_check₄, i1uTargetValue_append, i1uTarget_value hq ht,
    i1uTarget_value hq ht] at h4
  rw [i1u_checked hp hq ht i1u_check₅, i1uTargetValue_append, i1uTarget_value hq ht,
    i1uTarget_value hq ht] at h5
  rw [i1UValue, h1, h3, h4, h5, h2, i1uF]
  have hD : 0 < i1UDen p q t := by unfold i1UDen; positivity
  have e : p * t * (q * t + q + t) * (p * q * t + p * q + p * t + p + q) /
      (2 * (t + 1) * i1UDen p q t ^ 2) = p * (q * t + q + t) / (2 * i1UDen p q t) -
        p * q / (2 * i1UDen p q t) - p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) := by
    unfold i1UDen at hD ⊢
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-- **The integration in `u`.** For all `p, q, t > 0`, the principal value at `u = p / q`, as a
finite part in `dlog u`, of group `0` of `J₃` in the chart is the sum of 279 terms `i1uF`. -/
theorem i1u_principalValue (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    HasPVFP (i1UDensity p q t) (p / q) (i1uF p q t) :=
  i1UValue_eq hp hq ht ▸ i1U_hasPVFP hp hq ht

end QED.ThreeLoopE
