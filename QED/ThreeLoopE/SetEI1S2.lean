/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
public import QED.ThreeLoopE.SetEI1S2Swap

/-!
# The corner profiles of S2

The three profiles `s2H 0, s2H 1, s2H 2` of the 201-term function `s2F`, and `s2_swapDecomp`: with
them `s2F` satisfies the hypothesis of the swap rule. The limit of the sum on the ray is computed
with formal sums of words: the coefficient of `Y ^ k`, `Y = -log q`, is a sum of words in
`v = t / q` with the letters `0` and `1`. The kernel checks two identities.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The corner profiles: `(log q) ^ k * s2H k (t / q)`. -/
noncomputable def s2H (k : ℕ) (v : ℝ) : ℝ :=
  match k with
  | 0 => v / (2 * (v + 1)) * (-3 * (π ^ 2 / 6) * mword [1] v - mword [0, 0, 0] v +
      π ^ 2 / 6 * mword [0] v - mword [1, 0, 0] v) +
      1 / (2 * (v + 1)) * (mword [1, 0, 0] v + π ^ 2 / 6 * mword [1] v + 2 * mword [1, 1, 0] v)
  | 1 => v / (2 * (v + 1)) * (-(π ^ 2 / 6) - mword [0, 0] v - mword [1, 0] v) +
      1 / (2 * (v + 1)) * mword [1, 0] v
  | 2 => -(v / (4 * (v + 1))) * mword [0] v
  | _ => 0

/-! ### Formal sums -/

/-- The letters `0` and `1` of the formal sums. -/
noncomputable def s2Bit (i : ℕ) : ℝ := if i = 1 then 1 else 0

/-- Deconcatenation product of formal sums. -/
def s2Conv (f g : List ℕ → MwordSum) : List ℕ → MwordSum
  | [] => mul (f []) (g [])
  | a :: w => mul (f []) (g (a :: w)) ++ s2Conv (fun u => f (a :: u)) g w

/-- `6 (-Y) ^ n / n!` for `n ≤ 3`, for words in the letters `S`. -/
def s2SymPow (S : List ℕ) (v : List ℕ) : MwordSum :=
  if ∀ i ∈ v, i ∈ S then [([[]], List.replicate v.length 0 ++
    [(-1 : ℤ) ^ v.length * ((6 / v.length.factorial : ℕ) : ℤ)])] else []

/-- The formal version of `s2RayT`. -/
def s2SymT (u : List ℕ) : MwordSum :=
  if ∀ i ∈ u, i ∈ [0, 4] then [([u.map fun i => if i = 4 then 1 else 0], [1])] else []

/-- The formal version of `36 * s2RayWord`. -/
def s2SymWord (w : List ℕ) : MwordSum :=
  s2Conv (fun u => if ∀ i ∈ u, i ∈ [0, 2, 4] then s2Conv s2SymT (s2SymPow [0]) u else [])
    (s2SymPow [1, 4]) w.reverse

/-- The formal version of a list of terms. -/
def s2SymSum (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordSum :=
  L.flatMap fun p => mul [([[]], [p.2.1]), ([[], [0, 1]], [p.2.2.1]), ([[], [0, 1, 1]], [p.2.2.2])]
    (s2SymWord p.1)

/-- The coefficient of `Y ^ k` in the limit of the sum over `s2WordsA`, times `36`. -/
def s2A : ℕ → MwordSum
  | 0 => [([[1], [0, 1]], [-108]), ([[0, 0, 0]], [-36]), ([[0], [0, 1]], [36]),
      ([[1, 0, 0]], [-36])]
  | 1 => [([[], [0, 1]], [36]), ([[0, 0]], [36]), ([[1, 0]], [36])]
  | _ => [([[0]], [-18])]

/-- The coefficient of `Y ^ k` in the limit of the sum over `s2WordsB`, times `36`. -/
def s2B : ℕ → MwordSum
  | 0 => [([[1, 0, 0]], [36]), ([[1], [0, 1]], [36]), ([[1, 1, 0]], [72])]
  | 1 => [([[1, 0]], [-36])]
  | _ => []

/-- `S 0 + Y * S 1 + Y ^ 2 * S 2`. -/
def s2Out (S : ℕ → MwordSum) : MwordSum :=
  S 0 ++ (mul [([[]], [0, 1])] (S 1) ++ mul [([[]], [0, 0, 1])] (S 2))

theorem s2_checkA : (equal (s2SymSum s2WordsA) (s2Out s2A) &&
    s2WordsA.all fun p => Nat.ble p.1.length 3) = true := by decide +kernel

theorem s2_checkB : (equal (s2SymSum s2WordsB) (s2Out s2B) &&
    s2WordsB.all fun p => Nat.ble p.1.length 3) = true := by decide +kernel

/-! ### Values of the formal sums -/

theorem s2Bit_nonneg (w : List ℕ) : ∀ r ∈ w.map s2Bit, 0 ≤ r := fun r hr => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  unfold s2Bit
  split_ifs <;> simp

/-- Value of a formal sum at `Y` and `v`. -/
noncomputable abbrev s2Val (Y v : ℝ) (S : MwordSum) : ℝ :=
  value Y s2Bit (fun w => mword (w.map s2Bit) v) S

theorem s2_shuffle_map (f : ℕ → ℝ) : ∀ u v : List ℕ,
    HPL.shuffle (u.map f) (v.map f) = (HPL.shuffle u v).map (List.map f)
  | [], v => by simp
  | a :: u, [] => by simp
  | a :: u, b :: v => by
    have h1 := s2_shuffle_map f u (b :: v)
    have h2 := s2_shuffle_map f (a :: u) v
    simp only [List.map_cons] at h1 h2 ⊢
    rw [HPL.shuffle_cons_cons, HPL.shuffle_cons_cons, h1, h2]
    simp [Function.comp_def]

theorem s2_mult {v : ℝ} (hv : 0 < v) : Mult fun w => mword (w.map s2Bit) v :=
  ⟨by simp [mword], fun a b => by
    rw [mword_mul _ _ (s2Bit_nonneg a) (s2Bit_nonneg b) hv, s2_shuffle_map, List.map_map]; rfl⟩

variable {Y v : ℝ}

theorem s2Val_mul (hv : 0 < v) (S T : MwordSum) :
    s2Val Y v (mul S T) = s2Val Y v S * s2Val Y v T := mul_value _ _ (s2_mult hv) S T

theorem s2Val_append (S T : MwordSum) : s2Val Y v (S ++ T) = s2Val Y v S + s2Val Y v T :=
  value_append _ _ _ S T

theorem s2Conv_value (hv : 0 < v) {c d : ℝ} {g : List ℕ → MwordSum} {G : List ℕ → ℝ} :
    ∀ {w : List ℕ} {f : List ℕ → MwordSum} {F : List ℕ → ℝ},
      (∀ u, u.length ≤ w.length → s2Val Y v (f u) = c * F u) →
      (∀ u, u.length ≤ w.length → s2Val Y v (g u) = d * G u) →
      s2Val Y v (s2Conv f g w) = c * d * mwordConv F G w
  | [], f, F, hf, hg => by
    rw [s2Conv, s2Val_mul hv, hf [] le_rfl, hg [] le_rfl, mwordConv]
    ring
  | a :: w, f, F, hf, hg => by
    rw [s2Conv, s2Val_append, s2Val_mul hv, hf [] (Nat.zero_le _), hg _ le_rfl,
      s2Conv_value hv (F := fun u => F (a :: u))
        (fun u hu => hf _ (Nat.succ_le_succ hu)) (fun u hu => hg u (hu.trans (Nat.le_succ _))),
      mwordConv]
    ring

theorem s2SymPow_value (S u : List ℕ) (hu : u.length ≤ 3) : s2Val Y v (s2SymPow S u) =
    6 * if ∀ i ∈ u, i ∈ S then (-Y) ^ u.length / (u.length.factorial : ℝ) else 0 := by
  unfold s2SymPow
  split_ifs
  · generalize u.length = n at hu
    interval_cases n <;> simp [s2Val, keyValue, Nat.factorial, List.replicate] <;> ring
  · simp [s2Val]

theorem s2SymWord_value (T : ℝ) {w : List ℕ} (hw : w.length ≤ 3) :
    s2Val Y (exp T) (s2SymWord w) = 36 * s2RayWord T Y w := by
  have hr : w.reverse.length ≤ 3 := by simpa using hw
  rw [s2SymWord, s2Conv_value (exp_pos T) (c := 6) (d := 6) (G := s2RayQ Y)
    (F := fun u => if ∀ i ∈ u, i = 0 ∨ i = 2 ∨ i = 4 then s2Ray T Y u else 0) (fun u hu => ?_)
    fun u hu => ?_, s2RayWord]
  · norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs
    · rw [s2Conv_value (exp_pos T) (c := 1) (d := 6) (F := s2RayT T) (G := s2RayZ Y)
        (fun x _ => ?_) fun x hx => ?_, s2Ray, one_mul]
      · unfold s2SymT s2RayT
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        split_ifs
        · simp [s2Val, keyValue, s2Bit, Function.comp_def]
        · simp [s2Val]
      · rw [s2SymPow_value _ _ (hx.trans (hu.trans hr)), s2RayZ]
        simp
    · simp [s2Val]
  · rw [s2SymPow_value _ _ (hu.trans hr), s2RayQ]
    simp

theorem s2SymSum_value (T : ℝ) (L : List (List ℕ × ℤ × ℤ × ℤ))
    (hL : (L.all fun p => Nat.ble p.1.length 3) = true) :
    s2Val Y (exp T) (s2SymSum L) = 36 * (L.map fun p =>
      (p.2.1 + p.2.2.1 * (π ^ 2 / 6) + p.2.2.2 * zeta3) * s2RayWord T Y p.1).sum := by
  induction L with
  | nil => simp [s2SymSum, s2Val]
  | cons p L ih =>
    rw [List.all_cons, Bool.and_eq_true] at hL
    have h := ih hL.2
    simp only [s2SymSum] at h ⊢
    rw [List.flatMap_cons, s2Val_append, h, s2Val_mul (exp_pos T),
      s2SymWord_value T (Nat.le_of_ble_eq_true hL.1), List.map_cons, List.sum_cons]
    simp [keyValue, s2Bit, mwordInf_c01, mwordInf_c011]
    ring

/-- A sum of terms on the ray. -/
theorem s2Sum_ray (T : ℝ) (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    S2Eq (fun Y => s2Sum L (exp (T - Y)) (exp (-1 * Y))) fun Y => (L.map fun p =>
      (p.2.1 + p.2.2.1 * (π ^ 2 / 6) + p.2.2.2 * zeta3) * s2RayWord T Y p.1).sum := by
  unfold s2Sum
  induction L with
  | nil => simpa using S2Eq.const 0
  | cons p L ih =>
    simpa only [List.map_cons, List.sum_cons] using ((S2Eq.const _).mul (s2RayWord_eq T p.1)).add ih

/-- A sum of terms on the ray, after the check by the kernel. -/
theorem s2_checked {L : List (List ℕ × ℤ × ℤ × ℤ)} {S : ℕ → MwordSum} (T : ℝ)
    (h : (equal (s2SymSum L) (s2Out S) && L.all fun p => Nat.ble p.1.length 3) = true) :
    S2Eq (fun Y => s2Sum L (exp (T - Y)) (exp (-1 * Y))) fun Y => 1 / 36 *
      (s2Val Y (exp T) (S 0) + Y * s2Val Y (exp T) (S 1) + Y ^ 2 * s2Val Y (exp T) (S 2)) := by
  rw [Bool.and_eq_true] at h
  convert s2Sum_ray T L using 2 with Y
  rw [eq_comm, ← mul_right_inj' (show (36 : ℝ) ≠ 0 by norm_num), ← s2SymSum_value T L h.2, s2Val,
    value_eq_of_equal h.1, s2Out]
  simp only [value_append, mul_value _ _ (s2_mult (exp_pos T))]
  simp [keyValue]
  ring

/-! ### The profiles -/

/-- The profiles in terms of formal sums. -/
theorem s2H_eq (Y v : ℝ) {k : ℕ} (hk : k < 3) : (-1) ^ k * s2H k v =
    1 / 72 * (v / (v + 1) * s2Val Y v (s2A k) + 1 / (v + 1) * s2Val Y v (s2B k)) := by
  interval_cases k <;> simp [s2H, s2A, s2B, s2Val, keyValue, s2Bit, mwordInf_c01] <;>
    simp only [div_eq_mul_inv, mul_inv] <;> ring

theorem s2_kernel_ray (T : ℝ) {i : ℕ} (hi : i = 0 ∨ i = 2 ∨ i = 4) :
    S2Eq (fun Y => exp (T - Y) * (exp (T - Y) + s2Let (exp (-1 * Y)) i)⁻¹) fun _ => s2RayK i T := by
  simp only [neg_one_mul]
  exact .of_rate (f' := fun T _ => s2RayK i T) (fun b hb => s2_kernel_sub hi hb.le)
    ⟨.C (s2RayK i T), fun Y => by simp⟩

theorem s2F_ray (T : ℝ) : S2Eq (fun Y => s2F (exp (T - Y)) (exp (-1 * Y)))
    fun Y => ∑ k ∈ Finset.range 3, Y ^ k * ((-1) ^ k * s2H k (exp T)) := by
  have k1 := s2_kernel_ray T (i := 2) (by simp)
  have k4 := s2_kernel_ray T (i := 4) (by simp)
  have kq := s2_kernel_ray 0 (i := 2) (by simp)
  have one := S2Eq.const 1
  have m := S2Eq.const (-1)
  have h := S2Eq.const (1 / 2)
  have H := (((h.mul (((one.add (m.mul k1)).mul k4).mul (one.add (m.mul kq)))).mul
    (s2_checked T s2_checkA)).add ((h.mul (one.add (m.mul k4))).mul (s2_checked T s2_checkB))).add
      ((h.mul k1).mul (s2Sum_ray T s2WordsC))
  convert H using 2 with Y Y
  · rw [s2F_eq (exp_pos _) (exp_pos _)]
    simp [s2Let]
    ring
  · have : exp T + 1 ≠ 0 := by positivity
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, s2H_eq Y (exp T) (show 0 < 3 by simp),
      s2H_eq Y (exp T) (show 1 < 3 by simp), s2H_eq Y (exp T) (show 2 < 3 by simp)]
    simp [s2RayK]
    field_simp
    ring

/-- Only the values of the profiles on `(0, ∞)` matter. -/
theorem _root_.QED.Polylog.SwapDecomp.congr_profile {m : ℕ} {F : ℝ → ℝ → ℝ} {h h' : ℕ → ℝ → ℝ}
    (H : SwapDecomp m F h) (e : ∀ k v, 0 < v → h k v = h' k v) : SwapDecomp m F h' := by
  obtain ⟨hh, L, R, hL, hR, e'⟩ := H
  refine ⟨fun k => (hh k).congr (e k), L, R, hL, hR, fun x hx y hy => ?_⟩
  rw [e' x hx y hy]
  simp only [cornerTerm, e _ _ (div_pos hx hy)]

/-- **S2 satisfies the hypothesis of the swap rule**, with the profiles `s2H`. -/
theorem s2_swapDecomp : ∃ m, 3 ≤ m ∧ SwapDecomp m s2F s2H := by
  have hF (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 < y) : s2F x y =
      wexpSide true (fun X Y => s2F (exp X) (exp (-1 * Y))) x y +
        wexpSide false (fun X Y => s2F (exp X) (exp (1 * Y))) x y := by
    unfold wexpSide
    rcases lt_or_ge y 1 with h | h
    · simp [h, exp_log hx, abs_of_neg (log_neg hy h), exp_log hy]
    · simp [not_lt.2 h, exp_log hx, abs_of_nonneg (log_nonneg h), exp_log hy]
  obtain ⟨m, hm, H⟩ := wexp_swapDecomp (F := s2F) (K := 3)
    (A := fun k T => (-1) ^ k * s2H k (exp T))
    (s2F_mem (M := {0, 1}) (by simp) (.inr rfl) (by simp) s2_letter_small)
    (s2F_mem (M := {0}) (by simp) (.inl rfl) (by simp) s2_letter_large)
    hF fun T => (s2F_ray T).tendsto
  refine ⟨m, hm, H.congr_profile fun k v hv => ?_⟩
  split_ifs with hk
  · rw [exp_log hv, ← mul_assoc, ← mul_pow]
    norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [Nat.add_comm]
    rfl

end QED.ThreeLoopE

end
