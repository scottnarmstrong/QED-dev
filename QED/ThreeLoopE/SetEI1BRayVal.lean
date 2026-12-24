/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRay
public import QED.ThreeLoopE.SetEI1InfVal
public import QED.Polylog.PVGlueSym
import Mathlib.Tactic.FieldSimp

/-!
# The limit of a table on a ray, as an identity of words

`RayLetters.table` gives the limit of a table as a sum of products: a word at `V` in the limit
letters, a power of the logarithm `Z`, a constant, a power of `log 2` and a word at infinity. If the
limit letters are `0, 1, 1/2`, an identity between such sums, with polynomials in `V` as prefactors,
follows from one kernel check: the coefficient of each word at `V`, each power of `Z` and each power
of `V` is an element of `HplCertK` and must be zero.

* `rayTab`: the limit of one table; `rayIdL`: a sum of such limits; `rayIdR`: the target, sums of
  `i1CorrSum`.
* `rayId_eq`: `rayIdL = rayIdR`, by a check that is decidable.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-! ### Codes

A code is `k ++ .d6 :: m`. The part `k` consists of digits `.d4` (factors `V`), `.d3` (factors `Z`)
and a word at `V`; the part `m` of a constant, digits `.d3` (factors `log 2`) and a word at
infinity. -/

/-- The digit of a letter. -/
def rayDig : ℕ → Dig
  | 0 => .d0
  | 1 => .d1
  | _ => .d2

/-- The letter of a digit. -/
def rayNat : Dig → ℕ
  | .d0 => 0
  | .d1 => 1
  | _ => 2

theorem rayNat_dig (k : ℕ) : i1WB2GGt (rayNat (rayDig k)) = i1WB2GGt k := by
  match k with
  | 0 | 1 | _ + 2 => rfl

/-- The value of the first part of a code. -/
noncomputable def rayHead (V Z : ℝ) : List Dig → ℝ
  | .d4 :: k => V * rayHead V Z k
  | .d3 :: k => Z * rayHead V Z k
  | k => mword (k.map fun d => i1WB2GGt (rayNat d)) V

/-- The value of a word at infinity with powers of `log 2`. -/
noncomputable def rayInf : List Dig → ℝ
  | .d3 :: m => log 2 * rayInf m
  | m => mwordInf ((m.map rayNat).map i1WB2GGt)

/-- The value of the second part of a code. -/
noncomputable def rayTail : List Dig → ℝ
  | [] => 0
  | κ :: m => i1CorrKap κ * rayInf m

/-- `rayInf` in the monomials of `HplCertK`. -/
def rayInfK : List Dig → Option HplCertK
  | .d3 :: m => (rayInfK m).map (HplCertK.mul [(2, ⟨1, 0⟩)])
  | m => i1InfK (m.map rayNat)

/-- `rayTail` in the monomials of `HplCertK`. -/
def rayTailK : List Dig → Option HplCertK
  | [] => some []
  | κ :: m => (rayInfK m).map (HplCertK.mul (i1CorrKapK κ))

theorem rayInfK_sound : ∀ (m : List Dig) (A : HplCertK), rayInfK m = some A → rayInf m = A.val
  | [], A, h => i1InfK_gt h
  | d :: m, A, h => by
    cases d with
    | d3 =>
      simp only [rayInfK, Option.map_eq_some_iff] at h
      obtain ⟨B, hB, rfl⟩ := h
      rw [rayInf, rayInfK_sound m B hB, HplCertK.val_mul]
      congr 1
      hpl_cert_simp
      norm_num
    | d0 | d1 | d2 | d4 | d5 | d6 => exact i1InfK_gt h

theorem rayTailK_sound (m : List Dig) (A : HplCertK) (h : rayTailK m = some A) :
    rayTail m = A.val := by
  cases m with
  | nil =>
    simp only [rayTailK, Option.some.injEq] at h
    simp [rayTail, ← h]
  | cons κ m =>
    simp only [rayTailK, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, rfl⟩ := h
    rw [rayTail, rayInfK_sound m B hB, HplCertK.val_mul, i1CorrKap_val]

/-- The value of a code; `A` is the value of its first part. -/
noncomputable def rayCode (A : List Dig → ℝ) : List Dig → ℝ
  | [] => 0
  | .d6 :: m => A [] * rayTail m
  | d :: k => rayCode (fun u => A (d :: u)) k

/-- All coefficients are zero. -/
def rayZero : WTrie → Bool
  | .nil => true
  | .node _ t0 t1 t2 t3 t4 t5 t6 => rayZero t0 && (rayZero t1 && (rayZero t2 && (rayZero t3 &&
      (rayZero t4 && (rayZero t5 && isVal (trieVal t6 rayTailK) [])))))

theorem rayZero_sound : ∀ (t : WTrie), rayZero t = true → ∀ A : List Dig → ℝ,
    t.eval (rayCode A) = 0
  | .nil, _, _ => rfl
  | .node c t0 t1 t2 t3 t4 t5 t6, h, A => by
    simp only [rayZero, Bool.and_eq_true] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨B, hB, hB0⟩ := isVal_sound h6
    have e6 : t6.eval (fun w => A [] * rayTail w) = 0 := by
      have := WTrie.eval_smul 1 t6 fun w => A [] * rayTail w
      have h7 : ∀ (t : WTrie) (a : ℝ) (f : List Dig → ℝ),
          t.eval (fun w => a * f w) = a * t.eval f := by
        intro t
        induction t with
        | nil => intro a f; simp [WTrie.eval]
        | node c t0 t1 t2 t3 t4 t5 t6 i0 i1 i2 i3 i4 i5 i6 =>
          intro a f
          simp only [WTrie.eval, i0, i1, i2, i3, i4, i5, i6]
          ring
      rw [h7, trieVal_sound t6 rayTailK_sound hB, hB0]
      simp
    simp only [WTrie.eval, rayCode, rayZero_sound t0 h0, rayZero_sound t1 h1, rayZero_sound t2 h2,
      rayZero_sound t3 h3, rayZero_sound t4 h4, rayZero_sound t5 h5, e6]
    simp

/-- The code of `V ^ d * Z ^ l * (word u at V) * κ * log 2 ^ i * (word v at infinity)`. -/
def rayEnc (d l : ℕ) (u : List ℕ) (κ i : ℕ) (v : List ℕ) : List Dig :=
  .replicate d .d4 ++ (.replicate l .d3 ++ (u.map rayDig ++
    .d6 :: i1CorrDig κ :: (.replicate i .d3 ++ v.map rayDig)))

theorem rayHead_word (V Z : ℝ) (u : List ℕ) :
    rayHead V Z (u.map rayDig) = mword (u.map i1WB2GGt) V := by
  have h : rayHead V Z (u.map rayDig) =
      mword ((u.map rayDig).map fun d => i1WB2GGt (rayNat d)) V := by
    match u with
    | [] | 0 :: _ | 1 :: _ | (_ + 2) :: _ => rfl
  rw [h, List.map_map]
  exact congrArg (mword · V) (List.map_congr_left fun k _ => rayNat_dig k)

theorem rayInf_word (i : ℕ) (v : List ℕ) : rayInf (.replicate i .d3 ++ v.map rayDig) =
    log 2 ^ i * mwordInf (v.map i1WB2GGt) := by
  induction i with
  | zero =>
    have h : rayInf (v.map rayDig) = mwordInf (((v.map rayDig).map rayNat).map i1WB2GGt) := by
      match v with
      | [] | 0 :: _ | 1 :: _ | (_ + 2) :: _ => rfl
    rw [List.replicate_zero, List.nil_append, h, List.map_map, List.map_map, pow_zero, one_mul]
    exact congrArg mwordInf (List.map_congr_left fun k _ => rayNat_dig k)
  | succ i ih => rw [List.replicate_succ, List.cons_append, rayInf, ih, pow_succ']; ring

theorem rayCode_word (A : List Dig → ℝ) (u : List ℕ) (m : List Dig) :
    rayCode A (u.map rayDig ++ .d6 :: m) = A (u.map rayDig) * rayTail m := by
  induction u generalizing A with
  | nil => rfl
  | cons a u ih =>
    have h : rayCode A ((a :: u).map rayDig ++ .d6 :: m) =
        rayCode (fun w => A (rayDig a :: w)) (u.map rayDig ++ .d6 :: m) := by
      match a with
      | 0 | 1 | _ + 2 => rfl
    rw [h, ih, List.map_cons]

theorem i1CorrKap_dig (κ : ℕ) : i1CorrKap (i1CorrDig κ) = i1WB2Const κ := by
  match κ with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem rayCode_enc (V Z : ℝ) (d l : ℕ) (u : List ℕ) (κ i : ℕ) (v : List ℕ) :
    rayCode (rayHead V Z) (rayEnc d l u κ i v) = V ^ d * (Z ^ l * mword (u.map i1WB2GGt) V) *
      (i1WB2Const κ * (log 2 ^ i * mwordInf (v.map i1WB2GGt))) := by
  have h4 (d : ℕ) (a : ℝ) (k : List Dig) : rayCode (fun w => a * rayHead V Z w)
      (.replicate d .d4 ++ k) = rayCode (fun w => a * V ^ d * rayHead V Z w) k := by
    induction d generalizing a with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ, List.cons_append, rayCode]
      · simp only [rayHead, ← mul_assoc, ih]
        congr 1; funext w; ring
      · simp
  have h3 (l : ℕ) (a : ℝ) (k : List Dig) : rayCode (fun w => a * rayHead V Z w)
      (.replicate l .d3 ++ k) = rayCode (fun w => a * Z ^ l * rayHead V Z w) k := by
    induction l generalizing a with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ, List.cons_append, rayCode]
      · simp only [rayHead, ← mul_assoc, ih]
        congr 1; funext w; ring
      · simp
  have e : rayHead V Z = fun w => 1 * rayHead V Z w := by simp
  rw [e, rayEnc, h4, h3, rayCode_word, rayTail, rayInf_word, rayHead_word, i1CorrKap_dig]
  ring

/-! ### Expansions -/

theorem ray_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The terms of `RayLetters.lim` at `Z' = a * Z`: coefficient, power of `Z`, word at `V`. -/
def rayS (big : ℕ → Bool) (τ : ℕ → ℕ) (a : ℚ) (w : List ℕ) : List (ℚ × ℕ × List ℕ) :=
  if w.all fun i => !big i then (splits w).flatMap fun p =>
    if p.2.all fun i => τ i == 0 then
      [(a ^ p.2.length / p.2.length.factorial, p.2.length, p.1.map τ)] else []
  else []

theorem i1WB2GGt_eq_zero (k : ℕ) : i1WB2GGt k = 0 ↔ k = 0 := by
  match k with
  | 0 => simp [i1WB2GGt]
  | 1 => simp [i1WB2GGt]
  | _ + 2 => simp [i1WB2GGt]

theorem h6Pow_letters (τ : ℕ → ℕ) (a : ℚ) (Z : ℝ) (v : List ℕ) :
    h6Pow (a * Z) (v.map fun i => i1WB2GGt (τ i)) = if (v.all fun i => τ i == 0) = true then
      ((a ^ v.length / v.length.factorial : ℚ) : ℝ) * Z ^ v.length else 0 := by
  have h : (∀ r ∈ v.map fun i => i1WB2GGt (τ i), r = 0) ↔ (v.all fun i => τ i == 0) = true := by
    simp [i1WB2GGt_eq_zero]
  simp only [h6Pow, h, List.length_map]
  split_ifs
  · push_cast; ring
  · rfl

theorem rayS_eq (big : ℕ → Bool) (τ : ℕ → ℕ) (a : ℚ) (V Z : ℝ) (w : List ℕ) :
    RayLetters.lim big (fun i => i1WB2GGt (τ i)) V (a * Z) w = ((rayS big τ a w).map fun r =>
      (r.1 : ℝ) * (Z ^ r.2.1 * mword (r.2.2.map i1WB2GGt) V)).sum := by
  have h : (∀ i ∈ w, big i = false) ↔ (w.all fun i => !big i) = true := by simp
  simp only [RayLetters.lim, rayS, h]
  split_ifs
  · rw [mwordConv_splits, ray_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [h6Pow_letters]
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map,
        Function.comp_def]
      ring
    · simp
  · simp

/-- The two kinds of limits of a word in `g`: `g → ∞` with `log g ~ b * Z + log 2`, and `g → 0` with
`log g ~ b * Z`. -/
noncomputable def rayGLim (top : Bool) (b : ℚ) (G : ℕ → ℝ) (Z : ℝ) (v : List ℕ) : ℝ :=
  if top then (mwordAsym (v.map G)).eval (b * Z + log 2) else h6Pow (b * Z) (v.map G)

/-- The terms of `rayGLim`: coefficient, power of `Z`, power of `log 2`, word at infinity. -/
def rayG (top : Bool) (σ : ℕ → ℕ) (b : ℚ) (v : List ℕ) : List (ℚ × ℕ × ℕ × List ℕ) :=
  if top then (splits v).flatMap fun p => (List.range (p.1.length + 1)).map fun l =>
    (b ^ l / (l.factorial * (p.1.length - l).factorial), l, p.1.length - l, p.2.map σ)
  else if v.all fun i => σ i == 0 then [(b ^ v.length / v.length.factorial, v.length, 0, [])]
  else []

theorem ray_binom (x y : ℝ) (n : ℕ) : (x + y) ^ n / n.factorial = ((List.range (n + 1)).map
    fun l => x ^ l / l.factorial * (y ^ (n - l) / (n - l).factorial)).sum := by
  have h (f : ℕ → ℝ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [h, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
  have := Nat.factorial_ne_zero n
  field_simp

theorem rayG_eq (top : Bool) (σ : ℕ → ℕ) (b : ℚ) (Z : ℝ) (v : List ℕ) :
    rayGLim top b (fun i => i1WB2GGt (σ i)) Z v = ((rayG top σ b v).map fun r =>
      (r.1 : ℝ) * (Z ^ r.2.1 * (log 2 ^ r.2.2.1 * mwordInf (r.2.2.2.map i1WB2GGt)))).sum := by
  cases top with
  | true =>
    simp only [rayGLim, rayG, ite_true]
    rw [mwordAsym_eval_conv, mwordConv_map, mwordConv_splits, ray_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [List.length_map, List.map_map]
    rw [ray_binom, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp only [Function.comp_def, List.map_map]
    push_cast
    ring
  | false =>
    simp only [rayGLim, rayG, Bool.false_eq_true, ite_false, h6Pow_letters]
    split_ifs <;> simp

/-! ### The identity -/

/-- The value of a polynomial: coefficients and exponents. -/
noncomputable def rayPoly (p : List (ℚ × ℕ)) (V : ℝ) : ℝ := (p.map fun q => (q.1 : ℝ) * V ^ q.2).sum

/-- The limit of a table. The letters in `s` are `big` or `i1WB2GGt (τ i)`, those in `g` are
`i1WB2GGt (σ i)`; `Z` is the logarithm. -/
noncomputable def rayTab (big : ℕ → Bool) (τ σ : ℕ → ℕ) (a b : ℚ) (top : Bool)
    (T : List I1TabTerm) (V Z : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
    RayLetters.lim big (fun i => i1WB2GGt (τ i)) V (a * Z) c.2.2.2.1 *
      rayGLim top b (fun i => i1WB2GGt (σ i)) Z c.2.2.2.2).sum

/-- The limits of tables, with polynomials in `V` as prefactors. -/
noncomputable def rayIdL (big : ℕ → Bool) (τ σ : ℕ → ℕ) (a b : ℚ) (top : Bool)
    (P : List (List (ℚ × ℕ) × List I1TabTerm)) (V Z : ℝ) : ℝ :=
  (P.map fun p => rayPoly p.1 V * rayTab big τ σ a b top p.2 V Z).sum

/-- The target: polynomials in `V`, powers of `Z` and sums of words at `V`. -/
noncomputable def rayIdR (Q : List (List (ℚ × ℕ) × ℕ × List I1TabTerm)) (V Z : ℝ) : ℝ :=
  (Q.map fun p => rayPoly p.1 V * Z ^ p.2.1 * i1CorrSum p.2.2 V).sum

/-- The trie of `rayIdL`. -/
def rayTrieL (big : ℕ → Bool) (τ σ : ℕ → ℕ) (a b : ℚ) (top : Bool)
    (P : List (List (ℚ × ℕ) × List I1TabTerm)) : WTrie :=
  WTrie.sum (fun p : List (ℚ × ℕ) × List I1TabTerm => WTrie.sum (fun c : I1TabTerm =>
    WTrie.sum (fun r => WTrie.sum (fun t => WTrie.sum (fun q : ℚ × ℕ =>
      WTrie.single (q.1 * ((c.1 : ℚ) / c.2.1) * r.1 * t.1)
        (rayEnc q.2 (r.2.1 + t.2.1) r.2.2 c.2.2.1 t.2.2.1 t.2.2.2)) p.1)
      (rayG top σ b c.2.2.2.2)) (rayS big τ a c.2.2.2.1)) p.2) P

/-- The trie of `-rayIdR`. -/
def rayTrieR (Q : List (List (ℚ × ℕ) × ℕ × List I1TabTerm)) : WTrie :=
  WTrie.sum (fun p : List (ℚ × ℕ) × ℕ × List I1TabTerm => WTrie.sum (fun c : I1TabTerm =>
    WTrie.sum (fun q : ℚ × ℕ => WTrie.single (-(q.1 * ((c.1 : ℚ) / c.2.1)))
      (rayEnc q.2 p.2.1 c.2.2.2.2 c.2.2.1 0 [])) p.1) p.2.2) Q

theorem rayTrieL_eval (big : ℕ → Bool) (τ σ : ℕ → ℕ) (a b : ℚ) (top : Bool)
    (P : List (List (ℚ × ℕ) × List I1TabTerm)) (V Z : ℝ) :
    (rayTrieL big τ σ a b top P).eval (rayCode (rayHead V Z)) = rayIdL big τ σ a b top P V Z := by
  have e (x y S G : ℝ) : y * (x * S * G) = S * (y * x * G) := by ring
  have e' (A y x t : ℝ) : A * (y * x) * t = y * (A * x * t) := by ring
  simp only [rayTrieL, WTrie.eval_sum, WTrie.eval_single, rayIdL, rayTab, rayCode_enc]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [rayS_eq, rayG_eq, e, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [← mul_assoc, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [e', rayPoly, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  push_cast
  ring

theorem rayTrieR_eval (Q : List (List (ℚ × ℕ) × ℕ × List I1TabTerm))
    (h : (Q.all fun p => p.2.2.all fun c => c.2.2.2.1.isEmpty) = true) (V Z : ℝ) :
    (rayTrieR Q).eval (rayCode (rayHead V Z)) = -rayIdR Q V Z := by
  simp only [rayTrieR, WTrie.eval_sum, WTrie.eval_single, rayIdR, rayCode_enc]
  have en (x : ℝ) : -x = -1 * x := by ring
  rw [en, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [i1CorrSum, i1TabSum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have h1 : c.2.2.2.1 = [] := by simpa using List.all_eq_true.1 (List.all_eq_true.1 h p hp) c hc
  rw [rayPoly, h1]
  simp only [List.map_nil, mword_nil, mwordInf_nil, mul_one, pow_zero, ← List.sum_map_mul_right,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  push_cast
  ring

/-- **The identity on a ray.** Both hypotheses are decidable. -/
theorem rayId_eq {big : ℕ → Bool} {τ σ : ℕ → ℕ} {a b : ℚ} {top : Bool}
    {P : List (List (ℚ × ℕ) × List I1TabTerm)} {Q : List (List (ℚ × ℕ) × ℕ × List I1TabTerm)}
    (hQ : (Q.all fun p => p.2.2.all fun c => c.2.2.2.1.isEmpty) = true)
    (h : rayZero (WTrie.add (rayTrieL big τ σ a b top P) (rayTrieR Q)) = true) (V Z : ℝ) :
    rayIdL big τ σ a b top P V Z = rayIdR Q V Z := by
  have := rayZero_sound _ h (rayHead V Z)
  rw [WTrie.eval_add, rayTrieL_eval, rayTrieR_eval Q hQ] at this
  linarith

end QED.ThreeLoopE

end
