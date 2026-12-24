/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jLiftCheck
public import QED.Algebra.IBPCertSectorSound
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Soundness of the algebra of the Gaussian mean of f3j

The kernel functions of `QED/ThreeLoopE/SetEF3jLiftCheck.lean` compute with packed monomials. Here
their values at a point `x : Fin 9 → ℂ` are computed: `jStep` is multiplication minus a derivation.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-! ### Packed monomials -/

/-- The exponent of the variable `i` in a packed monomial. -/
@[expose] def jExpo (n : ℕ) (i : Fin 9) : ℕ := n / 32 ^ i.val % 32

/-- The value of a packed monomial. -/
@[expose] noncomputable def jW9 (x : Fin 9 → ℂ) (n : ℕ) : ℂ := ∏ i, x i ^ jExpo n i

/-- The packed monomial with exponents `a`. -/
@[expose] def jPack (a : Fin 9 → ℕ) : ℕ := ∑ i : Fin 9, a i * 32 ^ i.val

theorem jExpo_lt (n : ℕ) (i : Fin 9) : jExpo n i < 32 := Nat.mod_lt _ (by norm_num)

private theorem digits32 (a0 a1 a2 a3 a4 a5 a6 a7 a8 T : ℕ)
    (h0 : a0 < 32) (h1 : a1 < 32) (h2 : a2 < 32) (h3 : a3 < 32) (h4 : a4 < 32) (h5 : a5 < 32)
    (h6 : a6 < 32) (h7 : a7 < 32) (h8 : a8 < 32) {n : ℕ}
    (hn : n = a0 + a1 * 32 + a2 * 1024 + a3 * 32768 + a4 * 1048576 + a5 * 33554432 +
      a6 * 1073741824 + a7 * 34359738368 + a8 * 1099511627776 + 35184372088832 * T) :
    n % 32 = a0 ∧ n / 32 % 32 = a1 ∧ n / 1024 % 32 = a2 ∧ n / 32768 % 32 = a3 ∧
      n / 1048576 % 32 = a4 ∧ n / 33554432 % 32 = a5 ∧ n / 1073741824 % 32 = a6 ∧
      n / 34359738368 % 32 = a7 ∧ n / 1099511627776 % 32 = a8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem jPack_eq (a : Fin 9 → ℕ) : jPack a = a 0 + a 1 * 32 + a 2 * 1024 + a 3 * 32768 +
    a 4 * 1048576 + a 5 * 33554432 + a 6 * 1073741824 + a 7 * 34359738368 +
    a 8 * 1099511627776 := by
  rw [jPack, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  norm_num

theorem jExpo_pack (a : Fin 9 → ℕ) (h : ∀ i, a i < 32) (T : ℕ) (i : Fin 9) :
    jExpo (jPack a + 35184372088832 * T) i = a i := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := digits32 _ _ _ _ _ _ _ _ _ T (h 0) (h 1) (h 2)
    (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (congrArg (· + 35184372088832 * T) (jPack_eq a))
  unfold jExpo
  fin_cases i
  · simpa using d0
  all_goals simpa

theorem jPack_expo (n : ℕ) : n = jPack (jExpo n) + 35184372088832 * (n / 35184372088832) := by
  rw [jPack_eq]
  have e : ∀ i : Fin 9, jExpo n i = n / 32 ^ i.val % 32 := fun _ => rfl
  simp only [e]
  norm_num
  omega

/-- The value of a packed monomial with given digits. -/
theorem jW9_eq (x : Fin 9 → ℂ) {n : ℕ} (a : Fin 9 → ℕ) (h : ∀ i, a i < 32) (T : ℕ)
    (hn : n = jPack a + 35184372088832 * T) : jW9 x n = ∏ i, x i ^ a i := by
  subst hn
  simp only [jW9, jExpo_pack a h T]

theorem jPack_add (a b : Fin 9 → ℕ) : jPack (fun i => a i + b i) = jPack a + jPack b := by
  simp only [jPack, add_mul, Finset.sum_add_distrib]

/-- Packed monomials multiply by addition if the digits stay small. -/
theorem jW9_add (x : Fin 9 → ℂ) {n k : ℕ} (h : ∀ i, jExpo n i + jExpo k i < 32) :
    jW9 x (n + k) = jW9 x n * jW9 x k := by
  rw [jW9_eq x (fun i => jExpo n i + jExpo k i) h (n / 35184372088832 + k / 35184372088832)]
  · simp only [jW9, pow_add, Finset.prod_mul_distrib]
  · rw [jPack_add]
    have := jPack_expo n; have := jPack_expo k
    omega

@[simp] theorem jW9_zero (x : Fin 9 → ℂ) : jW9 x 0 = 1 := by simp [jW9, jExpo]

/-- The partial derivative of a packed monomial. -/
@[expose] noncomputable def jDW (x : Fin 9 → ℂ) (s : Fin 9) (n : ℕ) : ℂ :=
  (∏ i ∈ Finset.univ.erase s, x i ^ jExpo n i) * (jExpo n s * x s ^ (jExpo n s - 1))

/-- Lowering one digit. -/
theorem jW9_sub (x : Fin 9 → ℂ) (s : Fin 9) {n k : ℕ} (hs : jExpo n s ≠ 0)
    (h : ∀ i, jExpo n i + jExpo k i < 32) :
    (jExpo n s : ℂ) * jW9 x (n - 32 ^ s.val + k) = jDW x s n * jW9 x k := by
  let a : Fin 9 → ℕ := fun i => if i = s then jExpo n i - 1 else jExpo n i
  have ha : ∀ i, a i ≤ jExpo n i := fun i => by simp only [a]; split_ifs <;> omega
  have hp : jPack a + 32 ^ s.val = jPack (jExpo n) := by
    unfold jPack
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _
      (Finset.mem_univ s)]
    have e1 : ∑ i ∈ Finset.univ.erase s, a i * 32 ^ i.val =
        ∑ i ∈ Finset.univ.erase s, jExpo n i * 32 ^ i.val :=
      Finset.sum_congr rfl fun i hi => by simp only [a, ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [e1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs
    simp only [a, ite_eq_left, hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [jW9_eq x (fun i => a i + jExpo k i) (fun i => by have := ha i; have := h i; omega)
    (n / 35184372088832 + k / 35184372088832)]
  · simp only [pow_add, Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase _ (fun i => x i ^ a i) (Finset.mem_univ s)]
    have e1 : ∏ i ∈ Finset.univ.erase s, x i ^ a i =
        ∏ i ∈ Finset.univ.erase s, x i ^ jExpo n i :=
      Finset.prod_congr rfl fun i hi => by simp only [a, ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [e1]
    simp only [a, ite_eq_left, jDW, jW9]
    ring
  · rw [jPack_add]
    have := jPack_expo n; have := jPack_expo k
    omega

theorem jDig_eq (s : Fin 9) (n : ℕ) : jDig (5 * s.val) n = jExpo n s := by
  unfold jDig jExpo
  rw [show Nat.pow 2 (5 * s.val) = 32 ^ s.val by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; rfl]
  rfl

/-! ### Small digits -/

private theorem small_of_land {n : ℕ} (h : Nat.land n 0x108421084210 = 0) (i : Fin 9) :
    jExpo n i ≤ 15 := by
  have h1 : (n &&& 0x108421084210).testBit (5 * i.val + 4) = false := by
    rw [show n &&& 0x108421084210 = 0 from h, Nat.zero_testBit]
  have h2 : ∀ i : Fin 9, (0x108421084210 : ℕ).testBit (5 * i.val + 4) = true := by decide
  rw [Nat.testBit_and, h2 i, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at h1
  have h3 : n / 2 ^ (5 * i.val + 4) % 2 ≠ 1 := by simpa using h1
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul] at h3
  unfold jExpo
  norm_num at h3
  omega

theorem jOk_cons (t : ℕ × ℤ) (l : Ent) :
    jOk (t :: l) = (Nat.beq (Nat.land t.1 0x108421084210) 0 && jOk l) := rfl

theorem jOk_spec {l : Ent} (h : jOk l = true) : ∀ t ∈ l, ∀ i, jExpo t.1 i ≤ 15 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [jOk_cons, Bool.and_eq_true] at h
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact small_of_land (Nat.eq_of_beq_eq_true h.1)
    · exact ih h.2 t ht

/-! ### Values of the operations -/

theorem jSft_cons (k : ℕ) (c : ℤ) (t : ℕ × ℤ) (l : Ent) :
    jSft k c (t :: l) = (t.1 + k, t.2 * c) :: jSft k c l := rfl

/-- `Σ c · ∂_s (monomial)`. -/
@[expose] noncomputable def jDE (x : Fin 9 → ℂ) (s : Fin 9) (l : Ent) : ℂ :=
  Ent.eval (jDW x s) l

theorem eval_jSft (x : Fin 9 → ℂ) {k : ℕ} (hk : ∀ i, jExpo k i ≤ 15) (c : ℤ) {l : Ent}
    (hl : ∀ t ∈ l, ∀ i, jExpo t.1 i ≤ 15) :
    Ent.eval (jW9 x) (jSft k c l) = c * jW9 x k * Ent.eval (jW9 x) l := by
  induction l with
  | nil => simp [jSft]
  | cons t l ih =>
    rw [jSft_cons, Ent.eval_cons, Ent.eval_cons, ih fun u hu => hl u (by simp [hu]),
      jW9_add x fun i => by have := hl t (by simp) i; have := hk i; omega]
    push_cast; ring

theorem eval_jSft_zero (W : ℕ → ℂ) (c : ℤ) (l : Ent) :
    Ent.eval W (jSft 0 c l) = c * Ent.eval W l := by
  induction l with
  | nil => simp [jSft]
  | cons t l ih =>
    rw [jSft_cons, Ent.eval_cons, Ent.eval_cons, ih, add_zero]
    push_cast; ring

theorem jDrv_cons (s k : ℕ) (c : ℤ) (t : ℕ × ℤ) (l : Ent) :
    jDrv s k c (t :: l) = bif Nat.beq (jDig s t.1) 0 then jDrv s k c l else
      (t.1 - Nat.pow 2 s + k, t.2 * (-(jDig s t.1 : ℤ) * c)) :: jDrv s k c l := rfl

theorem eval_jDrv (x : Fin 9 → ℂ) (s : Fin 9) {k : ℕ} (hk : ∀ i, jExpo k i ≤ 15) (c : ℤ) {l : Ent}
    (hl : ∀ t ∈ l, ∀ i, jExpo t.1 i ≤ 15) :
    Ent.eval (jW9 x) (jDrv (5 * s.val) k c l) = -(c * jW9 x k) * jDE x s l := by
  induction l with
  | nil => simp [jDrv, jDE]
  | cons t l ih =>
    have ih' := ih fun u hu => hl u (by simp [hu])
    rw [jDrv_cons, jDig_eq]
    rcases Nat.eq_zero_or_pos (jExpo t.1 s) with h0 | h0
    · rw [h0]
      simp only [jDE, Ent.eval_cons] at ih' ⊢
      simp [ih', jDW, h0]
    · rw [show Nat.beq (jExpo t.1 s) 0 = false by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega]
      have h2 : Nat.pow 2 (5 * s.val) = 32 ^ s.val := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; rfl
      have h3 := jW9_sub x s (n := t.1) (k := k) (by omega) fun i => by
        have := hl t (by simp) i; have := hk i; omega
      simp only [Bool.cond_false, Ent.eval_cons, ih', h2, jDE]
      push_cast
      linear_combination (-(t.2 : ℂ) * c) * h3

/-! ### Operators -/

/-- The value of the operator data: the multiplication part. -/
@[expose] noncomputable def JOp.mulV (x : Fin 9 → ℂ) (d : ℤ) (o : JOp) : ℂ :=
  Ent.eval (jW9 x) o.mul + d * Ent.eval (jW9 x) o.muld

/-- The operator data have small digits and nine derivative parts, in order. -/
@[expose] noncomputable def JOp.good (o : JOp) : Bool :=
  jOk o.mul && jOk o.muld && o.der.all (fun e => jOk e.2) &&
    decide (o.der.map (·.1) = (List.finRange 9).map fun s : Fin 9 => 5 * s.val)

private theorem parts_mul (x : Fin 9 → ℂ) {P : Ent} (hP : ∀ t ∈ P, ∀ i, jExpo t.1 i ≤ 15)
    (r : List Ent) (m : Ent) (hm : ∀ t ∈ m, ∀ i, jExpo t.1 i ≤ 15) :
    ((List.rec (motive := fun _ => List Ent) r (fun t _ ih => jSft t.1 t.2 P :: ih) m).map
      (Ent.eval (jW9 x))).sum = Ent.eval (jW9 x) m * Ent.eval (jW9 x) P +
        (r.map (Ent.eval (jW9 x))).sum := by
  induction m with
  | nil => simp
  | cons t m ih =>
    simp only [List.map_cons, List.sum_cons, Ent.eval_cons]
    rw [ih fun u hu => hm u (by simp [hu]), eval_jSft x (hm t (by simp)) t.2 hP]
    ring

private theorem parts_der1 (x : Fin 9 → ℂ) {P : Ent} (hP : ∀ t ∈ P, ∀ i, jExpo t.1 i ≤ 15)
    (r : List Ent) (s : Fin 9) (m : Ent) (hm : ∀ t ∈ m, ∀ i, jExpo t.1 i ≤ 15) :
    ((List.rec (motive := fun _ => List Ent) r
      (fun t _ ih => jDrv (5 * s.val) t.1 t.2 P :: ih) m).map (Ent.eval (jW9 x))).sum =
        -(Ent.eval (jW9 x) m * jDE x s P) + (r.map (Ent.eval (jW9 x))).sum := by
  induction m with
  | nil => simp
  | cons t m ih =>
    simp only [List.map_cons, List.sum_cons, Ent.eval_cons]
    rw [ih fun u hu => hm u (by simp [hu]), eval_jDrv x s (hm t (by simp)) t.2 hP]
    ring

private theorem parts_der (x : Fin 9 → ℂ) {P : Ent} (hP : ∀ t ∈ P, ∀ i, jExpo t.1 i ≤ 15) :
    ∀ (L : List (ℕ × Ent)) (S : List (Fin 9)), (∀ e ∈ L, ∀ t ∈ e.2, ∀ i, jExpo t.1 i ≤ 15) →
      L.map (·.1) = S.map (fun s => 5 * s.val) →
      ((List.rec (motive := fun _ => List Ent) [] (fun e _ ih =>
        List.rec (motive := fun _ => List Ent) ih
          (fun t _ ih' => jDrv e.1 t.1 t.2 P :: ih') e.2) L).map (Ent.eval (jW9 x))).sum =
        -(List.zipWith (fun e s => Ent.eval (jW9 x) e.2 * jDE x s P) L S).sum
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | e :: L, s :: S, hL, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := parts_der x hP L S (fun e he => hL e (by simp [he])) h.2
    simp only [List.zipWith_cons_cons, List.sum_cons, h.1]
    rw [parts_der1 x hP _ s e.2 (hL e (by simp)), ih]
    ring

/-- The coefficient of the derivative in the variable `s`. -/
@[expose] noncomputable def JOp.derV (x : Fin 9 → ℂ) (o : JOp) (s : Fin 9) : ℂ :=
  Ent.eval (jW9 x) (o.der.getD s.val (0, [])).2

private theorem zip_sum {A : Type*} (f : A → Fin 9 → ℂ) (a0 : A) (L : List A) (hL : L.length = 9) :
    (List.zipWith f L (List.finRange 9)).sum = ∑ s : Fin 9, f (L.getD s.val a0) s := by
  obtain ⟨a, b, c, d, e, g, h, i, j, rfl⟩ : ∃ a b c d e g h i j,
      L = [a, b, c, d, e, g, h, i, j] := by
    match L, hL with
    | [a, b, c, d, e, g, h, i, j], _ => exact ⟨a, b, c, d, e, g, h, i, j, rfl⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

/-- **The value of a step.** -/
theorem eval_jStep (x : Fin 9 → ℂ) (d : ℤ) {o : JOp} (ho : o.good = true) {P Q : Ent}
    (h : jStep d o P = some Q) : Ent.eval (jW9 x) Q =
      o.mulV x d * Ent.eval (jW9 x) P - ∑ s, o.derV x s * jDE x s P := by
  simp only [JOp.good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
  cases hP : jOk P with
  | false => rw [jStep, hP] at h; simp at h
  | true =>
    rw [jStep, hP, Bool.cond_true, Option.some.injEq] at h
    have hP' := jOk_spec hP
    have hm : ∀ t ∈ rApp o.mul (jSft 0 d o.muld), ∀ i, jExpo t.1 i ≤ 15 := by
      have e : ∀ l : Ent, (∀ t ∈ l, ∀ i, jExpo t.1 i ≤ 15) →
          ∀ t ∈ jSft 0 d l, ∀ i, jExpo t.1 i ≤ 15 := by
        intro l
        induction l with
        | nil => simp [jSft]
        | cons u l ih =>
          intro hl t ht
          rw [jSft_cons, List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact hl u (by simp)
          · exact ih (fun v hv => hl v (by simp [hv])) t ht
      rw [rApp_eq]
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact jOk_spec h1 t ht
      · exact e _ (jOk_spec h2) t ht
    have hlen : o.der.length = 9 := by simpa using congrArg List.length h4
    rw [← h, Ent.eval_tree]
    unfold jParts
    rw [parts_mul x hP' _ _ hm, parts_der x hP' o.der (List.finRange 9)
      (fun e he => jOk_spec (h3 e he)) h4, zip_sum _ (0, []) _ hlen, rApp_eq]
    have e : Ent.eval (jW9 x) (o.mul ++ jSft 0 d o.muld) = o.mulV x d := by
      rw [JOp.mulV, ← eval_jSft_zero]
      simp [Ent.eval]
    rw [e]
    simp only [JOp.derV]
    ring

/-! ### Derivatives of packed polynomials along a curve -/

theorem hasDerivAt_jW9 {x : ℝ → Fin 9 → ℂ} {x' : Fin 9 → ℂ} {t : ℝ}
    (hx : ∀ s, HasDerivAt (fun u => x u s) (x' s) t) (n : ℕ) :
    HasDerivAt (fun u => jW9 (x u) n) (∑ s, x' s * jDW (x t) s n) t := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun s u => x u s ^ jExpo n s) fun s _ => (hx s).fun_pow (jExpo n s)
  refine h.congr_deriv (Finset.sum_congr rfl fun s _ => ?_)
  simp only [jDW, smul_eq_mul]; ring

theorem hasDerivAt_eval {x : ℝ → Fin 9 → ℂ} {x' : Fin 9 → ℂ} {t : ℝ}
    (hx : ∀ s, HasDerivAt (fun u => x u s) (x' s) t) (P : Ent) :
    HasDerivAt (fun u => Ent.eval (jW9 (x u)) P) (∑ s, x' s * jDE (x t) s P) t := by
  induction P with
  | nil => simpa [jDE] using hasDerivAt_const t (0 : ℂ)
  | cons e P ih =>
    simp only [Ent.eval_cons]
    have h := HasDerivAt.fun_add ((hasDerivAt_jW9 hx e.1).const_mul (e.2 : ℂ)) ih
    refine HasDerivAt.congr_deriv h ?_
    simp only [jDE, Ent.eval_cons, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

end QED.ThreeLoopE.SetEF3j
