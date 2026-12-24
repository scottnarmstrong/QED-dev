/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngine
import QED.DimReg.OrthantFTC
import Mathlib.Tactic.FieldSimp

/-!
# Soundness of the letter engine

The arithmetic of `CPoly` is evaluation-additive and multiplicative, `CPoly.derivation` computes
derivatives along any family of atoms (`CPoly.hasDerivAt_eval`), the integral of `ibp k P` against
the weight of a block vanishes (`Block.integral_ibp`), and so a certificate that passes the
kernel check gives the value of its letter (`LetterCert.sound`).
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

theorem Mono.eval_nil (v : ℕ → ℝ) : Mono.eval [] v = 1 := rfl

theorem Mono.eval_cons (e : ℕ) (m : Mono) (v : ℕ → ℝ) :
    Mono.eval (e :: m) v = v 0 ^ e * Mono.eval m fun i => v (i + 1) := rfl

theorem Mono.eval_of_all : ∀ (m : Mono) (v : ℕ → ℝ), m.all (· == 0) = true → Mono.eval m v = 1
  | [], _, _ => rfl
  | e :: m, v, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [Mono.eval_cons, h.1, pow_zero, one_mul, Mono.eval_of_all m _ (by simpa using h.2)]

theorem Mono.eval_of_mcmp : ∀ (p q : Mono), mcmp p q = .eq → ∀ v, Mono.eval p v = Mono.eval q v
  | [], q, h, v => by
    unfold mcmp at h
    cases hq : q.all (· == 0)
    · simp [hq] at h
    · rw [Mono.eval_of_all q v hq]; rfl
  | a :: p, [], h, v => by
    unfold mcmp at h
    cases hq : (a :: p).all (· == 0)
    · simp [hq] at h
    · rw [Mono.eval_of_all _ v hq]; rfl
  | a :: p, b :: q, h, v => by
    unfold mcmp at h
    cases hc : natCmp a b <;> simp only [hc] at h
    · exact absurd h (by decide)
    · rw [Mono.eval_cons, Mono.eval_cons, eq_of_natCmp_eq hc, Mono.eval_of_mcmp p q h]
    · exact absurd h (by decide)

theorem Mono.eval_madd : ∀ (p q : Mono) (v : ℕ → ℝ),
    Mono.eval (madd p q) v = Mono.eval p v * Mono.eval q v
  | [], q, v => by simp [madd, Mono.eval_nil]
  | a :: p, [], v => by simp [madd, Mono.eval_nil]
  | a :: p, b :: q, v => by
    simp only [madd, Mono.eval_cons, Nat.add_eq, Mono.eval_madd p q, pow_add]
    ring

theorem Mono.eval_replicate (l : ℕ) (m : Mono) (v : ℕ → ℝ) :
    Mono.eval (List.replicate l 0 ++ m) v = Mono.eval m fun i => v (i + l) := by
  induction l generalizing v with
  | zero => rfl
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, Mono.eval_cons, pow_zero, one_mul, ih]
    congr 1

theorem Mono.eval_of_monoUses {l : List ℕ} {v v' : ℕ → ℝ} : ∀ (k : ℕ) (m : Mono),
    CPoly.monoUses l k m = true → (∀ i ∈ l, v i = v' i) →
      Mono.eval m (fun i => v (i + k)) = Mono.eval m fun i => v' (i + k)
  | _, [], _, _ => rfl
  | k, e :: m, h, hv => by
    simp only [CPoly.monoUses, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
      at h
    rw [Mono.eval_cons, Mono.eval_cons]
    have e1 := Mono.eval_of_monoUses (k + 1) m h.2 hv
    have e2 : (fun i => v (i + 1 + k)) = fun i => v (i + (k + 1)) := by funext i; congr 1; omega
    have e3 : (fun i => v' (i + 1 + k)) = fun i => v' (i + (k + 1)) := by funext i; congr 1; omega
    simp only [e2, e3, e1]
    rcases h.1 with h0 | h0
    · simp [h0]
    · simp [hv _ h0]

namespace CPoly

@[simp] theorem eval_nil (v : ℕ → ℝ) : eval [] v = 0 := rfl

@[simp] theorem eval_cons (t : Mono × ℤ) (P : CPoly) (v : ℕ → ℝ) :
    eval (t :: P) v = t.2 * t.1.eval v + eval P v := by
  simp [eval]

theorem eval_addCons (t : Mono × ℤ) (ts : CPoly) (rec : CPoly → CPoly) (v : ℕ → ℝ)
    (hrec : ∀ q, eval (rec q) v = eval ts v + eval q v) :
    ∀ q, eval (addCons t ts rec q) v = eval (t :: ts) v + eval q v
  | [] => by simp [addCons]
  | u :: us => by
    unfold addCons
    cases hc : mcmp t.1 u.1
    · simp only [eval_cons, hrec]
      ring
    · have e := Mono.eval_of_mcmp _ _ hc v
      dsimp only
      cases hz : intIsZero (Int.add t.2 u.2)
      · simp only [Bool.cond_false, eval_cons, hrec, Int.add_def, Int.cast_add, e]
        ring
      · have h0 := eq_zero_of_intIsZero hz
        simp only [Bool.cond_true, hrec, eval_cons, e]
        rw [Int.add_def] at h0
        have h1 : (t.2 : ℝ) + u.2 = 0 := by exact_mod_cast h0
        linear_combination (-(u.1.eval v)) * h1
    · simp only [eval_cons, eval_addCons t ts rec v hrec us]
      ring

theorem eval_add : ∀ (P Q : CPoly) (v : ℕ → ℝ), eval (add P Q) v = eval P v + eval Q v
  | [], Q, v => by simp [add]
  | t :: ts, Q, v => eval_addCons t ts (add ts) v (fun q => eval_add ts q v) Q

theorem eval_pairs (v : ℕ → ℝ) : ∀ ps : List CPoly,
    ((pairs ps).map fun P => eval P v).sum = (ps.map fun P => eval P v).sum
  | [] => rfl
  | [_] => rfl
  | P :: Q :: rest => by
    simp only [pairs, List.map_cons, List.sum_cons, eval_add, eval_pairs v rest]
    ring

theorem eval_sumTree (v : ℕ → ℝ) : ∀ (k : ℕ) (ps : List CPoly),
    eval (sumTree k ps) v = (ps.map fun P => eval P v).sum
  | 0, ps => by
    induction ps with
    | nil => rfl
    | cons P ps ih => simp [sumTree, eval_add, ← ih]
  | k + 1, [] => rfl
  | k + 1, [P] => by simp [sumTree]
  | k + 1, P :: Q :: rest => by
    simp only [sumTree]
    rw [eval_sumTree v k, eval_pairs]

theorem eval_sum (ps : List CPoly) (v : ℕ → ℝ) :
    eval (sum ps) v = (ps.map fun P => eval P v).sum :=
  eval_sumTree v _ ps

theorem eval_mulT (t : Mono × ℤ) (P : CPoly) (v : ℕ → ℝ) :
    eval (mulT t P) v = t.2 * t.1.eval v * eval P v := by
  induction P with
  | nil => simp [mulT]
  | cons u P ih =>
    simp only [mulT, List.map_cons, eval_cons, Int.mul_def, Int.cast_mul, Mono.eval_madd] at ih ⊢
    rw [ih]
    ring

theorem eval_mul (P Q : CPoly) (v : ℕ → ℝ) : eval (mul P Q) v = eval P v * eval Q v := by
  rw [mul, eval_sum, List.map_map]
  induction P with
  | nil => simp
  | cons t P ih => simp [eval_mulT, ih, add_mul]

theorem eval_smul (c : ℤ) (P : CPoly) (v : ℕ → ℝ) : eval (smul c P) v = c * eval P v := by
  induction P with
  | nil => simp [smul]
  | cons t P ih =>
    simp only [smul, List.map_cons, eval_cons, Int.mul_def, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_sub (P Q : CPoly) (v : ℕ → ℝ) : eval (sub P Q) v = eval P v - eval Q v := by
  simp [sub, eval_add, eval_smul]
  ring

theorem eval_eq_zero_of_allZero {P : CPoly} (h : allZero P = true) (v : ℕ → ℝ) :
    eval P v = 0 := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [allZero, List.all_cons, Bool.and_eq_true] at h
    simp [eq_zero_of_intIsZero h.1, ih h.2]

theorem eval_of_usesOnly {P : CPoly} {l : List ℕ} (h : usesOnly P l = true) {v v' : ℕ → ℝ}
    (hv : ∀ i ∈ l, v i = v' i) : eval P v = eval P v' := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [usesOnly, List.all_cons, Bool.and_eq_true] at h
    have e := Mono.eval_of_monoUses 0 t.1 h.1 hv
    simp only [add_zero] at e
    simp [e, ih h.2]

/-- Derivative of a monomial placed at the atoms `l, l + 1, …`. -/
theorem hasDerivAt_monoDer {V : ℝ → ℕ → ℝ} {D : ℕ → CPoly} {s t₀ : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => V t i) (s * eval (D i) (V t₀)) t₀) :
    ∀ (m : Mono) (l : ℕ), HasDerivAt (fun t => Mono.eval m fun i => V t (i + l))
      (s * eval (monoDer D l m) (V t₀)) t₀
  | [], l => by simpa [monoDer, Mono.eval_nil] using hasDerivAt_const t₀ (1 : ℝ)
  | e :: m, l => by
    have h1 := ((hv l).pow e).mul (hasDerivAt_monoDer hv m (l + 1))
    have e2 : ∀ t, (fun i => V t (i + 1 + l)) = fun i => V t (i + (l + 1)) := fun t => by
      funext i; congr 1; omega
    simp only [Mono.eval_cons, zero_add, e2]
    refine h1.congr_deriv ?_
    have e3 : ∀ i, i + 1 + l = i + (l + 1) := fun i => by omega
    simp only [monoDer, eval_add, eval_mulT, Mono.eval_replicate, Mono.eval_cons, zero_add,
      Mono.eval_nil, e3, Int.cast_one, one_mul, mul_one, Pi.pow_apply]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have : (e == 0) = false := by simpa using he.ne'
      simp only [this, Bool.cond_false, eval_mulT, Mono.eval_replicate, Mono.eval_cons, zero_add,
        e3, Int.cast_natCast]
      ring

/-- **Derivatives of polynomials in the atoms.** -/
theorem hasDerivAt_eval {V : ℝ → ℕ → ℝ} {D : ℕ → CPoly} {s t₀ : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => V t i) (s * eval (D i) (V t₀)) t₀) (P : CPoly) :
    HasDerivAt (fun t => eval P (V t)) (s * eval (derivation D P) (V t₀)) t₀ := by
  induction P with
  | nil => simpa [derivation, sum, sumTree] using hasDerivAt_const t₀ (0 : ℝ)
  | cons u P ih =>
    have h := (hasDerivAt_monoDer hv u.1 0).const_mul (u.2 : ℝ)
    simp only [add_zero] at h
    refine ((h.add ih).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [derivation, eval_sum, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
      simp only [Function.comp_def, eval_smul] at ih ⊢
      ring
    · exact .of_forall fun t => by simp

end CPoly

open CPoly

namespace Block

variable {T : Table} (S : Block T)

theorem pt_eq (x : Fin T.n → ℝ) : S.pt x = fun j => S.atom j x := rfl

theorem integrableOn (P : CPoly) :
    IntegrableOn (fun x => P.eval (S.pt x) * S.w x) (orth (Fin T.n)) := S.integrable P

/-- **Integration by parts** in one electron parameter. -/
theorem integral_ibp (P : CPoly) (k : Fin T.n) :
    ∫ x in orth (Fin T.n), (T.ibp k P).eval (S.pt x) * S.w x = 0 := by
  refine QED.DimReg.integral_posOrthant_eq_zero_of_hasDerivAt k
    (φ := fun x => x k * (P.eval (S.pt x) * S.w x)) (fun x hx => ?_) (S.integrableOn _) ?_
  · have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    have hv : ∀ i, HasDerivAt (fun t => (fun j => S.atom j (Function.update x k t)) i)
        ((x k)⁻¹ * eval (T.datom k i) ((fun t => fun j => S.atom j (Function.update x k t))
          (x k))) (x k) := fun i => by
      simpa only [Function.update_eq_self] using S.deriv_atom x hx k i
    have h2 := (hasDerivAt_id' (x k)).fun_mul ((hasDerivAt_eval hv P).fun_mul (S.deriv_w x hx k))
    simp only [Function.update_eq_self] at h2
    simp only [Function.update_self, pt_eq]
    refine h2.congr_deriv ?_
    simp only [Table.ibp, eval_add, eval_mul]
    field_simp
    ring
  · refine (S.integrableOn P).congr_fun (fun x hx => ?_) measurableSet_orth
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    simp [h0]

theorem integral_sum_ibp (ps : List (ℕ × CPoly)) (hp : ∀ p ∈ ps, p.1 < T.n) :
    ∫ x in orth (Fin T.n), (sum (ps.map fun p => T.ibp p.1 p.2)).eval (S.pt x) * S.w x = 0 := by
  induction ps with
  | nil => simp [sum, sumTree]
  | cons p ps ih =>
    have e : ∀ x, (sum ((p :: ps).map fun p => T.ibp p.1 p.2)).eval (S.pt x) * S.w x =
        (T.ibp p.1 p.2).eval (S.pt x) * S.w x +
          (sum (ps.map fun p => T.ibp p.1 p.2)).eval (S.pt x) * S.w x := fun x => by
      simp only [eval_sum, List.map_cons, List.sum_cons]
      ring
    simp only [e]
    rw [integral_add (S.integrableOn _) (S.integrableOn _),
      ih fun q hq => hp q (List.mem_cons_of_mem _ hq), add_zero]
    exact S.integral_ibp p.2 ⟨p.1, hp p List.mem_cons_self⟩

end Block

theorem eval_sum_zipWith_mul {v : ℕ → ℝ} : ∀ (ms rs : List CPoly), (∀ r ∈ rs, r.eval v = 0) →
    (sum (List.zipWith mul ms rs)).eval v = 0
  | [], _, _ => by simp [sum, sumTree]
  | _ :: _, [], _ => by simp [sum, sumTree]
  | m :: ms, r :: rs, h => by
    have e := eval_sum_zipWith_mul ms rs fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [eval_sum] at e ⊢
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_mul,
      h r List.mem_cons_self, mul_zero, zero_add]
    exact e

/-- **Soundness of letter certificates.** -/
theorem LetterCert.sound (T : Table) (C : LetterCert) : C.Sound T := by
  intro S h x₀ hx₀ hden
  simp only [LetterCert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hd⟩, hp⟩, hz⟩ := h
  refine ⟨S.integrableOn _, ?_⟩
  have hc : ∀ x ∈ orth (Fin T.n), ∀ i ∈ T.consts, S.pt x i = S.pt x₀ i :=
    fun x hx i hi => S.atom_const i hi x hx x₀ hx₀
  have hpt : ∀ x ∈ orth (Fin T.n), C.kDen.eval (S.pt x₀) * (C.data.eval (S.pt x) * S.w x) =
      C.kNum.eval (S.pt x₀) * (C.value.eval (S.pt x) * S.w x) +
        (sum (C.prim.map fun p => T.ibp p.1 p.2)).eval (S.pt x) * S.w x := fun x hx => by
    have e := eval_eq_zero_of_allZero hz (S.pt x)
    rw [eval_sub, eval_sub, eval_sub, eval_mul, eval_mul,
      eval_sum_zipWith_mul (v := S.pt x) _ _ fun r hr => S.rels_zero x hx r hr,
      eval_of_usesOnly hd (hc x hx), eval_of_usesOnly hn (hc x hx)] at e
    linear_combination S.w x * e
  have e : C.kDen.eval (S.pt x₀) * S.val C.data = C.kNum.eval (S.pt x₀) * S.val C.value := by
    rw [Block.val, Block.val, ← integral_const_mul, setIntegral_congr_fun measurableSet_orth hpt,
      integral_add ((S.integrableOn _).const_mul _) (S.integrableOn _), integral_const_mul,
      S.integral_sum_ibp _ hp, add_zero]
  field_simp
  linear_combination e

end QED.ThreeLoopE.Engine
