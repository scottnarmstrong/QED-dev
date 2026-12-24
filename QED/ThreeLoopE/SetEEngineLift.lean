/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound

/-!
# Lifts of value numerators

`Table.lift k P = P - ibp k P` raises the power of the parameter `x k` by one: its integral
against the weight equals that of `P` (`Block.val_liftAll`), so a letter whose numerator is a lift
of a value numerator needs no certificate.

A lift can be computed in another table with the same weight, for instance in coordinates that
give fewer terms: a `DBlock` keeps only the derivatives of a block, and `DBlock.liftAll_transfer`
says that two tables that agree on `P` agree on its lifts.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

open CPoly

/-- One lift: `x k` times minus the derivative in `x k`, divided by the weight. -/
def Table.lift (T : Table) (k : ℕ) (P : CPoly) : CPoly := sub P (T.ibp k P)

/-- Lifts in the lines `ks`, the last one first. -/
def Table.liftAll (T : Table) (ks : List ℕ) (P : CPoly) : CPoly := ks.foldr T.lift P

/-- The same table with other derivatives and constants. -/
def Table.withD (T : Table) (datom : ℕ → ℕ → CPoly) (dlog : ℕ → CPoly) (consts : List ℕ) :
    Table := { T with datom := datom, dlog := dlog, rels := [], consts := consts }

namespace Block

variable {T : Table} (S : Block T)

theorem val_lift (P : CPoly) (k : Fin T.n) : S.val (T.lift k P) = S.val P := by
  have e : ∀ x, (T.lift k P).eval (S.pt x) * S.w x =
      P.eval (S.pt x) * S.w x - (T.ibp k P).eval (S.pt x) * S.w x := fun x => by
    rw [Table.lift, eval_sub]; ring
  rw [val, val]
  simp only [e]
  rw [integral_sub (S.integrableOn _) (S.integrableOn _), S.integral_ibp, sub_zero]

/-- **The value of a lift** is the value of the numerator. -/
theorem val_liftAll (P : CPoly) : ∀ ks : List ℕ, (∀ k ∈ ks, k < T.n) →
    S.val (T.liftAll ks P) = S.val P
  | [], _ => rfl
  | k :: ks, h => by
    rw [Table.liftAll, List.foldr_cons, ← Table.liftAll]
    rw [S.val_lift _ ⟨k, h k List.mem_cons_self⟩]
    exact val_liftAll P ks fun j hj => h j (List.mem_cons_of_mem _ hj)

end Block

/-- The derivatives of a block, without integrability: atoms and a positive weight. -/
structure DBlock (T : Table) where
  /-- The atoms as functions of the parameters. -/
  atom : ℕ → (Fin T.n → ℝ) → ℝ
  /-- The weight. -/
  w : (Fin T.n → ℝ) → ℝ
  w_pos : ∀ x ∈ orth (Fin T.n), 0 < w x
  deriv_atom : ∀ x ∈ orth (Fin T.n), ∀ (k : Fin T.n) (i : ℕ),
    HasDerivAt (fun t => atom i (Function.update x k t))
      ((x k)⁻¹ * (T.datom k i).eval fun j => atom j x) (x k)
  deriv_w : ∀ x ∈ orth (Fin T.n), ∀ k : Fin T.n,
    HasDerivAt (fun t => w (Function.update x k t))
      ((x k)⁻¹ * ((T.dlog k).eval fun j => atom j x) * w x) (x k)

namespace DBlock

variable {T : Table} (D : DBlock T)

/-- The atoms at a point. -/
def pt (x : Fin T.n → ℝ) : ℕ → ℝ := fun j => D.atom j x

theorem hasDerivAt_lift {x : Fin T.n → ℝ} (hx : x ∈ orth (Fin T.n)) (k : Fin T.n) (P : CPoly) :
    HasDerivAt (fun t => P.eval (D.pt (Function.update x k t)) * D.w (Function.update x k t))
      (-((x k)⁻¹ * (T.lift k P).eval (D.pt x) * D.w x)) (x k) := by
  have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
  have hv : ∀ i, HasDerivAt (fun t => (fun j => D.atom j (Function.update x k t)) i)
      ((x k)⁻¹ * eval (T.datom k i) ((fun t => fun j => D.atom j (Function.update x k t))
        (x k))) (x k) := fun i => by
    simpa only [Function.update_eq_self] using D.deriv_atom x hx k i
  have h2 := (hasDerivAt_eval hv P).fun_mul (D.deriv_w x hx k)
  simp only [Function.update_eq_self] at h2
  refine h2.congr_deriv ?_
  rw [show D.pt x = fun j => D.atom j x from rfl]
  simp only [Table.lift, Table.ibp, eval_sub, eval_add, eval_mul]
  ring

theorem update_mem {x : Fin T.n → ℝ} (hx : x ∈ orth (Fin T.n)) (k : Fin T.n) {t : ℝ}
    (ht : 0 < t) : Function.update x k t ∈ orth (Fin T.n) := by
  refine mem_orth.2 fun i => ?_
  by_cases h : i = k
  · subst h; simpa using ht
  · simpa [h] using mem_orth.1 hx i

/-- **Two tables with the same weight that agree on `P` agree on its lifts.** -/
theorem lift_transfer {da : ℕ → ℕ → CPoly} {dl : ℕ → CPoly} {cs : List ℕ}
    (D' : DBlock (T.withD da dl cs)) (hw : ∀ x ∈ orth (Fin T.n), D.w x = D'.w x)
    {P P' : CPoly} (hP : ∀ x ∈ orth (Fin T.n), P.eval (D.pt x) = P'.eval (D'.pt x))
    (k : Fin T.n) : ∀ x ∈ orth (Fin T.n),
      (T.lift k P).eval (D.pt x) = ((T.withD da dl cs).lift k P').eval (D'.pt x) := by
  intro x hx
  have h1 := D.hasDerivAt_lift hx k P
  have h2 := D'.hasDerivAt_lift (T := T.withD da dl cs) hx k P'
  have h3 : (fun t => P.eval (D.pt (Function.update x k t)) * D.w (Function.update x k t)) =ᶠ[
      nhds (x k)] fun t => P'.eval (D'.pt (Function.update x k t)) *
        D'.w (Function.update x k t) := by
    filter_upwards [Ioi_mem_nhds (mem_orth.1 hx k)] with t ht
    have hm := update_mem hx k ht
    rw [hP _ hm, hw _ hm]
    rfl
  have e := (h1.congr_of_eventuallyEq h3.symm).unique h2
  have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
  have hw0 := (D.w_pos x hx).ne'
  rw [← hw x hx] at e
  field_simp at e
  linarith

theorem liftAll_transfer {da : ℕ → ℕ → CPoly} {dl : ℕ → CPoly} {cs : List ℕ}
    (D' : DBlock (T.withD da dl cs)) (hw : ∀ x ∈ orth (Fin T.n), D.w x = D'.w x)
    {P P' : CPoly} (hP : ∀ x ∈ orth (Fin T.n), P.eval (D.pt x) = P'.eval (D'.pt x)) :
    ∀ ks : List ℕ, (∀ k ∈ ks, k < T.n) → ∀ x ∈ orth (Fin T.n),
      (T.liftAll ks P).eval (D.pt x) = ((T.withD da dl cs).liftAll ks P').eval (D'.pt x)
  | [], _ => hP
  | k :: ks, h => by
    simp only [Table.liftAll, List.foldr_cons]
    exact D.lift_transfer D' hw (liftAll_transfer D' hw hP ks fun j hj =>
      h j (List.mem_cons_of_mem _ hj)) ⟨k, h k List.mem_cons_self⟩

end DBlock

/-- The derivatives of a block with positive weight. -/
def Block.toD {T : Table} (S : Block T) (hw : ∀ x ∈ orth (Fin T.n), 0 < S.w x) : DBlock T where
  atom := S.atom
  w := S.w
  w_pos := hw
  deriv_atom := S.deriv_atom
  deriv_w := S.deriv_w

namespace CPoly

/-- The power of a polynomial. -/
def pow (P : CPoly) : ℕ → CPoly
  | 0 => [([], 1)]
  | e + 1 => mul P (pow P e)

/-- A monomial placed at the atoms `l, l + 1, …`, with the polynomial `σ i` put for atom `i`. -/
def monoSubst (σ : ℕ → CPoly) : ℕ → Mono → CPoly
  | _, [] => [([], 1)]
  | l, e :: m => mul (pow (σ l) e) (monoSubst σ (l + 1) m)

/-- Substitution of the polynomials `σ i` for the atoms. -/
def subst (P : CPoly) (σ : ℕ → CPoly) : CPoly := sum (P.map fun t => smul t.2 (monoSubst σ 0 t.1))

theorem eval_pow (P : CPoly) (v : ℕ → ℝ) : ∀ e, (pow P e).eval v = P.eval v ^ e
  | 0 => by simp [pow, Mono.eval_nil]
  | e + 1 => by rw [pow, eval_mul, eval_pow P v e, pow_succ']

theorem eval_monoSubst (σ : ℕ → CPoly) (v : ℕ → ℝ) : ∀ (m : Mono) (l : ℕ),
    (monoSubst σ l m).eval v = Mono.eval m fun i => (σ (i + l)).eval v
  | [], _ => by simp [monoSubst, Mono.eval_nil]
  | e :: m, l => by
    rw [monoSubst, eval_mul, eval_pow, eval_monoSubst σ v m, Mono.eval_cons, zero_add]
    congr 2
    funext i
    congr 2
    omega

theorem eval_subst (P : CPoly) (σ : ℕ → CPoly) (v : ℕ → ℝ) :
    (subst P σ).eval v = P.eval fun i => (σ i).eval v := by
  rw [subst, eval_sum, List.map_map]
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, eval_smul, eval_monoSubst, ih,
      eval_cons, add_zero]

end CPoly

end QED.ThreeLoopE.Engine
