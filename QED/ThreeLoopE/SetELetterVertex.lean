/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound

/-!
# Letters of vertex blocks: the table of a two-loop block and certificates by lifting

A sharp vertex block has two loops and electron lines with loop momenta `q k = (q₀, q₁)`. With
`R` the inverse of the matrix of the quadratic form of the block, its atoms are
* `0`: the constant `δ = d / 2`;
* `1, 2, 3`: `R₀₀, R₀₁, R₁₁`;
* `4 + 2 k + s`: `x k * (R q k)ₛ`.

They are closed under `x k * ∂ₖ`, and `x k * ∂ₖ log U ^ (-δ) = -δ q k · (x k R q k)` (`vtxTable`).

The letter is the lift of the trace `V` of the block to higher powers of the lines. One step on the
line `k` from the power `n` is `P ↦ n P - ibp k P`, so a certificate consists of `V` and the list
of the steps (`liftCert`); the primitives are the partial lifts. `subst` with `vtxXR` writes a
polynomial in the atoms as one in `δ, R₀₀, R₀₁, R₁₁, x₀, x₁, …`, where it is compared with the
numerator of the family.
-/

@[expose] public section

namespace QED.ThreeLoopE.Engine

open QED.Algebra.IBPCert CPoly

/-! ### Substitution -/

/-- Substitution in the monomial `m` placed at the atoms `l, l + 1, …`. -/
def Mono.subst (σ : ℕ → CPoly) : ℕ → Mono → CPoly
  | _, [] => [([], 1)]
  | l, e :: m => (fun Q => Nat.rec Q (fun _ => mul (σ l)) e) (Mono.subst σ (l + 1) m)

/-- Substitution of the polynomial `σ i` for the atom `i`. -/
def CPoly.subst (σ : ℕ → CPoly) (P : CPoly) : CPoly :=
  CPoly.sum (P.map fun t => smul t.2 (t.1.subst σ 0))

theorem Mono.eval_subst (σ : ℕ → CPoly) (v : ℕ → ℝ) : ∀ (l : ℕ) (m : Mono),
    (Mono.subst σ l m).eval v = m.eval fun i => (σ (l + i)).eval v
  | l, [] => by simp [Mono.subst, Mono.eval_nil]
  | l, e :: m => by
    have h (Q : CPoly) : CPoly.eval (Nat.rec Q (fun _ => mul (σ l)) e) v =
        (σ l).eval v ^ e * Q.eval v := by
      induction e with
      | zero => simp
      | succ e ih => rw [CPoly.eval_mul, ih, pow_succ]; ring
    rw [Mono.subst, h, Mono.eval_subst σ v (l + 1) m, Mono.eval_cons]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The value of a substitution. -/
theorem CPoly.eval_subst (σ : ℕ → CPoly) (P : CPoly) (v : ℕ → ℝ) :
    (CPoly.subst σ P).eval v = P.eval fun i => (σ i).eval v := by
  rw [CPoly.subst, CPoly.eval_sum]
  induction P with
  | nil => simp
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons, CPoly.eval_cons, CPoly.eval_smul,
      Mono.eval_subst, Nat.zero_add] at ih ⊢
    rw [ih]

/-! ### The table of a vertex block -/

/-- The atom `i`. -/
def atomP (i : ℕ) : CPoly := [(List.replicate i 0 ++ [1], 1)]

/-- The entry `R s t`, for `s, t ≤ 1`. -/
def vtxR (s t : ℕ) : CPoly := atomP (1 + s + t)

/-- `q₀ A + q₁ B`. -/
def vtxLin (q : ℤ × ℤ) (A B : CPoly) : CPoly :=
  add (bif intIsZero q.1 then [] else smul q.1 A) (bif intIsZero q.2 then [] else smul q.2 B)

/-- The atom `x k * (R q k)ₛ`. -/
def vtxY (k s : ℕ) : CPoly := atomP (4 + 2 * k + s)

/-- `x k * ∂ₖ` of the atoms. -/
def vtxDatom (q : List (ℤ × ℤ)) (k i : ℕ) : CPoly :=
  let qk := q.getD k (0, 0)
  match i with
  | 0 => []
  | 1 => smul (-1) (mul (vtxY k 0) (vtxLin qk (vtxR 0 0) (vtxR 0 1)))
  | 2 => smul (-1) (mul (vtxY k 0) (vtxLin qk (vtxR 0 1) (vtxR 1 1)))
  | 3 => smul (-1) (mul (vtxY k 1) (vtxLin qk (vtxR 0 1) (vtxR 1 1)))
  | i + 4 =>
    let j := i / 2
    sub (bif j == k then vtxY k (i % 2) else [])
      (mul (vtxLin qk (vtxY j 0) (vtxY j 1)) (vtxY k (i % 2)))

/-- The table of the vertex block with the line momenta `q`. -/
def vtxTable (q : List (ℤ × ℤ)) : Table where
  n := q.length
  datom := vtxDatom q
  dlog k := smul (-1) (mul (atomP 0) (vtxLin (q.getD k (0, 0)) (vtxY k 0) (vtxY k 1)))
  rels := []
  consts := [0]

/-- The atoms in the variables `δ, R₀₀, R₀₁, R₁₁, x₀, x₁, …`. -/
def vtxXR (q : List (ℤ × ℤ)) (i : ℕ) : CPoly :=
  match i with
  | i + 4 => mul (atomP (4 + i / 2))
      (vtxLin (q.getD (i / 2) (0, 0)) (vtxR 0 (i % 2)) (vtxR 1 (i % 2)))
  | i => atomP i

/-! ### Certificates by lifting -/

/-- One step on the line `k` from the power `n`: `n` times the lift. -/
def liftStep (T : Table) (P : CPoly) (s : ℕ × ℕ) : CPoly := sub (smul s.2 P) (T.ibp s.1 P)

/-- The lift of `V` along the steps `(line, power)`. -/
def liftAll (T : Table) (V : CPoly) (l : List (ℕ × ℕ)) : CPoly := l.foldl (liftStep T) V

/-- The primitives: the partial lifts, with minus the product of the later powers. -/
def liftPrim (T : Table) : CPoly → List (ℕ × ℕ) → List (ℕ × CPoly)
  | _, [] => []
  | P, s :: l =>
    (s.1, smul (-((l.map Prod.snd).prod : ℕ)) P) :: liftPrim T (liftStep T P s) l

/-- The certificate of the lift of `V`. -/
def liftCert (T : Table) (V : CPoly) (l : List (ℕ × ℕ)) : LetterCert where
  data := liftAll T V l
  kNum := [([], ((l.map Prod.snd).prod : ℕ))]
  kDen := [([], 1)]
  value := V
  prim := liftPrim T V l
  mult := []

/-- The certificate of a sum of lifts: `l` lists factors, traces and steps. A block whose external
vertex is on several lines is such a sum. -/
def liftsCert (T : Table) (l : List (ℤ × CPoly × List (ℕ × ℕ))) : LetterCert where
  data := CPoly.sum (l.map fun p => smul p.1 (liftAll T p.2.1 p.2.2))
  kNum := [([], 1)]
  kDen := [([], 1)]
  value := CPoly.sum (l.map fun p => smul (p.1 * ((p.2.2.map Prod.snd).prod : ℕ)) p.2.1)
  prim := l.flatMap fun p => (liftPrim T p.2.1 p.2.2).map fun s => (s.1, smul p.1 s.2)
  mult := []

/-- Whether `c` times the lift of `V` is `c'` times `G`, in the variables of `vtxXR`. -/
def liftEq (q : List (ℤ × ℤ)) (V : CPoly) (l : List (ℕ × ℕ)) (c c' G : CPoly) : Bool :=
  allZero (sub (mul c (CPoly.subst (vtxXR q) (liftAll (vtxTable q) V l))) (mul c' G))

end QED.ThreeLoopE.Engine
