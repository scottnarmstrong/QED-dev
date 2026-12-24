/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound
import Mathlib.Tactic.FieldSimp

/-!
# A fast check of letter certificates

`LetterCert.check` normalizes lists of terms; for a letter with thousands of terms this is too slow
in the kernel. `LetterCert.packedCheck` checks the same polynomial identity by evaluating it at one
point: the atom `i` is replaced by `2 ^ (bits * wᵢ)`, where `wᵢ` are the weights of the mixed radix
`rad`. An integer polynomial whose exponents are below `rad` and whose coefficients have absolute
sum below `2 ^ bits` is zero as soon as its value at this point is zero.

The value is not formed as one huge integer. It is kept as a list of pairs `(key, z)`, standing
for `Σ z * 2 ^ (bits * slots * key)`, sorted by `key`. The terms should be sorted, and the atoms
ordered, so that the last atoms (those with `wᵢ < slots`) are packed into the integers `z`;
soundness never depends on this.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

namespace Pack

/-- Parameters of the packed check. -/
structure Par where
  /-- Strict bounds of the exponents of the atoms in all products: the mixed radix. -/
  rad : List ℕ
  /-- Bounds of the exponents of the atoms in the large polynomials. -/
  big : List ℕ
  /-- Number of slots of one packed integer. -/
  slots : ℕ
  /-- Number of bits of one slot. -/
  bits : ℕ

/-- Product of the entries. -/
def lprod : List ℕ → ℕ
  | [] => 1
  | d :: D => Nat.mul d (lprod D)

/-- The weights of the mixed radix `D`: the weight of an entry is the product of the later ones. -/
def weights : List ℕ → List ℕ
  | [] => []
  | _ :: D => lprod D :: weights D

/-- The number `Σ mᵢ wᵢ` of a monomial. -/
def code : Mono → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | e :: m, w :: W => bif Nat.beq e 0 then code m W else Nat.add (Nat.mul e w) (code m W)

/-- `z * 2 ^ k`. -/
def shl : ℤ → ℕ → ℤ
  | .ofNat a, k => .ofNat (Nat.shiftLeft a k)
  | .negSucc a, k => .negSucc (Nat.sub (Nat.shiftLeft (Nat.succ a) k) 1)

/-- A packed polynomial: `(key, z)` stands for `z * 2 ^ (bits * (slots * key))`. -/
abbrev PPoly := List (ℕ × ℤ)

/-- Merge step (compare `CPoly.addCons`). -/
def addCons (t : ℕ × ℤ) (ts : PPoly) (rec : PPoly → PPoly) : PPoly → PPoly
  | [] => t :: ts
  | u :: us =>
    bif Nat.blt t.1 u.1 then t :: rec (u :: us)
    else bif Nat.beq t.1 u.1 then
      let c := Int.add t.2 u.2
      bif intIsZero c then rec us else (t.1, c) :: rec us
    else u :: addCons t ts rec us

/-- Sum of packed polynomials. -/
def add : PPoly → PPoly → PPoly
  | [], q => q
  | t :: ts, q => addCons t ts (add ts) q

/-- One round of pairwise sums. -/
def pairs : List PPoly → List PPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => add p q :: pairs rest

/-- Balanced sum: `fuel` rounds of pairwise sums, then a right fold. -/
def sumTree : ℕ → List PPoly → PPoly
  | 0, ps => ps.foldr add []
  | k + 1, ps =>
    match ps with
    | [] => []
    | [p] => p
    | p :: q :: rest => sumTree k (pairs (p :: q :: rest))

/-- Pieces of `n` entries (`fuel` of them, then the rest). -/
def pieces {α : Type} (n : ℕ) : ℕ → List α → List (List α)
  | 0, l => [l]
  | k + 1, l => bif l.isEmpty then [] else l.take n :: pieces n k (l.drop n)

/-- Put one more coded term in front of a packed polynomial. -/
def push (p : Par) (t : ℕ × ℤ) (r : PPoly) : PPoly :=
  let k := Nat.div t.1 p.slots
  let z := shl t.2 (Nat.mul p.bits (Nat.mod t.1 p.slots))
  match r with
  | [] => [(k, z)]
  | u :: r' => bif Nat.beq u.1 k then (k, Int.add z u.2) :: r' else (k, z) :: u :: r'

/-- The terms of `P` (`o = none`) or of its derivative in the atom `i` (`o = some i`), coded. -/
def coded (W : List ℕ) (o : Option ℕ) (P : CPoly) : List (ℕ × ℤ) :=
  match o with
  | none => P.map fun t => (code t.1 W, t.2)
  | some i => P.foldr (fun t r => bif Nat.beq (t.1.getD i 0) 0 then r else
      (Nat.sub (code t.1 W) (W.getD i 0), Int.mul (.ofNat (t.1.getD i 0)) t.2) :: r) []

/-- The packed form of `P` or of a derivative, made from pieces of 64 terms. -/
def pack (p : Par) (W : List ℕ) (o : Option ℕ) (P : CPoly) : PPoly :=
  sumTree 40 ((pieces 64 1000 P).map fun q => (coded W o q).foldr (push p) [])

/-- Product with one coded term. -/
def mulT (p : Par) (t : ℕ × ℤ) (Q : PPoly) : PPoly :=
  let k := Nat.div t.1 p.slots
  let s := Nat.mul p.bits (Nat.mod t.1 p.slots)
  Q.map fun u => (Nat.add k u.1, shl (Int.mul t.2 u.2) s)

/-- A sum of products: `(P, [(o, A), …])` stands for `Σ A * ∂ₒ P`, `∂ₒ` the derivative in the
atom `i` for `o = some i` and the identity for `o = none`. -/
abbrev Prods := List (CPoly × List (Option ℕ × CPoly))

/-- The products of one large polynomial, packed. -/
def products (p : Par) (W : List ℕ) (e : CPoly × List (Option ℕ × CPoly)) : List PPoly :=
  e.2.flatMap fun u =>
    let Q := pack p W u.1 e.1
    u.2.map fun t => mulT p (code t.1 W, t.2) Q

/-- Sum of the absolute values of the coefficients. -/
def norm1 (P : CPoly) : ℕ :=
  (pieces 64 1000 P).foldr
    (fun q s => Nat.add (q.foldr (fun t r => Nat.add (Int.natAbs t.2) r) 0) s) 0

/-- Every exponent is at most the bound. -/
def degLe : Mono → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: m, b :: B => bif Nat.ble e b then degLe m B else false

/-- The exponents plus `B` stay strictly below `D`. -/
def room : Mono → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | [], b :: B, d :: D => bif Nat.blt b d then room [] B D else false
  | e :: m, b :: B, d :: D => bif Nat.blt (Nat.add e b) d then room m B D else false
  | _, _, _ => false

/-- The factor by which a derivative can increase the sum of the coefficients. -/
def normFac (B : List ℕ) : Option ℕ → ℕ
  | none => 1
  | some i => B.getD i 0

/-- The size conditions: exponents below `rad`, sum of the coefficients below `2 ^ bits`. -/
def sizeOk (p : Par) (L : Prods) : Bool :=
  (L.all fun e => (e.1.all fun t => degLe t.1 p.big) &&
      e.2.all fun u => u.2.all fun t => room t.1 p.big p.rad) &&
    Nat.blt (L.foldr (fun e s => Nat.add (Nat.mul (norm1 e.1)
      (e.2.foldr (fun u r => Nat.add (Nat.mul (norm1 u.2) (normFac p.big u.1)) r) 0)) s) 0)
      (Nat.pow 2 p.bits)

/-- The fast check that a sum of products is the zero polynomial. -/
def isZero (p : Par) (L : Prods) : Bool :=
  let W := weights p.rad
  sizeOk p L && (sumTree 40 (L.flatMap (products p W))).all fun u => intIsZero u.2

end Pack

open Pack

/-- `kDen * data - kNum * value - Σ ibp - Σ mult * rel` as a sum of products, for a table with
`n` atoms. -/
def LetterCert.prods (n : ℕ) (T : Table) (C : LetterCert) : Prods :=
  (C.data, [(none, C.kDen)]) :: (C.value, [(none, CPoly.smul (-1) C.kNum)]) ::
    (C.prim.map fun q => (q.2, (none, ([], -1) :: CPoly.smul (-1) (T.dlog q.1)) ::
      (List.range n).flatMap fun i =>
        bif (T.datom q.1 i).isEmpty then [] else [(some i, CPoly.smul (-1) (T.datom q.1 i))])) ++
    List.zipWith (fun m r => (m, [(none, CPoly.smul (-1) r)])) C.mult T.rels

/-- The fast check of a certificate, for the same types as `LetterCert.check`. -/
def LetterCert.packedCheck (p : Par) (T : Table) (C : LetterCert) : Bool :=
  C.kNum.usesOnly T.consts && C.kDen.usesOnly T.consts && C.prim.all (fun q => q.1 < T.n) &&
    isZero p (C.prods p.rad.length T)

/-- **Soundness of the fast check** (statement): the conclusion of `LetterCert.Sound`, from
`packedCheck` with any parameters. -/
def LetterCert.PackedSound (p : Par) (T : Table) (C : LetterCert) : Prop :=
  ∀ S : Block T, C.packedCheck p T = true → ∀ x₀ ∈ orth (Fin T.n), C.kDen.eval (S.pt x₀) ≠ 0 →
    IntegrableOn (fun x => C.data.eval (S.pt x) * S.w x) (orth (Fin T.n)) ∧
      S.val C.data = C.kNum.eval (S.pt x₀) / C.kDen.eval (S.pt x₀) * S.val C.value

/-! ### An integer polynomial with small coefficients is determined by one value -/

namespace Pack

/-- Sum of the absolute values of the coefficients, as a plain sum. -/
def nrm {α : Type} (l : List (α × ℤ)) : ℕ := (l.map fun t => t.2.natAbs).sum

/-- The coefficient of exponent zero. -/
def coeff0 (l : List (ℕ × ℤ)) : ℤ := (l.map fun t => if t.1 = 0 then t.2 else 0).sum

/-- The terms of positive exponent, divided by the variable. -/
def divX : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (0, _) :: l => divX l
  | (n + 1, c) :: l => (n, c) :: divX l

theorem sum_eq_divX {R : Type} [CommRing R] (f : ℕ → R) : ∀ l : List (ℕ × ℤ),
    (l.map fun t => (t.2 : R) * f t.1).sum =
      coeff0 l * f 0 + ((divX l).map fun t => (t.2 : R) * f (t.1 + 1)).sum
  | [] => by simp [coeff0, divX]
  | (0, c) :: l => by
    have ih := sum_eq_divX f l
    simp only [coeff0, divX, List.map_cons, List.sum_cons, ite_true, Int.cast_add] at ih ⊢
    rw [ih]; ring
  | (n + 1, c) :: l => by
    have ih := sum_eq_divX f l
    simp only [coeff0, divX, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false, zero_add] at ih ⊢
    rw [ih]; ring

theorem nrm_divX : ∀ l : List (ℕ × ℤ), (coeff0 l).natAbs + nrm (divX l) ≤ nrm l
  | [] => by simp [coeff0, divX, nrm]
  | (0, c) :: l => by
    have ih := nrm_divX l
    simp only [coeff0, divX, nrm, List.map_cons, List.sum_cons, ite_true] at ih ⊢
    have := Int.natAbs_add_le c (l.map fun t => if t.1 = 0 then t.2 else 0).sum
    omega
  | (n + 1, c) :: l => by
    have ih := nrm_divX l
    simp only [coeff0, divX, nrm, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false, zero_add] at ih ⊢
    omega

theorem lt_of_mem_divX {N : ℕ} : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, t.1 < N + 1) → ∀ t ∈ divX l, t.1 < N
  | [], _, t, ht => by simp [divX] at ht
  | (0, c) :: l, h, t, ht => lt_of_mem_divX l (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht
  | (n + 1, c) :: l, h, t, ht => by
    simp only [divX, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := h (n + 1, c) List.mem_cons_self
      simpa using this
    · exact lt_of_mem_divX l (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht

/-- If the value at `B` vanishes and the absolute coefficients add up to less than `B`, then every
linear functional of the polynomial vanishes. -/
theorem sum_eq_zero_of_value {B : ℕ} : ∀ (N : ℕ) (l : List (ℕ × ℤ)), (∀ t ∈ l, t.1 < N) →
    nrm l < B → (l.map fun t => t.2 * (B : ℤ) ^ t.1).sum = 0 →
      ∀ h : ℕ → ℝ, (l.map fun t => (t.2 : ℝ) * h t.1).sum = 0
  | 0, [], _, _, _, _ => rfl
  | 0, t :: _, hN, _, _, _ => absurd (hN t List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hN, hB, h0, h => by
    have h1 := sum_eq_divX (R := ℤ) (fun n => (B : ℤ) ^ n) l
    simp only [Int.cast_id, pow_zero, mul_one] at h1
    have h2 : ((divX l).map fun t => t.2 * (B : ℤ) ^ (t.1 + 1)).sum =
        B * ((divX l).map fun t => t.2 * (B : ℤ) ^ t.1).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      ring
    rw [h0, h2] at h1
    have hn := nrm_divX l
    have hc : coeff0 l = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := B)
        ⟨-((divX l).map fun t => t.2 * (B : ℤ) ^ t.1).sum, by linear_combination -h1⟩ ?_
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (by omega : (coeff0 l).natAbs < B)
    have hB0 : (B : ℤ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
    rw [hc, zero_add] at h1
    have h3 := (mul_eq_zero.1 h1.symm).resolve_left hB0
    rw [sum_eq_divX, hc, Int.cast_zero, zero_mul, zero_add]
    exact sum_eq_zero_of_value N (divX l) (lt_of_mem_divX l hN) (by omega) h3 fun n => h (n + 1)

/-! ### The mixed radix -/

/-- The monomial has exponents below the radix. -/
def Fits : Mono → List ℕ → Prop
  | [], D => 0 < lprod D
  | _ :: _, [] => False
  | e :: m, d :: D => e < d ∧ Fits m D

/-- The value of the monomial with number `n`. -/
noncomputable def dig : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 1
  | _ :: D, v, n => v 0 ^ (n / lprod D) * dig D (fun i => v (i + 1)) (n % lprod D)

theorem code_cons (e w : ℕ) (m : Mono) (W : List ℕ) :
    code (e :: m) (w :: W) = e * w + code m W := by
  rw [code]
  cases he : Nat.beq e 0
  · simp
  · simp [Nat.eq_of_beq_eq_true he]

theorem dig_zero : ∀ (D : List ℕ) (v : ℕ → ℝ), dig D v 0 = 1
  | [], _ => rfl
  | _ :: D, v => by simp [dig, dig_zero D]

theorem code_lt : ∀ (m : Mono) (D : List ℕ), Fits m D → code m (weights D) < lprod D
  | [], _, h => h
  | _ :: _, [], h => h.elim
  | e :: m, d :: D, h => by
    have ih := code_lt m D h.2
    rw [weights, code_cons, lprod, Nat.mul_eq]
    calc e * lprod D + code m (weights D) < e * lprod D + lprod D := by omega
      _ = (e + 1) * lprod D := by ring
      _ ≤ d * lprod D := Nat.mul_le_mul_right _ h.1

theorem eval_eq_dig : ∀ (m : Mono) (D : List ℕ) (v : ℕ → ℝ), Fits m D →
    m.eval v = dig D v (code m (weights D))
  | [], D, v, _ => by simp [code, dig_zero, Mono.eval_nil]
  | _ :: _, [], _, h => h.elim
  | e :: m, d :: D, v, h => by
    have hl := code_lt m D h.2
    have h1 : (e * lprod D + code m (weights D)) / lprod D = e := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, zero_add]
    have h2 : (e * lprod D + code m (weights D)) % lprod D = code m (weights D) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    rw [weights, code_cons, dig, h1, h2, Mono.eval_cons, eval_eq_dig m D _ h.2]

/-- The point `2 ^ (K * wᵢ)`. -/
noncomputable def point (K : ℕ) (W : List ℕ) : ℕ → ℝ := fun i => 2 ^ (K * W.getD i 0)

theorem eval_point (K : ℕ) : ∀ (m : Mono) (W : List ℕ),
    m.eval (point K W) = 2 ^ (K * code m W)
  | [], W => by simp [code, Mono.eval_nil]
  | e :: m, [] => by
    have ih := eval_point K m []
    have h0 : code m [] = 0 := by cases m <;> rfl
    have h1 : (fun i => point K [] (i + 1)) = point K [] := by funext i; simp [point]
    rw [Mono.eval_cons, h1, ih, h0]
    simp [point, code]
  | e :: m, w :: W => by
    have h1 : (fun i => point K (w :: W) (i + 1)) = point K W := by funext i; simp [point]
    rw [Mono.eval_cons, h1, eval_point K m W, code_cons]
    simp only [point, List.getD_cons_zero]
    ring

/-- **One value decides.** -/
theorem eval_eq_zero_of_point {P : CPoly} {D : List ℕ} {K : ℕ} (hf : ∀ t ∈ P, Fits t.1 D)
    (hn : nrm P < 2 ^ K) (h0 : P.eval (point K (weights D)) = 0) (v : ℕ → ℝ) : P.eval v = 0 := by
  set l : List (ℕ × ℤ) := P.map fun t => (code t.1 (weights D), t.2) with hl
  have h1 : (l.map fun t => t.2 * ((2 ^ K : ℕ) : ℤ) ^ t.1).sum = 0 := by
    have : (((l.map fun t => t.2 * ((2 ^ K : ℕ) : ℤ) ^ t.1).sum : ℤ) : ℝ) = 0 := by
      rw [← h0, CPoly.eval, hl, Int.cast_list_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, eval_point]
      push_cast
      rw [pow_mul]
    exact_mod_cast this
  have h2 := sum_eq_zero_of_value (lprod D) l (fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact code_lt _ _ (hf u hu)) (by simpa [nrm, hl, Function.comp_def] using hn) h1 (dig D v)
  rw [← h2, CPoly.eval, hl, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply]
  rw [eval_eq_dig t.1 D v (hf t ht)]

/-! ### Derivatives in the atoms -/

open CPoly (monoDer derivation eval_nil eval_cons eval_add eval_mulT eval_smul eval_sum)

/-- Lower the exponent of the atom `i` by one. -/
def dec : ℕ → Mono → Mono
  | _, [] => []
  | 0, e :: m => (e - 1) :: m
  | i + 1, e :: m => e :: dec i m

/-- `P` or its derivative in one atom. -/
def der : Option ℕ → CPoly → CPoly
  | none, P => P
  | some _, [] => []
  | some i, t :: P => bif Nat.beq (t.1.getD i 0) 0 then der (some i) P else
      (dec i t.1, (t.1.getD i 0 : ℤ) * t.2) :: der (some i) P

/-- Value of the derivative of a monomial in the atom `i`. -/
noncomputable def dmono (i : ℕ) (m : Mono) (v : ℕ → ℝ) : ℝ :=
  (m.getD i 0 : ℝ) * (dec i m).eval v

theorem eval_der_some (i : ℕ) (v : ℕ → ℝ) : ∀ P : CPoly,
    (der (some i) P).eval v = (P.map fun t => (t.2 : ℝ) * dmono i t.1 v).sum
  | [] => rfl
  | t :: P => by
    have ih := eval_der_some i v P
    rw [der, List.map_cons, List.sum_cons, ← ih]
    cases h : Nat.beq (t.1.getD i 0) 0
    · simp only [Bool.cond_false, eval_cons, dmono]
      push_cast
      ring
    · simp only [Bool.cond_true, dmono, Nat.eq_of_beq_eq_true h, Nat.cast_zero, zero_mul, mul_zero,
        zero_add]

theorem eval_monoDer (D : ℕ → CPoly) (v : ℕ → ℝ) : ∀ (m : Mono) (l n : ℕ), m.length ≤ n →
    (monoDer D l m).eval v =
      ((List.range n).map fun i => (D (l + i)).eval v * dmono i m fun j => v (j + l)).sum
  | [], l, n, _ => by
    have h : ∀ i, dmono i [] (fun j => v (j + l)) = 0 := fun i => by simp [dmono]
    simp [monoDer, h]
  | e :: m, l, 0, h => by simp at h
  | e :: m, l, n + 1, h => by
    have ih := eval_monoDer D v m (l + 1) n (by simpa using h)
    have e3 : ∀ i, i + 1 + l = i + (l + 1) := fun i => by omega
    have e4 : ∀ i, l + (i + 1) = l + 1 + i := fun i => by omega
    have h0 : ∀ i, dmono (i + 1) (e :: m) (fun j => v (j + l)) =
        v l ^ e * dmono i m fun j => v (j + (l + 1)) := fun i => by
      simp only [dmono, dec, List.getD_cons_succ, Mono.eval_cons, zero_add, e3]
      ring
    have h1 : dmono 0 (e :: m) (fun j => v (j + l)) =
        e * (v l ^ (e - 1) * Mono.eval m fun j => v (j + (l + 1))) := by
      simp only [dmono, dec, List.getD_cons_zero, Mono.eval_cons, zero_add, e3]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have h2 : (List.range n).map ((fun i => (D (l + i)).eval v *
        dmono i (e :: m) fun j => v (j + l)) ∘ Nat.succ) = (List.range n).map fun i =>
          v l ^ e * ((D (l + 1 + i)).eval v * dmono i m fun j => v (j + (l + 1))) := by
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp_apply, Nat.succ_eq_add_one, h0, e4]
      ring
    rw [h2, h1, List.sum_map_mul_left, ← ih, add_zero]
    simp only [monoDer, eval_add, eval_mulT, Mono.eval_replicate, Mono.eval_cons, zero_add,
      Mono.eval_nil, Int.cast_one, one_mul, mul_one]
    congr 1
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have : (e == 0) = false := by simpa using he.ne'
      simp only [this, Bool.cond_false, eval_mulT, Mono.eval_replicate, Mono.eval_cons, zero_add,
        e3, Int.cast_natCast]
      ring

theorem eval_derivation (D : ℕ → CPoly) (v : ℕ → ℝ) (n : ℕ) : ∀ P : CPoly,
    (∀ t ∈ P, t.1.length ≤ n) → (derivation D P).eval v =
      ((List.range n).map fun i => (D i).eval v * (der (some i) P).eval v).sum
  | [], _ => by simp [derivation, CPoly.sum, CPoly.sumTree, der]
  | t :: P, h => by
    have ih := eval_derivation D v n P fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h1 := eval_monoDer D v t.1 0 n (h t List.mem_cons_self)
    simp only [derivation, eval_sum, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    simp only [Function.comp_def, eval_smul] at ih ⊢
    rw [ih, h1, ← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [eval_der_some, List.map_cons, List.sum_cons, zero_add, add_zero]
    ring

/-! ### The value of a packed polynomial -/

/-- The number for which a packed polynomial stands. -/
noncomputable def PPoly.val (p : Par) (Q : PPoly) : ℝ :=
  (Q.map fun u => (u.2 : ℝ) * 2 ^ (p.bits * (p.slots * u.1))).sum

@[simp] theorem val_nil (p : Par) : PPoly.val p [] = 0 := rfl

@[simp] theorem val_cons (p : Par) (u : ℕ × ℤ) (Q : PPoly) :
    PPoly.val p (u :: Q) = u.2 * 2 ^ (p.bits * (p.slots * u.1)) + PPoly.val p Q := by
  simp [PPoly.val]

theorem cast_shl (z : ℤ) (k : ℕ) : ((shl z k : ℤ) : ℝ) = z * 2 ^ k := by
  have h : shl z k = z * 2 ^ k := by
    have hs : ∀ a, Nat.shiftLeft a k = a * 2 ^ k := fun a => Nat.shiftLeft_eq a k
    cases z with
    | ofNat a =>
      change ((Nat.shiftLeft a k : ℕ) : ℤ) = (a : ℤ) * 2 ^ k
      rw [hs]
      push_cast
      rfl
    | negSucc a =>
      have h1 : 1 ≤ (a + 1) * 2 ^ k := Nat.succ_le_of_lt (by positivity)
      simp only [shl, Nat.succ_eq_add_one, hs, Nat.sub_eq]
      rw [Int.negSucc_eq, Int.negSucc_eq]
      push_cast [Nat.cast_sub h1]
      ring
  rw [h]
  push_cast
  rfl

theorem val_addCons (p : Par) (t : ℕ × ℤ) (ts : PPoly) (rec : PPoly → PPoly)
    (hrec : ∀ q, PPoly.val p (rec q) = PPoly.val p ts + PPoly.val p q) :
    ∀ q, PPoly.val p (addCons t ts rec q) = PPoly.val p (t :: ts) + PPoly.val p q
  | [] => by simp [addCons]
  | u :: us => by
    unfold addCons
    cases h1 : Nat.blt t.1 u.1
    · cases h2 : Nat.beq t.1 u.1
      · simp only [Bool.cond_false, val_cons, val_addCons p t ts rec hrec us]
        ring
      · have e := Nat.eq_of_beq_eq_true h2
        dsimp only [Bool.cond_false, Bool.cond_true]
        cases hz : intIsZero (Int.add t.2 u.2)
        · simp only [Bool.cond_false, val_cons, hrec, Int.add_def, Int.cast_add, e]
          ring
        · have h0 := eq_zero_of_intIsZero hz
          simp only [Bool.cond_true, hrec, val_cons, e]
          rw [Int.add_def] at h0
          have h1 : (t.2 : ℝ) + u.2 = 0 := by exact_mod_cast h0
          linear_combination (-(2 : ℝ) ^ (p.bits * (p.slots * u.1))) * h1
    · simp only [Bool.cond_true, val_cons, hrec]
      ring

theorem val_add (p : Par) : ∀ P Q : PPoly,
    PPoly.val p (Pack.add P Q) = PPoly.val p P + PPoly.val p Q
  | [], Q => by simp [Pack.add]
  | t :: ts, Q => val_addCons p t ts (Pack.add ts) (fun q => val_add p ts q) Q

theorem val_pairs (p : Par) : ∀ ps : List PPoly,
    ((Pack.pairs ps).map fun P => PPoly.val p P).sum = (ps.map fun P => PPoly.val p P).sum
  | [] => rfl
  | [_] => rfl
  | P :: Q :: rest => by
    simp only [Pack.pairs, List.map_cons, List.sum_cons, val_add, val_pairs p rest]
    ring

theorem val_sumTree (p : Par) : ∀ (k : ℕ) (ps : List PPoly),
    PPoly.val p (Pack.sumTree k ps) = (ps.map fun P => PPoly.val p P).sum
  | 0, ps => by
    induction ps with
    | nil => rfl
    | cons P ps ih => simp [Pack.sumTree, val_add, ← ih]
  | k + 1, [] => rfl
  | k + 1, [P] => by simp [Pack.sumTree]
  | k + 1, P :: Q :: rest => by
    simp only [Pack.sumTree]
    rw [val_sumTree p k, val_pairs]

theorem div_def (a b : ℕ) : Nat.div a b = a / b := rfl

theorem mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl

/-- The two parts of a coded exponent. -/
theorem two_pow_split (p : Par) (N k : ℕ) :
    (2 : ℝ) ^ (p.bits * (N % p.slots)) * 2 ^ (p.bits * (p.slots * (N / p.slots + k))) =
      2 ^ (p.bits * N) * 2 ^ (p.bits * (p.slots * k)) := by
  rw [← pow_add, ← pow_add]
  congr 1
  calc _ = p.bits * (p.slots * (N / p.slots) + N % p.slots) + p.bits * (p.slots * k) := by ring
    _ = _ := by rw [Nat.div_add_mod]

theorem val_push (p : Par) (t : ℕ × ℤ) (r : PPoly) :
    PPoly.val p (push p t r) = t.2 * 2 ^ (p.bits * t.1) + PPoly.val p r := by
  have h := two_pow_split p t.1 0
  simp only [add_zero, mul_zero, pow_zero, mul_one] at h
  have h0 : ((shl t.2 (p.bits * (t.1 % p.slots)) : ℤ) : ℝ) *
      2 ^ (p.bits * (p.slots * (t.1 / p.slots))) = t.2 * 2 ^ (p.bits * t.1) := by
    rw [cast_shl, mul_assoc, h]
  unfold push
  simp only [div_def, Nat.mul_eq, mod_def]
  cases r with
  | nil => simp [h0]
  | cons u r =>
    cases hk : Nat.beq u.1 (t.1 / p.slots)
    · simp [hk, h0]
    · have e := Nat.eq_of_beq_eq_true hk
      simp only [hk, Bool.cond_true, val_cons, Int.add_def, Int.cast_add]
      rw [e, add_mul, h0]
      ring

theorem val_foldr_push (p : Par) : ∀ l : List (ℕ × ℤ),
    PPoly.val p (l.foldr (push p) []) = (l.map fun t => (t.2 : ℝ) * 2 ^ (p.bits * t.1)).sum
  | [] => rfl
  | t :: l => by rw [List.foldr_cons, val_push, val_foldr_push p l, List.map_cons, List.sum_cons]

theorem flatten_pieces {α : Type} (n : ℕ) : ∀ (k : ℕ) (l : List α), (pieces n k l).flatten = l
  | 0, l => by simp [pieces]
  | k + 1, l => by
    rw [pieces]
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [List.isEmpty_cons, Bool.cond_false, List.flatten_cons, flatten_pieces n k,
        List.take_append_drop]

theorem code_dec : ∀ (i : ℕ) (m : Mono) (W : List ℕ), m.getD i 0 ≠ 0 →
    code (dec i m) W + W.getD i 0 = code m W
  | i, [], W, h => by simp at h
  | i, e :: m, [], _ => by cases i <;> simp [dec, code]
  | 0, e :: m, w :: W, h => by
    simp only [List.getD_cons_zero] at h
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp only [dec, code_cons, List.getD_cons_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  | i + 1, e :: m, w :: W, h => by
    have ih := code_dec i m W (by simpa using h)
    simp only [dec, code_cons, List.getD_cons_succ, ← ih]
    ring

theorem sum_coded (K : ℕ) (W : List ℕ) (o : Option ℕ) (P : CPoly) :
    ((coded W o P).map fun t => (t.2 : ℝ) * 2 ^ (K * t.1)).sum =
      (der o P).eval (point K W) := by
  cases o with
  | none =>
    simp only [coded, der, CPoly.eval, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [eval_point]
  | some i =>
    induction P with
    | nil => rfl
    | cons t P ih =>
      simp only [coded, List.foldr_cons, der] at ih ⊢
      cases h : Nat.beq (t.1.getD i 0) 0
      · have h1 := code_dec i t.1 W (Nat.ne_of_beq_eq_false h)
        have h2 : (code t.1 W).sub (W.getD i 0) = code (dec i t.1) W := by
          rw [Nat.sub_eq]; omega
        rw [Bool.cond_false, Bool.cond_false, List.map_cons, List.sum_cons, eval_cons, ih, h2,
          eval_point]
        rfl
      · simp only [Bool.cond_true, ih]

theorem coded_append (W : List ℕ) (o : Option ℕ) (P Q : CPoly) :
    coded W o (P ++ Q) = coded W o P ++ coded W o Q := by
  cases o with
  | none => simp [coded]
  | some i =>
    induction P with
    | nil => rfl
    | cons t P ih =>
      simp only [coded, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih]
      cases Nat.beq (t.1.getD i 0) 0 <;> rfl

theorem val_pack (p : Par) (W : List ℕ) (o : Option ℕ) (P : CPoly) :
    PPoly.val p (pack p W o P) = (der o P).eval (point p.bits W) := by
  rw [pack, val_sumTree, List.map_map]
  have h : ∀ ps : List CPoly, (ps.map ((fun P => PPoly.val p P) ∘ fun q =>
      (coded W o q).foldr (push p) [])).sum = (der o ps.flatten).eval (point p.bits W) := by
    intro ps
    rw [← sum_coded]
    induction ps with
    | nil => cases o <;> rfl
    | cons q ps ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, coded_append, List.map_append,
        List.sum_append, Function.comp_apply, val_foldr_push]
  rw [h, flatten_pieces]

theorem val_mulT (p : Par) (t : ℕ × ℤ) (Q : PPoly) :
    PPoly.val p (Pack.mulT p t Q) = t.2 * 2 ^ (p.bits * t.1) * PPoly.val p Q := by
  induction Q with
  | nil => simp [Pack.mulT]
  | cons u Q ih =>
    have h := two_pow_split p t.1 u.1
    simp only [Pack.mulT, List.map_cons, val_cons, div_def, Nat.mul_eq, mod_def,
      Nat.add_eq, cast_shl, Int.mul_def, Int.cast_mul] at ih ⊢
    rw [ih]
    linear_combination (t.2 : ℝ) * u.2 * h

/-- Value of a sum of products. -/
noncomputable def Prods.eval (L : Prods) (v : ℕ → ℝ) : ℝ :=
  (L.map fun e => (e.2.map fun u => u.2.eval v * (der u.1 e.1).eval v).sum).sum

theorem val_products (p : Par) (W : List ℕ) (e : CPoly × List (Option ℕ × CPoly)) :
    ((products p W e).map fun P => PPoly.val p P).sum =
      (e.2.map fun u => u.2.eval (point p.bits W) * (der u.1 e.1).eval (point p.bits W)).sum := by
  rw [products]
  induction e.2 with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [List.map_map, CPoly.eval, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, val_mulT, val_pack, eval_point]

/-! ### Sizes -/

/-- All terms of a sum of products, not collected. -/
def terms (L : Prods) : CPoly :=
  L.flatMap fun e => e.2.flatMap fun u => u.2.flatMap fun t => CPoly.mulT t (der u.1 e.1)

theorem eval_append (P Q : CPoly) (v : ℕ → ℝ) : (P ++ Q).eval v = P.eval v + Q.eval v := by
  simp [CPoly.eval]

theorem eval_flatMap {α : Type} (l : List α) (f : α → CPoly) (v : ℕ → ℝ) :
    CPoly.eval (l.flatMap f) v = (l.map fun a => (f a).eval v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

theorem eval_terms (L : Prods) (v : ℕ → ℝ) : (terms L).eval v = L.eval v := by
  simp only [terms, eval_flatMap, Prods.eval, eval_mulT, List.sum_map_mul_right]
  rfl

theorem nrm_append {α : Type} (P Q : List (α × ℤ)) : nrm (P ++ Q) = nrm P + nrm Q := by
  simp [nrm]

theorem nrm_flatMap {α β : Type} (l : List α) (f : α → List (β × ℤ)) :
    nrm (l.flatMap f) = (l.map fun a => nrm (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, nrm_append, ih, List.map_cons, List.sum_cons]

theorem nrm_mulT (t : Mono × ℤ) (P : CPoly) : nrm (CPoly.mulT t P) = t.2.natAbs * nrm P := by
  simp [nrm, CPoly.mulT, Function.comp_def, Int.natAbs_mul, List.sum_map_mul_left]

theorem norm1_eq (P : CPoly) : norm1 P = nrm P := by
  have h1 : ∀ q : CPoly, q.foldr (fun t r => Nat.add (Int.natAbs t.2) r) 0 = nrm q := fun q => by
    induction q with
    | nil => rfl
    | cons t q ih => rw [List.foldr_cons, ih]; simp [nrm]
  have h2 : ∀ ps : List CPoly, ps.foldr (fun q s =>
      Nat.add (q.foldr (fun t r => Nat.add (Int.natAbs t.2) r) 0) s) 0 = nrm ps.flatten := by
    intro ps
    induction ps with
    | nil => rfl
    | cons q ps ih => rw [List.foldr_cons, ih, h1, List.flatten_cons, nrm_append, Nat.add_eq]
  rw [norm1, h2, flatten_pieces]

theorem getD_le_of_degLe : ∀ (m : Mono) (B : List ℕ) (i : ℕ), degLe m B = true →
    m.getD i 0 ≤ B.getD i 0
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [degLe] at h
  | e :: m, b :: B, i, h => by
    rw [degLe] at h
    cases hb : Nat.ble e b
    · simp [hb] at h
    · rw [hb, Bool.cond_true] at h
      cases i with
      | zero => simpa using Nat.le_of_ble_eq_true hb
      | succ i => simpa using getD_le_of_degLe m B i h

theorem length_le_of_degLe : ∀ (m : Mono) (B : List ℕ), degLe m B = true → m.length ≤ B.length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [degLe] at h
  | e :: m, b :: B, h => by
    rw [degLe] at h
    cases hb : Nat.ble e b
    · simp [hb] at h
    · rw [hb, Bool.cond_true] at h
      simpa using length_le_of_degLe m B h

theorem degLe_dec : ∀ (i : ℕ) (m : Mono) (B : List ℕ), degLe m B = true → degLe (dec i m) B = true
  | i, [], _, _ => by cases i <;> rfl
  | _, _ :: _, [], h => by simp [degLe] at h
  | i, e :: m, b :: B, h => by
    rw [degLe] at h
    cases hb : Nat.ble e b
    · simp [hb] at h
    · rw [hb, Bool.cond_true] at h
      cases i with
      | zero =>
        have : Nat.ble (e - 1) b = true :=
          Nat.ble_eq_true_of_le ((Nat.sub_le e 1).trans (Nat.le_of_ble_eq_true hb))
        rw [dec, degLe, this, Bool.cond_true, h]
      | succ i => rw [dec, degLe, hb, Bool.cond_true, degLe_dec i m B h]

theorem degLe_der {B : List ℕ} (o : Option ℕ) : ∀ P : CPoly, (∀ t ∈ P, degLe t.1 B = true) →
    ∀ t ∈ der o P, degLe t.1 B = true := by
  cases o with
  | none => exact fun P h t ht => h t (by simpa only [der] using ht)
  | some i =>
    intro P h
    induction P with
    | nil => simp [der]
    | cons u P ih =>
      have ih' := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
      intro t ht
      rw [der] at ht
      cases hb : Nat.beq (u.1.getD i 0) 0
      · rw [hb, Bool.cond_false, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact degLe_dec i _ B (h u List.mem_cons_self)
        · exact ih' t ht
      · rw [hb, Bool.cond_true] at ht
        exact ih' t ht

theorem nrm_der {B : List ℕ} (o : Option ℕ) (P : CPoly) (h : ∀ t ∈ P, degLe t.1 B = true) :
    nrm (der o P) ≤ nrm P * normFac B o := by
  cases o with
  | none => simp [der, normFac]
  | some i =>
    induction P with
    | nil => simp [der, nrm]
    | cons u P ih =>
      have ih' := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
      have h1 : nrm (u :: P) = u.2.natAbs + nrm P := by simp [nrm]
      have h2 := getD_le_of_degLe u.1 B i (h u List.mem_cons_self)
      rw [der, h1, add_mul]
      cases hb : Nat.beq (u.1.getD i 0) 0
      · have h3 : nrm ((dec i u.1, (u.1.getD i 0 : ℤ) * u.2) :: der (some i) P) =
            u.1.getD i 0 * u.2.natAbs + nrm (der (some i) P) := by
          simp [nrm, Int.natAbs_mul]
        rw [Bool.cond_false, h3, mul_comm (u.1.getD i 0)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) ih'
      · rw [Bool.cond_true]
        exact ih'.trans (Nat.le_add_left _ _)

theorem lprod_pos_of_room : ∀ B D : List ℕ, room [] B D = true → 0 < lprod D
  | [], [], _ => Nat.one_pos
  | [], _ :: _, h => by simp [room] at h
  | _ :: _, [], h => by simp [room] at h
  | b :: B, d :: D, h => by
    rw [room] at h
    cases hb : Nat.blt b d
    · simp [hb] at h
    · rw [hb, Bool.cond_true] at h
      have h1 := Nat.lt_of_lt_of_le (Nat.succ_pos b) (Nat.le_of_ble_eq_true hb)
      exact Nat.mul_pos h1 (lprod_pos_of_room B D h)

theorem fits_of_degLe : ∀ (q : Mono) (B D : List ℕ), room [] B D = true → degLe q B = true →
    Fits q D
  | [], B, D, h, _ => lprod_pos_of_room B D h
  | _ :: _, [], _, _, hq => by simp [degLe] at hq
  | _ :: _, _ :: _, [], h, _ => by simp [room] at h
  | e :: q, b :: B, d :: D, h, hq => by
    rw [room] at h
    rw [degLe] at hq
    cases hb : Nat.blt b d
    · simp [hb] at h
    · cases he : Nat.ble e b
      · simp [he] at hq
      · rw [hb, Bool.cond_true] at h
        rw [he, Bool.cond_true] at hq
        exact ⟨(Nat.le_of_ble_eq_true he).trans_lt (Nat.le_of_ble_eq_true hb),
          fits_of_degLe q B D h hq⟩

theorem room_nil_of_room : ∀ (m : Mono) (B D : List ℕ), room m B D = true → room [] B D = true
  | [], _, _, h => h
  | _ :: _, [], [], h => by simp [room] at h
  | _ :: _, [], _ :: _, h => by simp [room] at h
  | _ :: _, _ :: _, [], h => by simp [room] at h
  | e :: m, b :: B, d :: D, h => by
    rw [room] at h
    cases hb : Nat.blt (Nat.add e b) d
    · rw [hb, Bool.cond_false] at h
      exact absurd h Bool.false_ne_true
    · rw [hb, Bool.cond_true] at h
      have h1 : e + b < d := Nat.le_of_ble_eq_true hb
      have h2 : Nat.blt b d = true := Nat.ble_eq_true_of_le (by omega : b + 1 ≤ d)
      rw [room, h2, Bool.cond_true]
      exact room_nil_of_room m B D h

theorem fits_madd : ∀ (m q : Mono) (B D : List ℕ), room m B D = true → degLe q B = true →
    Fits (madd m q) D
  | [], q, B, D, h, hq => fits_of_degLe q B D h hq
  | _ :: _, _, [], [], h, _ => by simp [room] at h
  | _ :: _, _, [], _ :: _, h, _ => by simp [room] at h
  | _ :: _, _, _ :: _, [], h, _ => by simp [room] at h
  | e :: m, q, b :: B, d :: D, h, hq => by
    rw [room] at h
    cases hb : Nat.blt (Nat.add e b) d
    · rw [hb, Bool.cond_false] at h
      exact absurd h Bool.false_ne_true
    · rw [hb, Bool.cond_true] at h
      have h1 : e + b < d := Nat.le_of_ble_eq_true hb
      cases q with
      | nil =>
        have h2 := fits_madd m [] B D h (by cases B <;> rfl)
        have h3 : madd m [] = m := by cases m <;> rfl
        rw [h3] at h2
        exact ⟨by omega, h2⟩
      | cons f q =>
        rw [degLe] at hq
        cases hf : Nat.ble f b
        · simp [hf] at hq
        · rw [hf, Bool.cond_true] at hq
          have h2 : f ≤ b := Nat.le_of_ble_eq_true hf
          exact ⟨by rw [Nat.add_eq]; omega, fits_madd m q B D h hq⟩

theorem sizeOk_sound {p : Par} {L : Prods} (h : sizeOk p L = true) :
    (∀ t ∈ terms L, Fits t.1 p.rad) ∧ nrm (terms L) < 2 ^ p.bits := by
  simp only [sizeOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [terms, List.mem_flatMap, CPoly.mulT, List.mem_map] at ht
    obtain ⟨e, he, u, hu, a, ha, b, hb, rfl⟩ := ht
    exact fits_madd a.1 b.1 p.big p.rad ((h1 e he).2 u hu a ha)
      (degLe_der u.1 e.1 (h1 e he).1 b hb)
  · refine lt_of_le_of_lt ?_ (Nat.le_of_ble_eq_true h2)
    clear h2
    induction L with
    | nil => simp [terms, nrm]
    | cons e L ih =>
      have ih' := ih fun e' he' => h1 e' (List.mem_cons_of_mem _ he')
      have hd := (h1 e List.mem_cons_self).1
      rw [terms, List.flatMap_cons, nrm_append, List.foldr_cons, Nat.add_eq, Nat.mul_eq, norm1_eq]
      refine Nat.add_le_add ?_ ih'
      clear ih ih' h1
      induction e.2 with
      | nil => simp [nrm]
      | cons u us ih =>
        rw [List.flatMap_cons, nrm_append, List.foldr_cons, Nat.add_eq, Nat.mul_eq, norm1_eq,
          mul_add]
        refine Nat.add_le_add ?_ ih
        rw [nrm_flatMap]
        simp only [nrm_mulT, List.sum_map_mul_right]
        calc (u.2.map fun t => t.2.natAbs).sum * nrm (der u.1 e.1)
            ≤ nrm u.2 * (nrm e.1 * normFac p.big u.1) := Nat.mul_le_mul_left _ (nrm_der u.1 e.1 hd)
          _ = _ := by ring

/-- **Soundness of the zero test.** -/
theorem isZero_sound {p : Par} {L : Prods} (h : isZero p L = true) (v : ℕ → ℝ) : L.eval v = 0 := by
  simp only [isZero, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hf, hn⟩ := sizeOk_sound h1
  rw [← eval_terms]
  refine eval_eq_zero_of_point hf hn ?_ v
  have h3 : ∀ Q : PPoly, (Q.all fun u => intIsZero u.2) = true → PPoly.val p Q = 0 := fun Q hQ => by
    induction Q with
    | nil => rfl
    | cons u Q ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hQ
      simp [eq_zero_of_intIsZero hQ.1, ih hQ.2]
  have h4 := h3 _ h2
  rw [val_sumTree] at h4
  rw [eval_terms, ← h4, Prods.eval]
  clear h1 h2 h4 hf hn
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append,
      val_products]

end Pack

open CPoly in
/-- The value of an integration by parts, through the derivatives in the atoms. -/
theorem Table.eval_ibp (T : Table) (k n : ℕ) (P : CPoly) (v : ℕ → ℝ)
    (h : ∀ t ∈ P, t.1.length ≤ n) : (T.ibp k P).eval v = P.eval v +
      ((List.range n).map fun i => (T.datom k i).eval v * (der (some i) P).eval v).sum +
        (T.dlog k).eval v * P.eval v := by
  rw [Table.ibp, eval_add, eval_add, eval_mul, eval_derivation _ v n P h]

theorem Pack.Prods.eval_cons (e : CPoly × List (Option ℕ × CPoly)) (L : Prods) (v : ℕ → ℝ) :
    Prods.eval (e :: L) v = (e.2.map fun u => u.2.eval v * (der u.1 e.1).eval v).sum +
      Prods.eval L v := by
  simp [Prods.eval]

theorem Pack.Prods.eval_append (L L' : Prods) (v : ℕ → ℝ) :
    Prods.eval (L ++ L') v = Prods.eval L v + Prods.eval L' v := by
  simp [Prods.eval]

open CPoly in
/-- The value of `LetterCert.prods`. -/
theorem LetterCert.eval_prods (n : ℕ) (T : Table) (C : LetterCert) (v : ℕ → ℝ)
    (h : ∀ q ∈ C.prim, ∀ t ∈ q.2, t.1.length ≤ n) : (C.prods n T).eval v =
      C.kDen.eval v * C.data.eval v - C.kNum.eval v * C.value.eval v -
        (CPoly.sum (C.prim.map fun q => T.ibp q.1 q.2)).eval v -
          (CPoly.sum (List.zipWith mul C.mult T.rels)).eval v := by
  have h1 : ∀ q ∈ C.prim, (((none, ([], -1) :: CPoly.smul (-1) (T.dlog q.1)) ::
      (List.range n).flatMap fun i => bif (T.datom q.1 i).isEmpty then [] else
        [(some i, CPoly.smul (-1) (T.datom q.1 i))]).map
          fun u : Option ℕ × CPoly => u.2.eval v * (der u.1 q.2).eval v).sum =
            -(T.ibp q.1 q.2).eval v := fun q hq => by
    rw [T.eval_ibp q.1 n q.2 v (h q hq), List.map_cons, List.sum_cons]
    have h2 : ∀ l : List ℕ, ((l.flatMap fun i => bif (T.datom q.1 i).isEmpty then [] else
        [(some i, CPoly.smul (-1) (T.datom q.1 i))]).map
          fun u : Option ℕ × CPoly => u.2.eval v * (der u.1 q.2).eval v).sum =
            -(l.map fun i => (T.datom q.1 i).eval v * (der (some i) q.2).eval v).sum := fun l => by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
        cases hd : T.datom q.1 i with
        | nil => simp
        | cons t D =>
          simp only [List.isEmpty_cons, Bool.cond_false, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, eval_smul]
          push_cast
          ring
    rw [h2]
    simp only [eval_cons, eval_smul, Mono.eval_nil, der]
    push_cast
    ring
  have h3 : ∀ ps : List (ℕ × CPoly), (∀ q ∈ ps, q ∈ C.prim) → Prods.eval (ps.map fun q =>
      (q.2, (none, ([], -1) :: CPoly.smul (-1) (T.dlog q.1)) ::
        (List.range n).flatMap fun i => bif (T.datom q.1 i).isEmpty then [] else
          [(some i, CPoly.smul (-1) (T.datom q.1 i))])) v =
            -(CPoly.sum (ps.map fun q => T.ibp q.1 q.2)).eval v := fun ps => by
    induction ps with
    | nil => simp [Prods.eval, CPoly.sum, CPoly.sumTree]
    | cons q ps ih =>
      intro hps
      have ih' := ih fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')
      rw [eval_sum] at ih' ⊢
      rw [List.map_cons, Prods.eval_cons, ih', h1 q (hps q List.mem_cons_self), List.map_cons,
        List.map_cons, List.sum_cons]
      ring
  have h4 : ∀ ms rs : List CPoly, Prods.eval (List.zipWith (fun m r =>
      (m, [((none : Option ℕ), CPoly.smul (-1) r)])) ms rs) v =
        -(CPoly.sum (List.zipWith mul ms rs)).eval v := fun ms => by
    induction ms with
    | nil => simp [Prods.eval, CPoly.sum, CPoly.sumTree]
    | cons m ms ih =>
      intro rs
      cases rs with
      | nil => simp [Prods.eval, CPoly.sum, CPoly.sumTree]
      | cons r rs =>
        have ih' := ih rs
        rw [eval_sum] at ih' ⊢
        rw [List.zipWith_cons_cons, Prods.eval_cons, ih']
        simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, eval_mul, eval_smul,
          List.map_nil, List.sum_nil, der]
        push_cast
        ring
  rw [LetterCert.prods, Prods.eval_append, Prods.eval_cons, Prods.eval_cons, h4,
    h3 _ fun q hq => hq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, der, eval_smul]
  push_cast
  ring

/-- The polynomial identity behind a certificate that passes the fast check. -/
theorem LetterCert.eval_of_packedCheck {p : Par} {T : Table} {C : LetterCert}
    (h : isZero p (C.prods p.rad.length T) = true) (v : ℕ → ℝ) :
    C.kDen.eval v * C.data.eval v - C.kNum.eval v * C.value.eval v -
      (CPoly.sum (C.prim.map fun q => T.ibp q.1 q.2)).eval v -
        (CPoly.sum (List.zipWith CPoly.mul C.mult T.rels)).eval v = 0 := by
  rw [← C.eval_prods p.rad.length T v, isZero_sound h]
  intro q hq t ht
  simp only [isZero, sizeOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨q, hq, rfl⟩))))
  have h2 := h1.2 _ List.mem_cons_self _ List.mem_cons_self
  have h3 : ∀ B D : List ℕ, room [] B D = true → B.length = D.length := fun B => by
    induction B with
    | nil => intro D h; cases D <;> simp [room] at h ⊢
    | cons b B ih =>
      intro D h
      cases D with
      | nil => simp [room] at h
      | cons d D =>
        rw [room] at h
        cases hb : Nat.blt b d
        · simp [hb] at h
        · rw [hb, Bool.cond_true] at h
          simp [ih D h]
  exact (length_le_of_degLe _ _ (h1.1 t ht)).trans (h3 _ _ h2).le

/-- **Soundness of the fast check.** -/
theorem LetterCert.packedCheck_sound (p : Par) (T : Table) (C : LetterCert) :
    C.PackedSound p T := by
  intro S h x₀ hx₀ hden
  simp only [LetterCert.packedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hd⟩, hp⟩, hz⟩ := h
  refine ⟨S.integrableOn _, ?_⟩
  have hc : ∀ x ∈ orth (Fin T.n), ∀ i ∈ T.consts, S.pt x i = S.pt x₀ i :=
    fun x hx i hi => S.atom_const i hi x hx x₀ hx₀
  have hpt : ∀ x ∈ orth (Fin T.n), C.kDen.eval (S.pt x₀) * (C.data.eval (S.pt x) * S.w x) =
      C.kNum.eval (S.pt x₀) * (C.value.eval (S.pt x) * S.w x) +
        (CPoly.sum (C.prim.map fun p => T.ibp p.1 p.2)).eval (S.pt x) * S.w x := fun x hx => by
    have e := LetterCert.eval_of_packedCheck hz (S.pt x)
    rw [eval_sum_zipWith_mul (v := S.pt x) _ _ fun r hr => S.rels_zero x hx r hr,
      CPoly.eval_of_usesOnly hd (hc x hx), CPoly.eval_of_usesOnly hn (hc x hx)] at e
    linear_combination S.w x * e
  have e : C.kDen.eval (S.pt x₀) * S.val C.data = C.kNum.eval (S.pt x₀) * S.val C.value := by
    rw [Block.val, Block.val, ← integral_const_mul, setIntegral_congr_fun measurableSet_orth hpt,
      integral_add ((S.integrableOn _).const_mul _) (S.integrableOn _), integral_const_mul,
      S.integral_sum_ibp _ hp, add_zero]
  field_simp
  linear_combination e

end QED.ThreeLoopE.Engine
