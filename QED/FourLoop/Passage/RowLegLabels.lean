/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first coefficients of a row, minus multiples of the equations

The derivative of a function of the system is a combination of the functions: its equation is
`e k * F k' = ∑ j, M k j * F j`. So a row may be written as a combination of the functions and of
some derivatives. For a function `ω k` the component `j` of the row becomes
`e j * ν j - ∑ k, ω k * M k j`, and the derivative of the function `k` has the weight `ω k * e k`.
This helps at infinity if the components of the row alone grow too fast.

The digits of the stored row are just long enough for the row itself. So the test reads the first
coefficients of its components, and then works with them in a second base, which can be larger.

The functions `ω k` are stored for each block of the last leg in the same form as the row, by a few
integers: a power of `x` times the factor of the block times polynomials in the variable of the leg.

* `LabFn`, `LabData`: the stored numbers;
* `mixPol`, `leadPol`: the polynomials of the components of the row and of the weights of the
  derivatives, for one power of the logarithm;
* `mixTest`: the program, which compares the first coefficients of the polynomials `mixPol` with
  given integers, and those of the polynomials `leadPol` with zero;
* `mixTest_sound`: the theorem about the program.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

/-! ### The stored numbers -/

/-- One function `ω k`. It is `x ^ (-q)` times the factor of the block times the sum of the
polynomials `u`, one for each power of the logarithm. If `u` is empty, the function is zero. -/
structure LabFn where
  /-- the weight of the derivative is `x ^ (b - a)` times the factor of the block times a
  polynomial -/
  a : ℕ
  /-- the second part of this exponent -/
  b : ℕ
  /-- the exponent of the function -/
  q : ℕ
  /-- for each power of the logarithm the coefficients of the polynomial -/
  u : List (List ℤ)

/-- The functions `ω k` of one block. The stored integers belong to `den * ω k`. -/
structure LabData where
  /-- the common denominator -/
  den : ℕ
  /-- a bound of the stored integers -/
  V : ℕ
  /-- the width of the digits of the second base -/
  w : ℕ
  /-- the exponent of the denominator; it is at least the bound of the degrees in the block plus the
  largest number in `b` -/
  D : ℕ
  /-- for each component of the row by how much its exponent is smaller than that in the block -/
  b : ITree ℕ
  /-- the functions by their numbers `k` -/
  U : ITree LabFn

/-! ### The polynomials -/

/-- The polynomial that an entry `p` of the column of a function with the exponent `a - b` gives. -/
def entPol (G : Geo) (U : ITree LabFn) (a b t : ℕ) (p : ℕ × List (List ℤ)) : ℤ[X] :=
  listPol ((U.get p.1).u.getD t []) * pol G.g (G.D + a - ((U.get p.1).q + b)) (p.2.getD 0 [])

/-- **The polynomial of a component of the row** minus the multiples of the equations, for the
function `j` and the power `t` of the logarithm. The number `f b` is a common factor. -/
def mixPol (G G' : Geo) (f : ℕ → ℕ) (T : LabData) (L : LegData) (c : Col) (j t : ℕ) : ℤ[X] :=
  C ((T.den * f (T.b.get j) : ℕ) : ℤ) * (X ^ T.b.get j * rowPol G L.wide L.u c j t 0) -
    (c.ent.map (entPol G' T.U (L.U.get j).a (T.b.get j) t)).sum

/-- **The polynomial of the weight of a derivative**, for the function `k` with the column `c`. -/
def leadPol (G : Geo) (U : ITree LabFn) (c : Col) (k t : ℕ) : ℤ[X] :=
  listPol ((U.get k).u.getD t []) *
    pol G.g (G.D + (U.get k).a - ((U.get k).q + (U.get k).b)) (c.e.getD 0 [])

/-! ### The program -/

/-- The test `c` at the entries of a column for which there is a function `ω k`: the coefficients of
this function and the value of the entry. -/
def labK (U : ITree LabFn) (Y : List ℕ) (d b : ℕ) (es : List (ℕ × List (List ℤ))) :
    (List (List (List ℤ) × ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List (List ℤ) × ℤ) → Bool) → Bool) (fun c => c [])
    (fun e _ ih c => LabFn.rec (fun _ _ q u => List.rec (motive := fun _ => Bool) (ih c)
      (fun _ _ _ => and (Nat.ble (Nat.add q b) d) (evK (at' [] e.2 0)
        (dropL (Nat.sub d (Nat.add q b)) Y) 0 0 fun z => ih fun r => c ((u, z) :: r))) u)
          (U.get e.1)) es

/-- The test `c` at the sum of the products of the functions `ω k` and the entries. -/
def sumL (B : ℤ) (V t : ℕ) (r : List (List (List ℤ) × ℤ)) : ℤ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => ℤ → (ℤ → Bool) → Bool) (fun z c => c z)
    (fun p _ ih z c => hornK B V (at' [] p.1 t) fun h =>
      bindZ (Int.add z (Int.mul h p.2)) fun z => ih z c) r

/-- The test `c` at the first `k` digits of `z` in the base `B`, which are between `-B / 2` and
`B / 2`. Nothing has to be proved about them, because the test compares them with `z`. -/
def withBal (B H : ℤ) (k : ℕ) : ℤ → (List ℤ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℤ → (List ℤ → Bool) → Bool) (fun _ c => c [])
    (fun _ ih z c => bindZ (Int.sub (Int.emod (Int.add z H) B) H) fun d =>
      bindZ (Int.ediv (Int.sub z d) B) fun z => ih z fun l => c (d :: l)) k

/-- The integer `z` is divisible by `B ^ k`. -/
def dvdPow (B k : ℕ) (z : ℤ) : Bool :=
  bindZ z fun z => Nat.beq (Nat.mod (Int.natAbs z) (Nat.pow B k)) 0

/-- The test of one component. The list `l` contains the first coefficients. In the base `B` the
first coefficients of the row are found, in the base `B'` they are used. -/
def mixComp (B m low B' m' V f b t : ℕ) (us : List ℕ) (E l : List ℤ)
    (r : List (List (List ℤ) × ℤ)) : Bool :=
  conv us E 0 0 0 0 fun p n s s' =>
    bindZ (Int.sub (Int.ofNat (Nat.add p (Nat.mul low s'))) (Int.ofNat (Nat.add n (Nat.mul low s))))
      fun z => withBal (Int.ofNat B) (Int.ofNat (Nat.div B 2)) (Nat.sub l.length b) z fun ds =>
        and (Nat.ble l.length (Nat.add ds.length b)) (and
          (hornK (Int.ofNat B) m ds fun h => dvdPow B ds.length (Int.sub z h))
          (sumL (Int.ofNat B') V t r 0 fun y => hornK (Int.ofNat B') m' l fun h =>
            hornK (Int.ofNat B') m ds fun d => dvdPow B' l.length (Int.sub (Int.sub
              (Int.mul (Int.ofNat (Nat.mul f (Nat.pow B' b))) d) y) h)))

/-- The test of the column `j`. The numbers `Y` and `Y'` are the powers of the variable in the two
bases, `f b` is a common factor. -/
def mixCol (B m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ) (U : ITree Vals) (F : LabData)
    (tgt : ℕ → ℕ → List ℤ) (j : ℕ) (c : Col) : Bool :=
  Fn.rec (fun a q _ _ V => bindN (F.b.get j) fun b => and (Nat.ble (Nat.add D b) F.D)
    (bindN (Nat.mul F.den (f b)) fun f => evsK (dropL (Nat.sub (Nat.add D a) q) Y) c.e fun E =>
      labK F.U Y' (Nat.add F.D a) b c.ent fun r => allBelow (fun t =>
        mixComp B m low B' m' F.V f b t (logOf t V).1 E (tgt j t) r) T)) (U.get j)

/-- The tests of all columns. -/
def mixCols (B m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ) (U : ITree Vals) (F : LabData)
    (tgt : ℕ → ℕ → List ℤ) (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (mixCol B m low D B' m' T Y Y' f U F tgt j c) (ih (Nat.succ j))) S

/-- The test of the weight of the derivative of the function `k`: the first `n a b` coefficients
vanish. -/
def leadRow (B D T : ℕ) (Y : List ℕ) (S : List Col) (F : LabData) (k : ℕ)
    (n : ℕ → ℕ → ℕ) : Bool :=
  LabFn.rec (fun a b q u => and (Nat.ble (Nat.add q b) (Nat.add D a))
    (evK (at' [] (at' default S k).e 0) (dropL (Nat.sub (Nat.add D a) (Nat.add q b)) Y) 0 0 fun e =>
      bindN (n a b) fun n => allBelow (fun t => hornK (Int.ofNat B) F.V (at' [] u t)
        fun h => Nat.beq (Nat.mod (Int.natAbs (Int.mul h e)) (Nat.pow B n)) 0) T)) (F.U.get k)

/-- The tests of the weights of the derivatives with the numbers in `ls`. -/
def leadRows (B D T : ℕ) (Y : List ℕ) (S : List Col) (F : LabData)
    (n : ℕ → ℕ → ℕ → ℕ → ℕ)
    (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec true (fun e _ ih => and (leadRow B D T Y S F e.1 (n e.2.1 e.2.2)) ih) ls

/-- **The test of the first coefficients** of the row minus multiples of the equations. The powers
of the variable are `g` and `g'` in the two bases, with the bounds `y` and `y'`; the common factors
`f` are at most `y₁`. The list `tgt j t` contains the first coefficients of the component `j` for
the power `t` of the logarithm, times the common denominator and the common factor. The list `ls`
contains the numbers `k` of the derivatives, each with a pair `(p, q)`; the first `n p q a b`
coefficients of the weight of the derivative vanish. -/
def mixTest (S : List Col) (L : LegData) (F : LabData) (m₁ m₂ y y' y₁ : ℕ) (g g' f : ℕ → ℕ)
    (tgt : ℕ → ℕ → List ℤ) (n : ℕ → ℕ → ℕ → ℕ → ℕ) (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m => bindN (Nat.pow 2 L.w) fun B =>
  bindN (Nat.add (Nat.mul (Nat.mul F.den y₁) m) (Nat.mul F.V (Nat.mul y' (Nat.add m₁ m₂))))
    fun m' => bindN (Nat.pow 2 F.w) fun B' =>
  and (and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m) B)) (Nat.blt (Nat.mul 2 m') B'))
    (withPieces L.w L.σ 0 0 fun ps low =>
      bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
      and (Nat.beq (Nat.land low lim) low) (withFun g (Nat.succ L.D) 0 fun Y =>
        withFun g' (Nat.succ F.D) 0 fun Y' => and (leadRows B' F.D L.es.length Y' S F n ls)
        (withWide ps L.es.length L.U fun W => treeK [] lim W fun U =>
          mixCols B m low L.D B' m' L.es.length Y Y' f U F tgt S 0)))

/-! ### Soundness of the parts -/

theorem eval_listPol (l : List ℤ) (B : ℤ) :
    (listPol l).eval B = ∑ i ∈ range l.length, l.getD i 0 * B ^ i := by
  simp [listPol, eval_finsetSum]

theorem cfLe_listPol {l : List ℤ} {V : ℕ} (h : ∀ a ∈ l, a.natAbs ≤ V) : CfLe (listPol l) V := by
  intro k
  rw [coeff_listPol]
  by_cases hk : k < l.length
  · have := h _ (getD_mem 0 _ hk)
    rw [← Int.natCast_natAbs]
    exact_mod_cast this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hk)]
    exact abs_zero.trans_le (Int.natCast_nonneg _)

@[simp] theorem listPol_nil : listPol [] = 0 := by simp [listPol]

theorem absSum_getD_le (ls : List (List ℤ)) (n : ℕ) : absSum (ls.getD n []) ≤ sumAbs ls := by
  rw [sumAbs_eq]
  by_cases h : n < ls.length
  · exact single_le_sum (f := fun c => absSum (ls.getD c [])) (fun _ _ => Nat.zero_le _)
      (mem_range.2 h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)]
    exact Nat.zero_le _

variable {U : ITree LabFn} {Y : List ℕ}

/-- The numbers of an entry fit: its polynomial does not have more coefficients than there are
powers of the variable. -/
def EntOk (U : ITree LabFn) (n d b : ℕ) (e : ℕ × List (List ℤ)) : Prop :=
  (U.get e.1).u = [] ∨
    (U.get e.1).q + b ≤ d ∧ (e.2.getD 0 []).length ≤ n - (d - ((U.get e.1).q + b))

theorem labK_sound {d b : ℕ} : ∀ {es : List (ℕ × List (List ℤ))}
    {c : List (List (List ℤ) × ℤ) → Bool}, labK U Y d b es c = true →
      (∀ e ∈ es, EntOk U Y.length d b e) ∧ ∃ r, c r = true ∧
        (∀ e ∈ es, (U.get e.1).u ≠ [] → ∃ z, ((U.get e.1).u, z) ∈ r) ∧
        ∀ f : List (List ℤ) → ℤ, f [] = 0 → (r.map fun p => f p.1 * p.2).sum =
          (es.map fun e => f (U.get e.1).u *
            dot (e.2.getD 0 []) (Y.drop (d - ((U.get e.1).q + b)))).sum
  | [], _, h => ⟨by simp, [], h, by simp, by simp⟩
  | e :: es, c, h => by
    replace h : List.rec (motive := fun _ => Bool) (labK U Y d b es c)
      (fun _ _ _ => and (Nat.ble (Nat.add (U.get e.1).q b) d) (evK (at' [] e.2 0)
        (dropL (Nat.sub d (Nat.add (U.get e.1).q b)) Y) 0 0 fun z =>
          labK U Y d b es fun r => c (((U.get e.1).u, z) :: r))) (U.get e.1).u = true := h
    rcases hu : (U.get e.1).u with _ | ⟨l, u⟩
    · rw [hu] at h
      obtain ⟨h1, r, h2, h3, h4⟩ := labK_sound (es := es) (c := c) h
      refine ⟨List.forall_mem_cons.2 ⟨.inl hu, h1⟩, r, h2, List.forall_mem_cons.2
        ⟨fun h5 => absurd hu h5, h3⟩, fun f hf => ?_⟩
      rw [h4 f hf, List.map_cons, List.sum_cons, hu, hf, zero_mul, zero_add]
    · rw [hu] at h
      replace h : and (Nat.ble (Nat.add (U.get e.1).q b) d) (evK (at' [] e.2 0)
        (dropL (Nat.sub d (Nat.add (U.get e.1).q b)) Y) 0 0 fun z =>
          labK U Y d b es fun r => c ((l :: u, z) :: r)) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := evK_sound h.2
      obtain ⟨h3, r, h4, h5, h6⟩ := labK_sound h2
      rw [at'_eq, dropL_eq] at h1 h4
      refine ⟨List.forall_mem_cons.2 ⟨.inr ⟨Nat.le_of_ble_eq_true h.1,
        h1.trans_eq (List.length_drop ..)⟩, h3⟩, _, h4, List.forall_mem_cons.2
          ⟨fun _ => ⟨_, by rw [hu]; exact List.mem_cons_self⟩, fun e' he' h7 => ?_⟩, fun f hf => ?_⟩
      · obtain ⟨z, hz⟩ := h5 e' he' h7
        exact ⟨z, List.mem_cons_of_mem _ hz⟩
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h6 f hf, hu]
        simp

theorem sumL_sound {B : ℤ} {V t : ℕ} : ∀ {r : List (List (List ℤ) × ℤ)} {z : ℤ} {c : ℤ → Bool},
    sumL B V t r z c = true → (∀ p ∈ r, ∀ a ∈ p.1.getD t [], a.natAbs ≤ V) ∧
      c (z + (r.map fun p => (listPol (p.1.getD t [])).eval B * p.2).sum) = true
  | [], z, c, h => ⟨by simp, by simpa using (show c z = true from h)⟩
  | p :: r, z, c, h => by
    replace h : hornK B V (at' [] p.1 t) (fun h =>
      bindZ (Int.add z (Int.mul h p.2)) fun z => sumL B V t r z c) = true := h
    obtain ⟨h1, h2⟩ := hornK_sound h
    rw [bindZ_eq] at h2
    obtain ⟨h3, h4⟩ := sumL_sound h2
    rw [at'_eq] at h1 h4
    refine ⟨List.forall_mem_cons.2 ⟨h1, h3⟩, ?_⟩
    rw [List.map_cons, List.sum_cons, eval_listPol, ← add_assoc]
    exact h4

/-- The values of the polynomials of the entries, and the bound of their coefficients. -/
theorem entPol_sound {G : Geo} {V a b t y w : ℕ} (hY : Y.length = G.D + 1)
    (hY' : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ w))
    (hy : ∀ k ≤ G.D, MulLe (G.g k) y) : ∀ {es : List (ℕ × List (List ℤ))},
      (∀ e ∈ es, EntOk U Y.length (G.D + a) b e) →
      (∀ e ∈ es, (U.get e.1).u ≠ [] → ∀ z ∈ (U.get e.1).u.getD t [], z.natAbs ≤ V) →
        (es.map (entPol G U a b t)).sum.eval (2 ^ w) = (es.map fun e =>
          (listPol ((U.get e.1).u.getD t [])).eval (2 ^ w) *
            dot (e.2.getD 0 []) (Y.drop (G.D + a - ((U.get e.1).q + b)))).sum ∧
        CfLe (es.map (entPol G U a b t)).sum (V * (y * entSum es))
  | [], _, _ => ⟨by simp, by simpa using CfLe.zero _⟩
  | e :: es, h1, h2 => by
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 h1
    obtain ⟨h5, h6⟩ := List.forall_mem_cons.1 h2
    obtain ⟨h7, h8⟩ := entPol_sound hY hY' hy h4 h6
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, eval_add, h7]
    have e1 : entSum (e :: es) = sumAbs e.2 + entSum es := rfl
    rcases eq_or_ne (U.get e.1).u [] with hu | hu
    · have h9 : entPol G U a b t e = 0 := by simp [entPol, hu]
      refine ⟨by rw [h9]; simp [hu], ?_⟩
      rw [h9, zero_add]
      refine h8.mono ?_
      rw [e1]
      gcongr
      exact Nat.le_add_left _ _
    · obtain ⟨_, h9⟩ := h3.resolve_left hu
      refine ⟨by rw [entPol, eval_mul, dot_drop hY hY' h9], ?_⟩
      refine (CfLe.add (cfLe_listPol (h5 hu) |> pol_mulLe hy (hY ▸ h9) _ _) h8).mono ?_
      rw [e1, mul_add, mul_add, mul_comm (absSum _) y]
      gcongr
      exact absSum_getD_le _ _

/-- The first coefficients of a polynomial, from its value modulo a power of the base. -/
theorem coeff_eq_of_mod {w m : ℕ} {r : ℤ[X]} {l : List ℤ} {z : ℤ} (hr : CfLe r m)
    (hl : ∀ a ∈ l, a.natAbs ≤ m) (hw : 2 * m < 2 ^ w)
    (hz : z = r.eval (2 ^ w) - ∑ i ∈ range l.length, l.getD i 0 * (2 ^ w) ^ i)
    (h : Nat.beq (Nat.mod (Int.natAbs z) (Nat.pow (Nat.pow 2 w) l.length)) 0 = true) {i : ℕ}
    (hi : i < l.length) : r.coeff i = l.getD i 0 := by
  have h1 := coeff_eq_zero_of_dvd (B := 2 ^ w) l.length (r := r - listPol l) (fun k => ?_) ?_ i hi
  · rw [coeff_sub, coeff_listPol] at h1
    linarith
  · rw [coeff_sub]
    refine (abs_sub _ _).trans_lt ((add_le_add (hr k) (cfLe_listPol hl k)).trans_lt ?_)
    rw [← two_mul]
    exact_mod_cast hw
  · have h2 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
    rw [eval_sub, eval_listPol, ← hz, ← Int.dvd_natAbs,
      show ((2 : ℤ) ^ w) ^ l.length = ((Nat.pow (Nat.pow 2 w) l.length : ℕ) : ℤ) from (by simp)]
    exact Int.natCast_dvd_natCast.2 h2

/-! ### Soundness of the test -/

/-- The weight of the derivative of the function `k`. -/
structure LeadOk (G : Geo) (F : LabData) (c : Col) (k T n : ℕ) : Prop where
  q_le : (F.U.get k).q + (F.U.get k).b ≤ G.D + (F.U.get k).a
  len : (c.e.getD 0 []).length ≤
    G.D + 1 - (G.D + (F.U.get k).a - ((F.U.get k).q + (F.U.get k).b))
  coeff : ∀ t < T, ∀ i < n, (leadPol G F.U c k t).coeff i = 0

theorem leadRow_sound {S : List Col} {F : LabData} {G : Geo} {T k w y m₁ : ℕ} {n : ℕ → ℕ → ℕ}
    (hY : Y.length = G.D + 1)
    (hY' : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ w))
    (hy : ∀ k ≤ G.D, MulLe (G.g k) y) (hS : sumAbs (S.getD k default).e ≤ m₁)
    (hw : 2 * (F.V * (y * m₁)) < 2 ^ w)
    (h : leadRow (Nat.pow 2 w) G.D T Y S F k n = true) :
    LeadOk G F (S.getD k default) k T (n (F.U.get k).a (F.U.get k).b) := by
  replace h : and (Nat.ble (Nat.add (F.U.get k).q (F.U.get k).b) (Nat.add G.D (F.U.get k).a))
    (evK (at' [] (at' default S k).e 0)
      (dropL (Nat.sub (Nat.add G.D (F.U.get k).a) (Nat.add (F.U.get k).q (F.U.get k).b)) Y) 0 0
        fun e =>
        bindN (n (F.U.get k).a (F.U.get k).b) fun n => allBelow (fun t =>
          hornK (Int.ofNat (Nat.pow 2 w)) F.V (at' [] (F.U.get k).u t) fun h =>
            Nat.beq (Nat.mod (Int.natAbs (Int.mul h e)) (Nat.pow (Nat.pow 2 w) n)) 0) T) = true := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := evK_sound h.2
  rw [bindN_eq] at h2
  rw [at'_eq, at'_eq, dropL_eq] at h1 h2
  have h3 : ((S.getD k default).e.getD 0 []).length ≤
      Y.length - (G.D + (F.U.get k).a - ((F.U.get k).q + (F.U.get k).b)) :=
    h1.trans_eq (List.length_drop ..)
  refine ⟨Nat.le_of_ble_eq_true h.1, hY ▸ h3, fun t ht i hi => ?_⟩
  obtain ⟨h4, h5⟩ := hornK_sound (allBelow_sound h2 t ht)
  rw [at'_eq] at h4 h5
  have h6 : CfLe (leadPol G F.U (S.getD k default) k t) (F.V * (y * m₁)) := by
    refine (pol_mulLe hy (hY ▸ h3) _ _ (cfLe_listPol h4)).mono ?_
    rw [mul_comm (absSum _) y]
    gcongr
    exact (absSum_getD_le _ _).trans hS
  have e1 : Int.ofNat (Nat.pow 2 w) = 2 ^ w := by simp
  have h7 := coeff_eq_of_mod (w := w) (l := List.replicate (n (F.U.get k).a (F.U.get k).b) 0)
    (z := (listPol ((F.U.get k).u.getD t [])).eval (2 ^ w) *
      dot ((S.getD k default).e.getD 0 [])
        (Y.drop (G.D + (F.U.get k).a - ((F.U.get k).q + (F.U.get k).b)))) h6
    (fun a ha => ?_) hw ?_ ?_
    (i := i) (by simpa using hi)
  · rw [h7, List.getD_eq_getElem?_getD]
    cases h8 : (List.replicate (n (F.U.get k).a (F.U.get k).b) (0 : ℤ))[i]? with
    | none => rfl
    | some b => exact List.eq_of_mem_replicate (List.mem_of_getElem? h8)
  · rw [List.eq_of_mem_replicate ha]; exact Nat.zero_le _
  · rw [leadPol, eval_mul, dot_drop hY hY' h3, sum_eq_zero fun i _ => ?_, sub_zero]
    rw [List.getD_eq_getElem?_getD]
    cases h8 : (List.replicate (n (F.U.get k).a (F.U.get k).b) (0 : ℤ))[i]? with
    | none => simp
    | some b => simp [List.eq_of_mem_replicate (List.mem_of_getElem? h8)]
  · rw [List.length_replicate, eval_listPol, ← e1]
    simpa using h5

/-- What the test gives for a component. -/
structure MixOk (G G' : Geo) (f : ℕ → ℕ) (F : LabData) (L : LegData) (c : Col) (j : ℕ)
    (tgt : ℕ → List ℤ) : Prop where
  deg : L.D + F.b.get j ≤ F.D
  ent : ∀ e ∈ c.ent, EntOk F.U (G'.D + 1) (G'.D + (L.U.get j).a) (F.b.get j) e
  coeff : ∀ t < L.es.length, ∀ i < (tgt t).length,
    (mixPol G G' f F L c j t).coeff i = (tgt t).getD i 0

theorem dvdPow_eq {B k : ℕ} {z : ℤ} : dvdPow B k z =
    Nat.beq (Nat.mod (Int.natAbs z) (Nat.pow B k)) 0 := by rw [dvdPow, bindZ_eq]

theorem withBal_sound {B H : ℤ} : ∀ {k : ℕ} {z : ℤ} {c : List ℤ → Bool},
    withBal B H k z c = true → ∃ l, c l = true
  | 0, _, _, h => ⟨[], h⟩
  | k + 1, z, c, h => by
    replace h : bindZ (Int.sub (Int.emod (Int.add z H) B) H) (fun d =>
      bindZ (Int.ediv (Int.sub z d) B) fun z => withBal B H k z fun l => c (d :: l)) = true := h
    rw [bindZ_eq, bindZ_eq] at h
    obtain ⟨l, hl⟩ := withBal_sound h
    exact ⟨_, hl⟩

/-- **The soundness of the test of one component.** The polynomial `R` belongs to the row, `W` to
the entries. -/
theorem mixComp_sound {w w' m m' low V f b t : ℕ} {us : List ℕ} {E l : List ℤ}
    {r : List (List (List ℤ) × ℤ)} {R W : ℤ[X]}
    (hR : R.eval (2 ^ w) = ∑ c ∈ range E.length, ((us.getD c low : ℤ) - low) * E.getD c 0)
    (hW : (∀ p ∈ r, ∀ a ∈ p.1.getD t [], a.natAbs ≤ V) → W.eval (2 ^ w') =
      (r.map fun p => (listPol (p.1.getD t [])).eval (2 ^ w') * p.2).sum ∧
        ∃ M, CfLe W M ∧ f * m + M ≤ m')
    (hm : CfLe R m) (hw : 2 * m < 2 ^ w) (hw' : 2 * m' < 2 ^ w')
    (h : mixComp (Nat.pow 2 w) m low (Nat.pow 2 w') m' V f b t us E l r = true) :
    ∀ i < l.length, (C (f : ℤ) * (X ^ b * R) - W).coeff i = l.getD i 0 := by
  obtain ⟨A, Z, a1, a2⟩ := conv_sound low us 0 E
  obtain ⟨p, n, s, t', h12, h13, h14⟩ := a1 _ _ _ _ _ h
  rw [bindZ_eq] at h12
  obtain ⟨ds, h1⟩ := withBal_sound h12
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  replace h1 : l.length ≤ ds.length + b := Nat.le_of_ble_eq_true h1
  obtain ⟨h4, h5⟩ := hornK_sound h2
  obtain ⟨h6, h7⟩ := sumL_sound h3
  obtain ⟨h8, h9⟩ := hornK_sound h7
  obtain ⟨_, h10⟩ := hornK_sound h9
  obtain ⟨b1, M, b2, b3⟩ := hW h6
  have e1 (w : ℕ) : Int.ofNat (Nat.pow 2 w) = 2 ^ w := by simp
  rw [dvdPow_eq, e1] at h5 h10
  have hds : ∀ i < ds.length, R.coeff i = ds.getD i 0 := by
    refine fun i hi => coeff_eq_of_mod hm h4 hw ?_ h5 hi
    rw [hR]
    simp only [zero_add] at a2
    rw [← a2]
    change (((p + low * t' : ℕ) : ℤ) - ((n + low * s : ℕ) : ℤ)) - _ = _
    push_cast
    simp only [Nat.cast_zero, sub_zero, zero_add] at h13 h14
    linear_combination h13 - (low : ℤ) * h14
  -- the same polynomial with the first coefficients of the row only
  have hP : ∀ i < l.length, (C (f : ℤ) * (X ^ b * R) - W).coeff i =
      (C (f : ℤ) * (X ^ b * listPol ds) - W).coeff i := by
    intro i hi
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h11
    · rw [hds _ (by omega), coeff_listPol]
    · rfl
  intro i hi
  rw [hP i hi]
  refine coeff_eq_of_mod (w := w') (m := m') (fun k => ?_) h8 hw' ?_ h10 hi
  · have c1 : |(C (f : ℤ) * (X ^ b * listPol ds)).coeff k| ≤ ((f * m : ℕ) : ℤ) := by
      rw [coeff_C_mul, coeff_X_pow_mul', abs_mul, Nat.abs_cast, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      split_ifs
      · exact cfLe_listPol h4 _
      · rw [abs_zero]; exact Nat.cast_nonneg _
    rw [coeff_sub]
    refine (abs_sub _ _).trans ((add_le_add c1 (b2 k)).trans ?_)
    exact_mod_cast b3
  · rw [eval_sub, eval_mul, eval_mul, eval_C, eval_pow, eval_X, b1, eval_listPol]
    change ((f * (2 ^ w') ^ b : ℕ) : ℤ) * _ - (0 + _) - _ = _
    push_cast
    ring

/-- **The soundness of the test.** -/
theorem mixTest_sound {S : List Col} {L : LegData} {F : LabData} {m₁ m₂ y y' y₁ : ℕ}
    {g g' f : ℕ → ℕ} {tgt : ℕ → ℕ → List ℤ} {n : ℕ → ℕ → ℕ → ℕ → ℕ} {ls : List (ℕ × ℕ × ℕ)}
    {G G' : Geo} (hD : G.D = L.D) (hD' : G'.D = F.D)
    (hg : ∀ k ≤ L.D, ((g k : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w))
    (hg' : ∀ k ≤ F.D, ((g' k : ℕ) : ℤ) = (G'.g k).eval (2 ^ F.w))
    (hy : ∀ k ≤ L.D, MulLe (G.g k) y) (hy' : ∀ k ≤ F.D, MulLe (G'.g k) y')
    (hf : ∀ b, L.D + b ≤ F.D → f b ≤ y₁) (h1 : sumTest S m₁ m₂ = true)
    (h2 : mixTest S L F m₁ m₂ y y' y₁ g g' f tgt n ls = true) :
    (∀ j < S.length, MixOk G G' f F L (S.getD j default) j (tgt j)) ∧
      ∀ e ∈ ls, e.1 < S.length → LeadOk G' F (S.getD e.1 default) e.1 L.es.length
        (n e.2.1 e.2.2 (F.U.get e.1).a (F.U.get e.1).b) := by
  unfold mixTest at h2
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    withPieces_eq, bindN_eq, Bool.and_eq_true, withFun_eq, withFun_eq, Bool.and_eq_true,
    withWide_eq] at h2
  obtain ⟨⟨⟨hv, hw⟩, hw'⟩, h4, h3, h5⟩ := h2
  replace hv := Nat.le_of_ble_eq_true hv
  replace hw : 2 * (2 ^ L.v * (y * m₁)) < 2 ^ L.w := Nat.blt_eq.mp hw
  replace hw' : 2 * (F.den * y₁ * (2 ^ L.v * (y * m₁)) + F.V * (y' * (m₁ + m₂))) < 2 ^ F.w :=
    Nat.blt_eq.mp hw'
  obtain ⟨h6, h7⟩ := treeK_sound h5
  have hl : Fits L.w L.v L.M L.pieces.2 := fits_of_land hv h4
  have hW : ∀ i, ∀ us ∈ (L.wide.get i).u, ∀ x ∈ us, Fits L.w L.v L.M x :=
    fun i us hu x hx => fits_of_land hv (h6 i us hu x hx)
  change mixCols _ _ L.pieces.2 L.D _ _ L.es.length _ _ f (L.wide.map (Fn.map (valsOf []))) F tgt
    S 0 = true at h7
  obtain ⟨Y, hY₀⟩ : ∃ Y, Y = (List.range' 0 (L.D + 1)).map g := ⟨_, rfl⟩
  obtain ⟨Y', hY₁⟩ : ∃ Y, Y = (List.range' 0 (F.D + 1)).map g' := ⟨_, rfl⟩
  have hY : Y.length = G.D + 1 := by simp [hY₀, hD]
  have hY' : ∀ k ≤ G.D, ((Y.getD k 0 : ℕ) : ℤ) = (G.g k).eval (2 ^ L.w) := fun k hk => by
    rw [← hg k (hD ▸ hk), getD_of_lt 0 _ (by rw [hY]; omega)]
    simp [hY₀]
  have hZ : Y'.length = G'.D + 1 := by simp [hY₁, hD']
  have hZ' : ∀ k ≤ G'.D, ((Y'.getD k 0 : ℕ) : ℤ) = (G'.g k).eval (2 ^ F.w) := fun k hk => by
    rw [← hg' k (hD' ▸ hk), getD_of_lt 0 _ (by rw [hZ]; omega)]
    simp [hY₁]
  replace hy' : ∀ k ≤ G'.D, MulLe (G'.g k) y' := fun k hk => hy' k (hD' ▸ hk)
  have hS := sumTest_sound h1
  change leadRows _ _ _ ((List.range' 0 (F.D + 1)).map g') _ _ _ _ = true at h3
  rw [← hY₁, ← hD'] at h3
  refine ⟨fun j hj => ?_, ?_⟩
  swap
  · have h8 : 2 * (F.V * (y' * m₁)) < 2 ^ F.w := lt_of_le_of_lt (by
      gcongr
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))).trans
        (Nat.le_add_left _ _)) hw'
    clear hw hw' h7 h5
    induction ls with
    | nil => simp
    | cons e ls ih =>
      obtain ⟨a1, a2⟩ := (Bool.and_eq_true _ _).to_iff.1 h3
      exact List.forall_mem_cons.2 ⟨fun he => leadRow_sound (n := n e.2.1 e.2.2) hZ hZ' hy'
        (hS _ (getD_mem default S he)).1 h8 a1, ih a2⟩
  have key : ∀ {B m B' m' : ℕ} (R : List Col) (j₀ : ℕ), mixCols B m L.pieces.2 L.D B' m'
      L.es.length Y Y' f (L.wide.map (Fn.map (valsOf []))) F tgt R j₀ = true → ∀ j < R.length,
        mixCol B m L.pieces.2 L.D B' m' L.es.length Y Y' f (L.wide.map (Fn.map (valsOf []))) F tgt
          (j₀ + j) (R.getD j default) = true := by
    intro B m B' m' R
    induction R with
    | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | cons c R ih =>
      intro j₀ h j hj
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
      cases j with
      | zero => exact h1
      | succ j =>
        have h3 := ih _ h2 j (Nat.lt_of_succ_lt_succ hj)
        rw [show j₀ + (j + 1) = j₀ + 1 + j by omega]
        exact h3
  have h8 := key S 0 (hY₁ ▸ hY₀ ▸ h7) j hj
  rw [zero_add, mixCol, ITree.get_map] at h8
  set c := S.getD j default with hc
  replace h8 : bindN (F.b.get j) (fun b => and (Nat.ble (Nat.add L.D b) F.D)
    (bindN (Nat.mul F.den (f b)) fun f' =>
      evsK (dropL (Nat.sub (Nat.add L.D (L.wide.get j).a) (L.wide.get j).q) Y) c.e fun E =>
        labK F.U Y' (Nat.add F.D (L.wide.get j).a) b c.ent fun r => allBelow (fun t =>
          mixComp (Nat.pow 2 L.w) (2 ^ L.v * (y * m₁)) L.pieces.2 (Nat.pow 2 F.w)
            (F.den * y₁ * (2 ^ L.v * (y * m₁)) + F.V * (y' * (m₁ + m₂))) F.V f' b t
              (logOf t (valsOf [] (L.wide.get j).u)).1 E (tgt j t) r) L.es.length)) = true := h8
  rw [bindN_eq, Bool.and_eq_true, bindN_eq] at h8
  obtain ⟨h9, h10⟩ := evsK_sound h8.2
  replace h8 : L.D + F.b.get j ≤ F.D := Nat.le_of_ble_eq_true h8.1
  rw [dropL_eq] at h9
  simp only [List.length_drop] at h9
  obtain ⟨b1, r, b2, b3, b4⟩ := labK_sound h10
  have b1' : ∀ e ∈ c.ent, EntOk F.U Y'.length (G'.D + (L.U.get j).a) (F.b.get j) e := by
    rw [hD', ← wide_a]; exact b1
  refine ⟨h8, hZ ▸ b1', fun t ht => ?_⟩
  have h11 := allBelow_sound b2 t ht
  rw [logOf_valsOf, dropL_eq (Nat.sub _ _)] at h11
  have hE (l : List ℤ) (hl : l ∈ c.e) : l.length ≤ Y.length -
      (G.D + (L.wide.get j).a - (L.wide.get j).q) := by rw [hD]; exact h9 l hl
  have hmem := hS c (hc ▸ getD_mem default S hj)
  refine mixComp_sound (f := F.den * f (F.b.get j)) ?_ (fun hr => ?_) ?_ hw hw' h11
  · rw [rowPol, eval_finsetSum, List.length_map]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.1 hn
    rw [eval_mul, getD_of_lt 0 _ (by simpa using hn'), List.getElem_map, ← getD_of_lt [] _ hn',
      Geo.e, ← dot_drop hY hY' (hE _ (getD_mem _ _ hn')), hD, zero_add]
    congr 1
    exact eval_upol hl (fits_num (i := j) (t := t) (n := n) hl hW)
  · obtain ⟨c1, c2⟩ := entPol_sound (V := F.V) (t := t) hZ hZ' hy' b1' fun e he hu => by
      obtain ⟨z, hz⟩ := b3 e he hu
      exact hr _ hz
    refine ⟨?_, _, c2, ?_⟩
    · rw [c1, b4 (fun u => (listPol (u.getD t [])).eval (2 ^ F.w)) (by simp), hD', ← wide_a]
      rfl
    · gcongr
      · exact hf _ h8
      · exact hmem.2.trans (Nat.le_add_left _ _)
  · refine (CfLe.sum (B := fun n => 2 ^ L.v * (absSum (c.e.getD n []) * y)) _
      fun n hn => ?_).mono ?_
    · exact pol_mulLe (fun k hk => hy k (hD ▸ hk)) (hY ▸ hE _ (getD_mem _ _ (mem_range.1 hn))) _ _
        (cfLe_legPol hl hW)
    · rw [← mul_sum, ← sum_mul, ← sumAbs_eq, mul_comm y]
      gcongr
      exact hmem.1

end

end QED.FourLoop.Passage.Leg
