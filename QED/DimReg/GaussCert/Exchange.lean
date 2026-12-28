/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Expand
public import QED.DimReg.GaussCert.Route
public import QED.Algebra.CompactCert.Reduction
import Mathlib.Tactic.LinearCombination

/-!
# Moves between families of lines

A `Chg` is a change of the loop momenta `k_i = Σ_j X_ij k'_j + X_iL p` with integers and an integer
inverse, so with determinant `1` or `-1`. It maps the lines in the list `ls` of the family `k` to
lines of the family `k'` with equal constants. The case `k' = k` is a symmetry.

All other variables of the family `k` may have powers at most `0`. Each becomes a linear form in
the variables of the family `k'`, with the common denominator `D`. The forms are part of the data.
A map belongs to no sector: it can be used for every label whose lines are in the list, and a
listed line may also have a negative power.

* `Prob.chOk`: the finite check of a change;
* `Prob.move`: **the relation**. `D ^ r` times the value of a label of the family `k` is a sum over
  the list `expn m.fs w`, which is the product of the forms. This list depends on the change and on
  the powers `w` of the numerators, and not on the powers of the lines;
* `Prob.move_pack`: the relation for packed labels.
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set
open QED.DimReg.LineCone (isZ isZ_eq)
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-- **A change of the loop momenta** from the family `k` to the family `k'`. -/
structure Chg where
  /-- The first family. -/
  k : ℕ
  /-- The second family. -/
  k' : ℕ
  /-- The matrix of the change. The last index belongs to the external momentum. -/
  X : List (List ℤ)
  /-- The inverse matrix. -/
  Y : List (List ℤ)
  /-- The lines, each with the number in the first and in the second family. -/
  ls : List (ℕ × ℕ)
  /-- The common denominator of the certificate that the lines span the loop momenta. -/
  E : ℤ
  /-- The certificate that the lines span the loop momenta. -/
  C : List (List ℤ)
  /-- The common denominator of the forms. -/
  D : ℕ
  /-- The forms of the variables of the first family, with the coefficient of the external square
  and the pairs of number and coefficient. The number `0` is the constant `1`, the number `1` is
  `t`, and the number `c + 2` is the variable `c` of the second family. A listed line has `(0,
  [])`. -/
  gs : List (ℤ × List (ℕ × ℤ))

/-- The key of the number `i` in the products of the forms. -/
def formKey : ℕ → ℕ
  | 0 => 0
  | i + 1 => 16 ^ i

/-- The forms of the variables as lists for `expn`. -/
def Chg.fs (m : Chg) : List (List (ℕ × ℤ)) :=
  m.gs.map fun g => g.2.map fun u => (formKey u.1, u.2)

/-- The entry `j` of the form `u` after the change of the momenta. -/
def pullX (L : ℕ) (X : List (List ℤ)) (u : List ℤ) (j : ℕ) : ℤ :=
  sumR (L + 1) fun a => u.getD a 0 * ent X a j

/-- The sum of the numbers `f i` with the coefficients of a form. -/
def lsum (l : List (ℕ × ℤ)) (f : ℕ → ℤ) : ℤ := (l.map fun u => u.2 * f u.1).sum

/-- The function with the values `x`, `y` at `0`, `1` and `f c` at `c + 2`. -/
def pre (x y : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | c + 2 => f c

/-- The coefficient of the number `i` in a form. -/
def fcoef (l : List (ℕ × ℤ)) (i : ℕ) : ℤ := lsum l fun j => bif Nat.beq j i then 1 else 0

/-- The form of the variable `a`. -/
def Chg.form (m : Chg) (a : ℕ) : ℤ × List (ℕ × ℤ) := m.gs.getD a (0, [])

/-- The list `r` times `x` plus the list `s`. -/
def addMul (x : ℤ) : List ℤ → List ℤ → List ℤ
  | [], s => s
  | a :: r, [] => Int.mul x a :: addMul x r []
  | a :: r, b :: s => Int.add (Int.mul x a) b :: addMul x r s

theorem addMul_getD (x : ℤ) : ∀ (r s : List ℤ) (j : ℕ),
    (addMul x r s).getD j 0 = x * r.getD j 0 + s.getD j 0
  | [], s, j => by simp [addMul]
  | a :: r, [], 0 => by simp [addMul]
  | a :: r, [], j + 1 => by simpa [addMul] using addMul_getD x r [] j
  | a :: r, b :: s, 0 => by simp [addMul]
  | a :: r, b :: s, j + 1 => by simpa [addMul] using addMul_getD x r s j

/-- The combination of the rows of `X` with the coefficients `u`. -/
def rowComb : List ℤ → List (List ℤ) → List ℤ
  | x :: u, r :: X => bif isZ x then rowComb u X else addMul x r (rowComb u X)
  | _, _ => []

theorem rowComb_getD (j : ℕ) : ∀ (u : List ℤ) (X : List (List ℤ)),
    (rowComb u X).getD j 0 = ∑ a : Fin X.length, u.getD a 0 * ent X a j
  | [], X => by simp [rowComb]
  | _ :: _, [] => by simp [rowComb]
  | x :: u, r :: X => by
    have h1 : ∑ a : Fin (r :: X).length, (x :: u).getD a 0 * ent (r :: X) a j =
        x * r.getD j 0 + ∑ a : Fin X.length, u.getD a 0 * ent X a j := by
      refine (Fin.sum_univ_succ (n := X.length) fun a =>
        (x :: u).getD a 0 * ent (r :: X) a j).trans ?_
      simp [ent]
    rw [h1, rowComb, ← rowComb_getD j u X]
    cases hx : isZ x
    · exact addMul_getD _ _ _ _
    · obtain rfl : x = 0 := by simpa [isZ_eq] using hx
      simp

theorem rowComb_pullX {L : ℕ} {X : List (List ℤ)} (hX : X.length = L + 1) (u : List ℤ) (j : ℕ) :
    (rowComb u X).getD j 0 = pullX L X u j := by
  rw [rowComb_getD, pullX, sumR_eq, hX]

/-- The combination of the rows of `T` with the coefficients of a form. -/
def formComb (T : List (List ℤ)) : List (ℕ × ℤ) → List ℤ
  | [] => []
  | u :: l => addMul u.2 (T.getD u.1 []) (formComb T l)

theorem formComb_getD (T : List (List ℤ)) (j : ℕ) : ∀ l : List (ℕ × ℤ),
    (formComb T l).getD j 0 = lsum l fun i => ent T i j
  | [] => by simp [formComb, lsum]
  | u :: l => by
    rw [formComb, addMul_getD, formComb_getD T j l]
    simp [lsum, ent]

/-- The pairs `(i, j)` with `j ≤ i ≤ L`. -/
def lowPairs (L : ℕ) : List (ℕ × ℕ) :=
  (List.range (L + 1)).flatMap fun i => (List.range (i + 1)).map fun j => (i, j)

theorem mem_lowPairs {L i j : ℕ} (hi : i ≤ L) (hj : j ≤ i) : (i, j) ∈ lowPairs L :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
    List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩

/-- The constants and the entries of the matrix of a variable in one row. -/
def Var.entries (w : Var) (L : ℕ) : List ℤ :=
  w.a :: w.b :: (lowPairs L).map fun p => w.mat p.1 p.2

/-- **The table of a family**: the rows of `1`, of `t` and of the variables. -/
def Prob.tab (P : Prob) (k : ℕ) : List (List ℤ) :=
  [1, 0] :: [0, 1] :: (P.sec k).vars.map fun w => w.entries P.L

/-- The row of `D` times a variable after the change, from the vectors `U`, `V` of its two linear
forms, without `e` times the external square. -/
def pullRow (L : ℕ) (s₀ s₁ : ℤ) (D : ℕ) (e : ℤ) (w : Var) (U V : List ℤ) : List ℤ :=
  (Int.add (Int.mul D w.a) (Int.mul e s₀)) :: (Int.add (Int.mul D w.b) (Int.mul e s₁)) ::
    (lowPairs L).map fun p =>
      Int.sub (Int.mul D (Int.add (Int.mul (U.getD p.1 0) (V.getD p.2 0))
        (Int.mul (V.getD p.1 0) (U.getD p.2 0))))
        (bif Nat.beq p.1 L && Nat.beq p.2 L then Int.mul 2 e else 0)

/-- The row of `D` times the variable `w` after the change `m`. -/
def Prob.varRow (P : Prob) (m : Chg) (D : ℕ) (e : ℤ) (w : Var) : List ℤ :=
  pullRow P.L P.s₀ P.s₁ D e w (rowComb w.u m.X) (rowComb w.v m.X)

/-- The row `i` of the unit matrix. -/
def unitRow (L i : ℕ) : List ℤ := (List.range (L + 1)).map fun j => bif Nat.beq i j then 1 else 0

/-- **The finite check of a change of the momenta**, with the table `T` of the second family. -/
def Prob.chOk (P : Prob) (T : List (List ℤ)) (m : Chg) : Bool :=
  let S := P.sec m.k
  let S' := P.sec m.k'
  decide (m.X.length = P.L + 1) && (decide (m.Y.length = P.L + 1) &&
  (decide (m.X.getD P.L [] = unitRow P.L P.L) && (decide (m.Y.getD P.L [] = unitRow P.L P.L) &&
  ((List.range (P.L + 1)).all (fun i =>
    decide (rowComb (m.X.getD i []) m.Y = unitRow P.L i)) &&
  (decide (m.ls.map Prod.fst).Nodup && (decide (m.ls.map Prod.snd).Nodup &&
  (m.ls.all (fun w => decide (w.1 < S.N) && (decide (w.2 < S'.N) &&
    ((S'.var w.2).isLine P.L &&
      decide (P.varRow m 1 0 (S.var w.1) = T.getD (w.2 + 2) [])))) &&
  (spanOk P.L (m.ls.map fun w => (S'.var w.2).u) m.E m.C &&
  (decide (m.D ≠ 0) && (decide (m.gs.length = S.K) &&
  (List.range S.K).all fun a => (m.ls.any fun w => Nat.beq w.1 a) ||
    ((m.form a).2.all (fun u => Nat.blt u.1 (S'.K + 2)) &&
      decide (formComb T (m.form a).2 =
        P.varRow m m.D (m.form a).1 (S.var a)))))))))))))

section Move

variable {P : Prob} {d t : ℝ} {m : Chg}

/-- The coefficient of the variable `c` in the form of the variable `a`. -/
def Chg.chA (m : Chg) (a c : ℕ) : ℤ := fcoef (m.form a).2 (c + 2)

theorem lsum_eq {K : ℕ} (l : List (ℕ × ℤ)) (hl : ∀ u ∈ l, u.1 < K + 2) (x y : ℤ) (f : ℕ → ℤ) :
    lsum l (pre x y f) = fcoef l 0 * x + fcoef l 1 * y + ∑ c : Fin K, fcoef l (c + 2) * f c := by
  induction l with
  | nil => simp [lsum, fcoef]
  | cons u l ih =>
    have h1 (g : ℕ → ℤ) : lsum (u :: l) g = u.2 * g u.1 + lsum l g := by simp [lsum]
    have h2 := hl u List.mem_cons_self
    rw [h1, ih fun v hv => hl v (List.mem_cons_of_mem _ hv)]
    simp only [fcoef, h1, add_mul, Finset.sum_add_distrib]
    obtain ⟨i, z⟩ := u
    rcases i with _ | _ | c
    · simp [pre]
      ring
    · simp [pre]
      ring
    · have h3 : ∑ x : Fin K, z * (bif Nat.beq (c + 2) (x + 2) then 1 else 0) * f x = z * f c := by
        rw [Finset.sum_eq_single_of_mem ⟨c, by simpa using h2⟩ (Finset.mem_univ _)
          fun b _ hb => by
            have : Nat.beq (c + 2) (b + 2) = false := by
              rw [← Bool.not_eq_true]
              exact fun h => hb (Fin.ext (by simpa using (Nat.eq_of_beq_eq_true h).symm))
            rw [this]
            simp]
        simp
      simp only [h3, pre]
      simp
      ring

theorem mat_comm (w : Var) (i j : ℕ) : w.mat i j = w.mat j i := by
  rw [Var.mat, Var.mat]
  ring

/-- The rows of the table. -/
theorem Prob.tab_row (P : Prob) (k c j : ℕ) :
    ent (P.tab k) (c + 2) j = (((P.sec k).var c).entries P.L).getD j 0 ∨
      (P.sec k).vars.length ≤ c := by
  rcases lt_or_ge c (P.sec k).vars.length with h | h
  · left
    simp [ent, Prob.tab, Sec.var, List.getD_eq_getElem?_getD, h]
  · exact .inr h

theorem zero_row (L j : ℕ) : ((⟨0, 0, [], []⟩ : Var).entries L).getD j 0 = 0 := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · simp only [Var.entries, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_map]
    cases (lowPairs L)[j]? with
    | none => rfl
    | some p => simp [Var.mat]

theorem Prob.tab_var (P : Prob) (k c j : ℕ) :
    ent (P.tab k) (c + 2) j = (((P.sec k).var c).entries P.L).getD j 0 := by
  rcases P.tab_row k c j with h | h
  · exact h
  · have h1 : (P.sec k).var c = ⟨0, 0, [], []⟩ := by
      simp [Sec.var, List.getD_eq_getElem?_getD, h]
    rw [h1, zero_row]
    simp [ent, Prob.tab, List.getD_eq_getElem?_getD, h]

theorem Prob.tab_const (P : Prob) (k : ℕ) :
    (fun i => ent (P.tab k) i 0) = pre 1 0 fun c => ((P.sec k).var c).a := by
  funext i
  rcases i with _ | _ | c
  · rfl
  · rfl
  · exact P.tab_var k c 0

theorem Prob.tab_t (P : Prob) (k : ℕ) :
    (fun i => ent (P.tab k) i 1) = pre 0 1 fun c => ((P.sec k).var c).b := by
  funext i
  rcases i with _ | _ | c
  · rfl
  · rfl
  · exact P.tab_var k c 1

theorem Prob.tab_mat (P : Prob) (k : ℕ) {n i j : ℕ} (hn : (lowPairs P.L)[n]? = some (i, j)) :
    (fun i => ent (P.tab k) i (n + 2)) = pre 0 0 fun c => ((P.sec k).var c).mat i j := by
  funext a
  rcases a with _ | _ | c
  · rfl
  · rfl
  · refine (P.tab_var k c (n + 2)).trans ?_
    simp [Var.entries, List.getD_eq_getElem?_getD, hn, pre]

theorem Prob.varRow_mat (P : Prob) {m : Chg} (hX : m.X.length = P.L + 1) {D : ℕ} {e : ℤ} {w : Var}
    {n i j : ℕ} (hn : (lowPairs P.L)[n]? = some (i, j)) :
    (P.varRow m D e w).getD (n + 2) 0 =
      D * (pullX P.L m.X w.u i * pullX P.L m.X w.v j +
        pullX P.L m.X w.v i * pullX P.L m.X w.u j) - if i = P.L ∧ j = P.L then 2 * e else 0 := by
  have h1 : (bif Nat.beq i P.L && Nat.beq j P.L then Int.mul 2 e else 0) =
      if i = P.L ∧ j = P.L then 2 * e else 0 := by
    by_cases h1 : i = P.L <;> by_cases h2 : j = P.L <;> simp [h1, h2]
  rw [← h1]
  simp only [← rowComb_pullX hX]
  simp [Prob.varRow, pullRow, List.getD_eq_getElem?_getD, hn]
  rfl

/-- What the check says about a listed line. -/
theorem Prob.lineOk_spec {T : List (List ℤ)} (hT : T = P.tab m.k') (hX : m.X.length = P.L + 1)
    {w : Var} {b : ℕ} (h : P.varRow m 1 0 w = T.getD (b + 2) []) :
    w.a = ((P.sec m.k').var b).a ∧ w.b = ((P.sec m.k').var b).b ∧ ∀ i ≤ P.L, ∀ j ≤ P.L,
      pullX P.L m.X w.u i * pullX P.L m.X w.v j + pullX P.L m.X w.v i * pullX P.L m.X w.u j =
        ((P.sec m.k').var b).mat i j := by
  subst hT
  have hg (j : ℕ) : (P.varRow m 1 0 w).getD j 0 = (((P.sec m.k').var b).entries P.L).getD j 0 := by
    rw [h]
    exact P.tab_var _ _ _
  have h1 := hg 0
  have h2 := hg 1
  have h3 (i : ℕ) (hi : i ≤ P.L) (j : ℕ) (hj : j ≤ i) :
      pullX P.L m.X w.u i * pullX P.L m.X w.v j + pullX P.L m.X w.v i * pullX P.L m.X w.u j =
        ((P.sec m.k').var b).mat i j := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (mem_lowPairs hi hj)
    have h4 := hg (n + 2)
    rw [P.varRow_mat hX hn] at h4
    simpa [Var.entries, List.getD_eq_getElem?_getD, hn] using h4
  refine ⟨by simpa [Prob.varRow, pullRow, Var.entries] using h1,
    by simpa [Prob.varRow, pullRow, Var.entries] using h2, fun i hi j hj => ?_⟩
  rcases le_total j i with hij | hij
  · exact h3 i hi j hij
  · rw [mat_comm, ← h3 j hj i hij]
    ring

theorem unitRow_getD {L i j : ℕ} (hj : j ≤ L) :
    (unitRow L i).getD j 0 = if i = j then 1 else 0 := by
  have h1 : (bif Nat.beq i j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h]
  rw [← h1]
  simp [unitRow, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]

/-- What the check says about a variable that is not a listed line. -/
theorem Prob.formOk_spec {T : List (List ℤ)} (hT : T = P.tab m.k')
    (hX : m.X.length = P.L + 1) {w : Var} {g : ℤ × List (ℕ × ℤ)}
    (hl : ∀ u ∈ g.2, u.1 < (P.sec m.k').K + 2) (h : formComb T g.2 = P.varRow m m.D g.1 w) :
    (∀ u ∈ g.2, u.1 < (P.sec m.k').K + 2) ∧
    fcoef g.2 0 + ∑ c : Fin (P.sec m.k').K, fcoef g.2 (c + 2) * ((P.sec m.k').var c).a =
      m.D * w.a + g.1 * P.s₀ ∧
    fcoef g.2 1 + ∑ c : Fin (P.sec m.k').K, fcoef g.2 (c + 2) * ((P.sec m.k').var c).b =
      m.D * w.b + g.1 * P.s₁ ∧
    ∀ i ≤ P.L, ∀ j ≤ P.L,
      ∑ c : Fin (P.sec m.k').K, fcoef g.2 (c + 2) * ((P.sec m.k').var c).mat i j +
        (if i = P.L ∧ j = P.L then 2 * g.1 else 0) =
      m.D * (pullX P.L m.X w.u i * pullX P.L m.X w.v j +
        pullX P.L m.X w.v i * pullX P.L m.X w.u j) := by
  have hg (j : ℕ) : lsum g.2 (fun i => ent T i j) = (P.varRow m m.D g.1 w).getD j 0 := by
    rw [← h, formComb_getD]
  subst hT
  have h1 := hg 0
  have h2 := hg 1
  rw [P.tab_const, lsum_eq g.2 hl] at h1
  rw [P.tab_t, lsum_eq g.2 hl] at h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  have h3 (i : ℕ) (hi : i ≤ P.L) (j : ℕ) (hj : j ≤ i) :
      ∑ c : Fin (P.sec m.k').K, fcoef g.2 (c + 2) * ((P.sec m.k').var c).mat i j +
        (if i = P.L ∧ j = P.L then 2 * g.1 else 0) =
      m.D * (pullX P.L m.X w.u i * pullX P.L m.X w.v j +
        pullX P.L m.X w.v i * pullX P.L m.X w.u j) := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (mem_lowPairs hi hj)
    have h4 := hg (n + 2)
    rw [P.tab_mat _ hn, lsum_eq g.2 hl, P.varRow_mat hX hn] at h4
    simp only [mul_zero, zero_add] at h4
    rw [h4]
    ring
  refine ⟨hl, h1, h2, fun i hi j hj => ?_⟩
  rcases le_total j i with hij | hij
  · exact h3 i hi j hij
  · have h4 := h3 j hj i hij
    have h5 (c : ℕ) := mat_comm ((P.sec m.k').var c) i j
    simp only [h5, and_comm (a := i = P.L)]
    rw [h4]
    ring

/-- What the check says. -/
structure Prob.ChgOk (P : Prob) (m : Chg) : Prop where
  row : ∀ j ≤ P.L, ent m.X P.L j = (if j = P.L then 1 else 0) ∧
    ent m.Y P.L j = if j = P.L then 1 else 0
  inv : ∀ i ≤ P.L, ∀ j ≤ P.L,
    sumR (P.L + 1) (fun a => ent m.X i a * ent m.Y a j) = if i = j then 1 else 0
  fst : (m.ls.map Prod.fst).Nodup
  snd : (m.ls.map Prod.snd).Nodup
  line : ∀ w ∈ m.ls, w.1 < (P.sec m.k).N ∧ w.2 < (P.sec m.k').N ∧
    ((P.sec m.k').var w.2).isLine P.L = true ∧
    ((P.sec m.k).var w.1).a = ((P.sec m.k').var w.2).a ∧
    ((P.sec m.k).var w.1).b = ((P.sec m.k').var w.2).b ∧ ∀ i ≤ P.L, ∀ j ≤ P.L,
      pullX P.L m.X ((P.sec m.k).var w.1).u i * pullX P.L m.X ((P.sec m.k).var w.1).v j +
        pullX P.L m.X ((P.sec m.k).var w.1).v i * pullX P.L m.X ((P.sec m.k).var w.1).u j =
          ((P.sec m.k').var w.2).mat i j
  span : spanOk P.L (m.ls.map fun w => ((P.sec m.k').var w.2).u) m.E m.C = true
  den : m.D ≠ 0
  len : m.gs.length = (P.sec m.k).K
  form : ∀ a < (P.sec m.k).K, a ∉ m.ls.map Prod.fst →
    (∀ u ∈ (m.form a).2, u.1 < (P.sec m.k').K + 2) ∧
    fcoef (m.form a).2 0 + ∑ c : Fin (P.sec m.k').K, m.chA a c * ((P.sec m.k').var c).a =
      m.D * ((P.sec m.k).var a).a + (m.form a).1 * P.s₀ ∧
    fcoef (m.form a).2 1 + ∑ c : Fin (P.sec m.k').K, m.chA a c * ((P.sec m.k').var c).b =
      m.D * ((P.sec m.k).var a).b + (m.form a).1 * P.s₁ ∧
    ∀ i ≤ P.L, ∀ j ≤ P.L,
      ∑ c : Fin (P.sec m.k').K, m.chA a c * ((P.sec m.k').var c).mat i j +
        (if i = P.L ∧ j = P.L then 2 * (m.form a).1 else 0) =
      m.D * (pullX P.L m.X ((P.sec m.k).var a).u i * pullX P.L m.X ((P.sec m.k).var a).v j +
        pullX P.L m.X ((P.sec m.k).var a).v i * pullX P.L m.X ((P.sec m.k).var a).u j)

/-- **The check is right.** -/
theorem Prob.good {T : List (List ℤ)} (hT : T = P.tab m.k') (h : P.chOk T m = true) :
    P.ChgOk m := by
  simp only [Prob.chOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hX, hY, hXL, hYL, hXY, hnd, hnd', hls, hsp, hD, hlen, hform⟩ := h
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun i hi j hj => ?_, hnd, hnd', fun w hw => ?_, hsp, hD, hlen,
    fun a ha hl => ?_⟩
  · rw [ent, hXL, unitRow_getD hj]
    exact if_congr eq_comm rfl rfl
  · rw [ent, hYL, unitRow_getD hj]
    exact if_congr eq_comm rfl rfl
  · have h1 := of_decide_eq_true
      (List.all_eq_true.1 hXY i (List.mem_range.2 (Nat.lt_succ_of_le hi)))
    rw [← unitRow_getD hj, ← h1, rowComb_pullX hY]
    rfl
  · have h1 := List.all_eq_true.1 hls w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2.1, P.lineOk_spec hT hX h1.2.2.2⟩
  · have h1 := List.all_eq_true.1 hform a (List.mem_range.2 ha)
    rw [Bool.or_eq_true] at h1
    have h2 := h1.resolve_left fun h2 => hl (by
      obtain ⟨w, hw, h3⟩ := List.any_eq_true.1 h2
      exact List.mem_map.2 ⟨w, hw, Nat.eq_of_beq_eq_true h3⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
    exact P.formOk_spec hT hX (fun u hu => Nat.blt_eq.mp (h2.1 u hu)) h2.2

theorem fs_getD (a : ℕ) : m.fs.getD a [] = (m.form a).2.map fun u => (formKey u.1, u.2) := by
  rw [Chg.fs, Chg.form, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases m.gs[a]? <;> rfl

theorem isForm_fs {a : ℕ} (hl : ∀ u ∈ (m.form a).2, u.1 < (P.sec m.k').K + 2) :
    IsForm (P.sec m.k').K (m.fs.getD a []) := by
  intro u hu
  rw [fs_getD] at hu
  obtain ⟨⟨i, z⟩, hv, rfl⟩ := List.mem_map.1 hu
  rcases i with _ | i
  · exact .inl rfl
  · exact .inr ⟨i, by have := hl _ hv; omega, rfl⟩

theorem keyMon_pow {K i : ℕ} (hi : i ≤ K) : keyMon K t (16 ^ i) = digVar K t i := by
  have := keyMon_add (K := K) (t := t) (e := 0) (i := i) (by simp [dgt]) hi
  rwa [zero_add, keyMon_zero, one_mul] at this

/-- The polynomial of the form of a variable. -/
theorem evalL_fs {a : ℕ} (hl : ∀ u ∈ (m.form a).2, u.1 < (P.sec m.k').K + 2) :
    evalL (P.sec m.k').K t (m.fs.getD a []) =
    ∑ c : Fin (P.sec m.k').K, MvPolynomial.C (m.chA a c : ℝ) * MvPolynomial.X c +
      MvPolynomial.C ((fcoef (m.form a).2 0 : ℝ) + fcoef (m.form a).2 1 * t) := by
  rw [fs_getD]
  simp only [Chg.chA]
  generalize (m.form a).2 = l at hl
  induction l with
  | nil => simp [evalL, fcoef, lsum]
  | cons u l ih =>
    have h1 (g : ℕ → ℤ) : lsum (u :: l) g = u.2 * g u.1 + lsum l g := by simp [lsum]
    have h2 := hl u List.mem_cons_self
    rw [List.map_cons, evalL_cons, ih fun v hv => hl v (List.mem_cons_of_mem _ hv)]
    simp only [fcoef, h1]
    obtain ⟨i, z⟩ := u
    push_cast
    simp only [map_add, add_mul, Finset.sum_add_distrib, map_mul]
    rcases i with _ | _ | c
    · simp [formKey, keyMon_zero]
      ring
    · have h3 := keyMon_pow (t := t) (Nat.zero_le (P.sec m.k').K)
      rw [pow_zero, digVar, ite_eq_left rfl] at h3
      simp [formKey, h3]
      ring
    · have h3 : c < (P.sec m.k').K := by simpa using h2
      have h4 : ∑ x : Fin (P.sec m.k').K, (MvPolynomial.C (z : ℝ) *
          MvPolynomial.C (((bif Nat.beq (c + 2) (x + 2) then 1 else 0 : ℤ)) : ℝ)) *
            MvPolynomial.X x = MvPolynomial.C (z : ℝ) * MvPolynomial.X ⟨c, h3⟩ := by
        rw [Finset.sum_eq_single_of_mem ⟨c, h3⟩ (Finset.mem_univ _) fun b _ hb => by
          have : Nat.beq (c + 2) (b + 2) = false := by
            rw [← Bool.not_eq_true]
            exact fun h => hb (Fin.ext (by simpa using (Nat.eq_of_beq_eq_true h).symm))
          rw [this]
          simp]
        simp
      rw [h4, formKey, keyMon_pow h3, digVar, ite_eq_right (Nat.succ_ne_zero _),
        dite_eq_left (by simpa using h3)]
      simp
      ring

/-- **The change of the momenta for the values**: the variables outside the list of lines have
powers at most `0`, and `n'` has the powers of the lines. -/
theorem Prob.change_val (h : P.ChgOk m) (hd : 0 < d)
    (ht : 0 ≤ t) (hF : P.Fine d t m.k) (hF' : P.Fine d t m.k')
    {n : Fin (P.sec m.k).K → ℤ} {n' : Fin (P.sec m.k').K → ℤ}
    (hn : ∀ a : Fin (P.sec m.k).K, (a : ℕ) ∉ m.ls.map Prod.fst → n a ≤ 0)
    (hf : ∀ w ∈ m.ls, ∀ (a : Fin (P.sec m.k).K) (b : Fin (P.sec m.k').K),
      (a : ℕ) = w.1 → (b : ℕ) = w.2 → n' b = n a)
    (h0 : ∀ b : Fin (P.sec m.k').K, (b : ℕ) ∉ m.ls.map Prod.snd → n' b = 0) :
    (m.D : ℂ) ^ (∑ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K =>
        (a : ℕ) ∉ m.ls.map Prod.fst, (-n a).toNat) * P.val d t m.k n =
      ((P.sec m.k').form P.L t).polyVal (P.sec m.k').lines d (P.sq t) n'
        (∏ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K => (a : ℕ) ∉ m.ls.map Prod.fst,
          evalL (P.sec m.k').K t (m.fs.getD a []) ^ (-n a).toNat) := by
  classical
  have hD : (m.D : ℝ) ≠ 0 := by exact_mod_cast h.den
  have hform (a : Fin (P.sec m.k).K) (ha : (a : ℕ) ∉ m.ls.map Prod.fst) :=
    h.form a a.2 ha
  obtain ⟨hrow, hXY, hnd, hnd', hls, hsp, -, -, -⟩ := h
  have hw (i : Fin m.ls.length) := hls _ (List.get_mem m.ls i)
  have hinj {f : ℕ × ℕ → ℕ} (hf : (m.ls.map f).Nodup) {i j : Fin m.ls.length}
      (h : f (m.ls.get i) = f (m.ls.get j)) : i = j :=
    (List.nodup_iff_injective_get.1 hf.of_map)
      (List.inj_on_of_nodup_map hf (List.get_mem _ _) (List.get_mem _ _) h)
  let g : Fin m.ls.length ↪ Fin (P.sec m.k).K :=
    ⟨fun i => ⟨(m.ls.get i).1, (hw i).1.trans_le (Nat.le_add_right _ _)⟩, fun i j hij =>
      hinj hnd (congrArg Fin.val hij)⟩
  let g' : Fin m.ls.length ↪ Fin (P.sec m.k').K :=
    ⟨fun i => ⟨(m.ls.get i).2, (hw i).2.1.trans_le (Nat.le_add_right _ _)⟩, fun i j hij =>
      hinj hnd' (congrArg Fin.val hij)⟩
  have hg (a : Fin (P.sec m.k).K) : a ∈ range g ↔ (a : ℕ) ∈ m.ls.map Prod.fst := by
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map_of_mem (List.get_mem _ _)
    · intro h
      obtain ⟨w, hw, h⟩ := List.mem_map.1 h
      obtain ⟨i, rfl⟩ := List.get_of_mem hw
      exact ⟨i, Fin.ext h⟩
  have hg' (a : Fin (P.sec m.k').K) : a ∈ range g' ↔ (a : ℕ) ∈ m.ls.map Prod.snd := by
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map_of_mem (List.get_mem _ _)
    · intro h
      obtain ⟨w, hw, h⟩ := List.mem_map.1 h
      obtain ⟨i, rfl⟩ := List.get_of_mem hw
      exact ⟨i, Fin.ext h⟩
  -- the matrices of the change
  let X : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := of fun i j => (ent m.X i j : ℝ)
  let M : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := of fun i j => (ent m.Y i j : ℝ)
  have hXM : X * M = 1 := by
    ext i j
    have h1 := hXY i (Nat.lt_succ_iff.1 i.2) j (Nat.lt_succ_iff.1 j.2)
    rw [sumR_eq] at h1
    have h2 := congrArg (Int.cast (R := ℝ)) h1
    push_cast at h2
    rw [Matrix.mul_apply, one_apply]
    simp only [X, M, of_apply]
    rw [h2]
    exact if_congr Fin.ext_iff.symm rfl rfl
  have hM (j : Fin (P.L + 1)) : M (Fin.last P.L) j = if j = Fin.last P.L then 1 else 0 := by
    have h1 := congrArg (Int.cast (R := ℝ)) (hrow j (Nat.lt_succ_iff.1 j.2)).2
    push_cast at h1
    simp only [M, of_apply, Fin.val_last]
    rw [h1]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_last]) rfl rfl
  have hMX : Mᵀ * Xᵀ = 1 := by rw [← transpose_mul, hXM, transpose_one]
  have hext : Mᵀ * extSq P.L * M = extSq P.L := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem (Fin.last P.L) (Finset.mem_univ _) fun a _ ha => by
        rw [extSq, single_mul_apply_of_ne _ _ _ _ _ ha, mul_zero],
      extSq, single_mul_apply_same, one_mul, transpose_apply, hM, hM, single_apply]
    by_cases hi : i = Fin.last P.L <;> by_cases hj : j = Fin.last P.L <;>
      simp [hi, hj, eq_comm (a := Fin.last P.L)]
  have hpull (a : Fin (P.sec m.k).K) (i j : Fin (P.L + 1)) :
      (Xᵀ * ((P.sec m.k).form P.L t).B a * X) i j =
      ((pullX P.L m.X ((P.sec m.k).var a).u i * pullX P.L m.X ((P.sec m.k).var a).v j +
        pullX P.L m.X ((P.sec m.k).var a).v i * pullX P.L m.X ((P.sec m.k).var a).u j : ℤ) :
            ℝ) / 2 := by
    have h1 (u : List ℤ) (j : ℕ) (hj : j < P.L + 1) :
        ((List.range (P.L + 1)).map (pullX P.L m.X u)).getD j 0 = pullX P.L m.X u j := by
      simp [List.getD_eq_getElem?_getD, hj]
    have h2 := mat_pull (S := P.sec m.k) (L := P.L) (t := t) a (A := m.X)
      (w := ⟨0, 0, (List.range (P.L + 1)).map (pullX P.L m.X ((P.sec m.k).var a).u),
        (List.range (P.L + 1)).map (pullX P.L m.X ((P.sec m.k).var a).v)⟩)
      (fun j hj => h1 _ j hj) (fun j hj => h1 _ j hj) i j
    rw [show Xᵀ * ((P.sec m.k).form P.L t).B a * X = _ from rfl, h2]
    simp only [Var.mat, h1 _ _ i.2, h1 _ _ j.2]
  have hback (B : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ) : Mᵀ * (Xᵀ * B * X) * M = B := by
    calc Mᵀ * (Xᵀ * B * X) * M = (Mᵀ * Xᵀ) * B * (X * M) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hMX, hXM, Matrix.one_mul, Matrix.mul_one]
  -- the change for the forms
  let Λ (a : Fin (P.sec m.k).K) (c : Fin (P.sec m.k').K) : ℝ :=
    if h : a ∈ range g then (if c = g' h.choose then 1 else 0) else (m.chA a c : ℝ) / m.D
  let e (a : Fin (P.sec m.k).K) : ℝ :=
      if a ∈ range g then 0 else ((m.form a).1 : ℝ) / m.D
  let v (a : Fin (P.sec m.k).K) : ℝ := if a ∈ range g then 0 else
    ((P.sec m.k).form P.L t).m a - ∑ c : Fin (P.sec m.k').K, (m.chA a c :
        ℝ) / m.D * ((P.sec m.k').form P.L t).m c
  have hΛ (i : Fin m.ls.length) (c : Fin (P.sec m.k').K) :
      Λ (g i) c = if c = g' i then 1 else 0 := by
    have h1 : g i ∈ range g := ⟨i, rfl⟩
    simp only [Λ, dite_eq_left h1]
    rw [g.injective h1.choose_spec]
  have hC : GaussForm.Change ((P.sec m.k).form P.L t) ((P.sec m.k').form P.L t) g g' M Λ e v := by
    refine ⟨fun j => ?_, ?_, ?_, fun a => ?_, fun a => ?_, hΛ, fun i => ?_, fun i => ?_⟩
    · rw [hM, ite_eq_right (Fin.castSucc_lt_last j).ne]
    · rw [hM, ite_eq_left rfl, one_pow]
    · let X₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent m.X i j
      let Y₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent m.Y i j
      have h1 : X₀ * Y₀ = 1 := by
        ext i j
        have h2 := hXY i i.2.le j j.2.le
        rw [sumR_eq, Fin.sum_univ_castSucc, Fin.val_last, (hrow j j.2.le).2,
          ite_eq_right j.2.ne, mul_zero, add_zero] at h2
        rw [Matrix.mul_apply, one_apply]
        exact h2.trans (if_congr Fin.ext_iff.symm rfl rfl)
      have h3 : |Y₀.det| = 1 := Int.isUnit_iff_abs_eq.1
        (IsUnit.of_mul_eq_one _ (by rw [mul_comm, ← det_mul, h1, det_one]))
      have h4 : loopBlock M = Y₀.map (Int.castRingHom ℝ) := rfl
      rw [h4, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      have h5 := congrArg (Int.cast (R := ℝ)) h3
      simpa using h5
    · by_cases ha : a ∈ range g
      · obtain ⟨i, rfl⟩ := ha
        have h1 : ∑ c, Λ (g i) c • ((P.sec m.k').form P.L t).B c =
            ((P.sec m.k').form P.L t).B (g' i) := by
          simp only [hΛ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
        have h2 : ((P.sec m.k').form P.L t).B (g' i) =
            Xᵀ * ((P.sec m.k).form P.L t).B (g i) * X := by
          ext x y
          rw [hpull, Sec.form_apply]
          have h3 : pullX P.L m.X ((P.sec m.k).var (g i)).u x *
              pullX P.L m.X ((P.sec m.k).var (g i)).v y +
                pullX P.L m.X ((P.sec m.k).var (g i)).v x *
                  pullX P.L m.X ((P.sec m.k).var (g i)).u y =
                    ((P.sec m.k').var (g' i)).mat x y := by
            exact (hw i).2.2.2.2.2 x (Nat.lt_succ_iff.1 x.2) y (Nat.lt_succ_iff.1 y.2)
          exact congrArg (fun z : ℤ => (z : ℝ) / 2) h3.symm
        rw [h1, h2, hback]
        simp [e]
      · have h1 : ∑ c, Λ a c • ((P.sec m.k').form P.L t).B c =
            Xᵀ * ((P.sec m.k).form P.L t).B a * X - e a • extSq P.L := by
          ext x y
          have h3 := congrArg (Int.cast (R := ℝ)) ((hform a fun h => ha ((hg a).2 h)).2.2.2
            x (Nat.lt_succ_iff.1 x.2) y (Nat.lt_succ_iff.1 y.2))
          rw [Matrix.sub_apply, hpull, Matrix.smul_apply, extSq_apply, Matrix.sum_apply]
          simp only [Λ, dite_eq_right ha, e, ite_eq_right ha, Matrix.smul_apply, smul_eq_mul,
            Sec.form_apply]
          have h4 : ∑ c : Fin (P.sec m.k').K, (m.chA a c :
              ℝ) / m.D * ((((P.sec m.k').var c).mat x y : ℝ) / 2) =
              (∑ c : Fin (P.sec m.k').K, (m.chA a c :
                  ℝ) * ((P.sec m.k').var c).mat x y) / m.D / 2 := by
            rw [Finset.sum_div, Finset.sum_div]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [h4]
          push_cast at h3 ⊢
          refine mul_left_cancel₀ hD ?_
          field_simp
          split_ifs at h3 ⊢ <;> linear_combination h3
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, hback, Matrix.mul_smul, Matrix.smul_mul, hext,
          sub_add_cancel]
    · by_cases ha : a ∈ range g
      · obtain ⟨i, rfl⟩ := ha
        simp only [hΛ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp only [v, ite_eq_left (show g i ∈ range g from ⟨i, rfl⟩), add_zero, Sec.form_m]
        have h1 : ((P.sec m.k).var (g i)).a = ((P.sec m.k').var (g' i)).a := (hw i).2.2.2.1
        have h2 : ((P.sec m.k).var (g i)).b = ((P.sec m.k').var (g' i)).b := (hw i).2.2.2.2.1
        rw [h1, h2]
      · simp only [Λ, dite_eq_right ha, v, ite_eq_right ha]
        ring
    · simp [e]
    · simp [v]
  have hl' : ((P.sec m.k').form P.L t).Lines g' (P.sq t) := by
    refine Sec.lines_of_span hsp (fun u hu => ?_) (fun i => (hw i).2.2.1) ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨i, rfl⟩ := List.get_of_mem hw
    exact ⟨i, rfl⟩
  have hr' : range g' ⊆ range (P.sec m.k').lines :=
      fun b ⟨i, hi⟩ => mem_range_lines.2 (hi ▸ (hw i).2.1)
  have hr : range g ⊆ range (P.sec m.k).lines := fun b ⟨i, hi⟩ => mem_range_lines.2 (hi ▸ (hw i).1)
  have hl : ((P.sec m.k).form P.L t).Lines g (P.sq t) :=
      hC.lines hl' ((P.sec m.k).form_symm P.L t) fun i => by
    obtain ⟨j, hj⟩ := hr ⟨i, rfl⟩
    rw [← hj]
    exact hF.1.line j
  have hsub (n : Fin (P.sec m.k').K → ℤ) (hn : GaussForm.Off g' n) :=
    hF'.2.val_sub hd hF'.1 hl' hr' hn
  have hv' : ((P.sec m.k').form P.L t).Valued g' d (P.sq t) := fun n hn => ⟨_, (hsub n hn).2⟩
  have hoff : GaussForm.Off g n := fun a ha => hn a fun h => ha ((hg a).2 h)
  have hoff' (b : Fin (P.sec m.k').K) (hb : b ∉ range g') : n' b = 0 :=
      h0 b fun h => hb ((hg' b).2 h)
  have h1 := hC.val_eq hd hl' hv' hoff (n' := n')
    (fun i => hf _ (List.get_mem m.ls i) _ _ rfl rfl) hoff'
  have h2 : ((P.sec m.k').form P.L t).polyVal g' d (P.sq t) n' =
      ((P.sec m.k').form P.L t).polyVal (P.sec m.k').lines d
      (P.sq t) n' := by
    funext r
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← (hsub _ fun b hb => ?_).1]
    simp only [hoff' b hb]
    omega
  rw [h2] at h1
  have h3 : P.val d t m.k n = ((P.sec m.k).form P.L t).val g d (P.sq t) n :=
    (hF.2.val_sub hd hF.1 hl hr hoff).1
  have h4 (a : Fin (P.sec m.k).K) (ha : a ∉ range g) :
      evalL (P.sec m.k').K t (m.fs.getD a []) = MvPolynomial.C (m.D : ℝ) *
        GaussForm.changeForm Λ (fun b => P.sq t * e b + v b) a := by
    rw [evalL_fs (hform a fun h => ha ((hg a).2 h)).1, GaussForm.changeForm, mul_add,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Λ, dite_eq_right ha]
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hD]
    · rw [← map_mul]
      congr 1
      simp only [e, v, ite_eq_right ha, Sec.form_m]
      have h5 : ∑ c : Fin (P.sec m.k').K, (m.chA a c : ℝ) / m.D *
          (((P.sec m.k').var c).a + ((P.sec m.k').var c).b * t) =
            (∑ c : Fin (P.sec m.k').K, (m.chA a c : ℝ) * ((P.sec m.k').var c).a +
              (∑ c : Fin (P.sec m.k').K, (m.chA a c :
                  ℝ) * ((P.sec m.k').var c).b) * t) / m.D := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun c _ => by ring
      obtain ⟨-, h6, h7, -⟩ := hform a fun h => ha ((hg a).2 h)
      have h6 := congrArg (Int.cast (R := ℝ)) h6
      have h7 := congrArg (Int.cast (R := ℝ)) h7
      rw [h5, Prob.sq]
      push_cast [Chg.chA] at h6 h7 ⊢
      field_simp
      linear_combination h6 + t * h7
  have h5 : (Finset.univ.filter fun a : Fin (P.sec m.k).K => (a : ℕ) ∉ m.ls.map Prod.fst) =
      Finset.univ.filter fun a => a ∉ range g :=
    Finset.filter_congr fun a _ => not_congr (hg a).symm
  have h6 : (∏ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K => a ∉ range g,
      evalL (P.sec m.k').K t (m.fs.getD a []) ^ (-n a).toNat) =
        MvPolynomial.C ((m.D : ℝ) ^ ∑ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K =>
          a ∉ range g, (-n a).toNat) *
        ∏ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K => a ∉ range g,
          GaussForm.changeForm Λ (fun b => P.sq t * e b + v b) a ^ (-n a).toNat := by
    rw [map_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [h4 a (Finset.mem_filter.1 ha).2, mul_pow]
  rw [h3, h1, h5, h6, polyVal_C_mul]
  push_cast
  rfl

/-! ### The relation as a list -/

/-- The combination of values that a list describes. -/
theorem polyVal_evalL {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (n : Fin K → ℤ) (l : List (ℕ × ℤ)) : E.polyVal g d s n (evalL K t l) =
      (l.map fun u => (u.2 : ℂ) * (t : ℂ) ^ (u.1 % 16) *
        E.val g d s fun b => n b - dgt (u.1 / 16) b).sum := by
  have hm (α : Fin K →₀ ℕ) (r : ℝ) :
      E.polyVal g d s n (MvPolynomial.monomial α r) = r * E.val g d s fun b => n b - α b := by
    classical
    by_cases hr : r = 0
    · simp [hr, GaussForm.polyVal]
    · rw [GaussForm.polyVal, MvPolynomial.support_monomial, ite_eq_right hr,
        Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  induction l with
  | nil => simp [GaussForm.polyVal]
  | cons u l ih =>
    rw [evalL_cons, polyVal_add, ih, polyVal_C_mul, keyMon, hm, List.map_cons, List.sum_cons]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, dgt_succ, dgt_zero]
    push_cast
    rw [mul_assoc]

theorem digSum_eq : ∀ n w : ℕ, digSum n w = ∑ a : Fin n, dgt w a
  | 0, _ => rfl
  | n + 1, w => by
    rw [digSum, digSum_eq n, Fin.sum_univ_succ, Fin.val_zero, dgt_zero]
    simp only [Fin.val_succ, dgt_succ]

/-- The digits of the keys are at most the sum of the powers of the numerators. -/
theorem Prob.expn_keys (h : P.ChgOk m) {w : ℕ}
    (hw : ∀ a ∈ m.ls.map Prod.fst, dgt w a = 0) (hr : digSum (P.sec m.k).K w ≤ 15) :
    evalL (P.sec m.k').K t (expn m.fs w) = ∏ a : Fin (P.sec m.k).K,
        evalL (P.sec m.k').K t (m.fs.getD a []) ^ dgt w a ∧
      KeysLe (P.sec m.k').K (digSum (P.sec m.k).K w) (expn m.fs w) := by
  have hlen : m.fs.length = (P.sec m.k).K := by rw [Chg.fs, List.length_map, h.len]
  obtain ⟨h1, h2⟩ := expn_eval (K := (P.sec m.k').K) (t := t) m.fs w (fun a ha h0 =>
    isForm_fs (h.form a (ha.trans_eq hlen) fun h3 => h0 (hw a h3)).1)
    (by rwa [hlen])
  rw [hlen] at h1 h2
  exact ⟨by rw [h1, Finset.prod_range], h2⟩

/-- **The relation of a change of the momenta** for all labels: `w` has the powers of the
numerators in its digits, and `n'` has the powers of the lines. -/
theorem Prob.move (h : P.ChgOk m) (hd : 0 < d)
    (ht : 0 ≤ t) (hF : P.Fine d t m.k) (hF' : P.Fine d t m.k')
    {n : Fin (P.sec m.k).K → ℤ} {n' : Fin (P.sec m.k').K → ℤ} {w : ℕ}
    (hw : ∀ a ∈ m.ls.map Prod.fst, dgt w a = 0)
    (hn : ∀ a : Fin (P.sec m.k).K, (a : ℕ) ∉ m.ls.map Prod.fst → n a = -dgt w a)
    (hf : ∀ w ∈ m.ls, ∀ (a : Fin (P.sec m.k).K) (b : Fin (P.sec m.k').K),
      (a : ℕ) = w.1 → (b : ℕ) = w.2 → n' b = n a)
    (h0 : ∀ b : Fin (P.sec m.k').K, (b : ℕ) ∉ m.ls.map Prod.snd → n' b = 0)
    (hr : digSum (P.sec m.k).K w ≤ 15) :
    (m.D : ℂ) ^ digSum (P.sec m.k).K w * P.val d t m.k n =
      ((expn m.fs w).map fun u => (u.2 : ℂ) * (t : ℂ) ^ (u.1 % 16) *
        P.val d t m.k' fun b => n' b - dgt (u.1 / 16) b).sum := by
  have h1 := P.change_val h hd ht hF hF' (n := n) (n' := n')
    (fun a ha => by rw [hn a ha]; omega) hf h0
  have h2 (a : Fin (P.sec m.k).K) (ha : (a : ℕ) ∉ m.ls.map Prod.fst) :
      (-n a).toNat = dgt w a := by rw [hn a ha]; simp
  have h3 : ∑ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K =>
      (a : ℕ) ∉ m.ls.map Prod.fst, (-n a).toNat = digSum (P.sec m.k).K w := by
    rw [digSum_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · exact (hw a ha).symm
    · exact h2 a ha
  have h4 : (∏ a ∈ Finset.univ.filter fun a : Fin (P.sec m.k).K =>
      (a : ℕ) ∉ m.ls.map Prod.fst, evalL (P.sec m.k').K t (m.fs.getD a []) ^ (-n a).toNat) =
        evalL (P.sec m.k').K t (expn m.fs w) := by
    rw [(P.expn_keys h hw hr).1, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [hw a ha, pow_zero]
    · rw [h2 a ha]
  rw [h3, h4, polyVal_evalL] at h1
  exact h1

/-! ### Packed labels -/

/-- The number with the digits `f 0, ..., f (N - 1)`. -/
def packD : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | N + 1, f => f 0 + 16 * packD N fun a => f (a + 1)

theorem packD_lt : ∀ (N : ℕ) (f : ℕ → ℕ), (∀ a < N, f a < 16) → packD N f < 16 ^ N
  | 0, _, _ => by simp [packD]
  | N + 1, f, h => by
    have h1 := packD_lt N (fun a => f (a + 1)) fun a ha => h (a + 1) (by omega)
    have h2 := h 0 (by omega)
    rw [packD, pow_succ']
    omega

theorem dgt_packD : ∀ (N : ℕ) (f : ℕ → ℕ), (∀ a < N, f a < 16) → ∀ a < N,
    dgt (packD N f) a = f a
  | 0, _, _, a, ha => absurd ha a.not_lt_zero
  | N + 1, f, h, a, ha => by
    have h2 := h 0 (by omega)
    rcases a with _ | a
    · rw [dgt_zero, packD]
      omega
    · rw [dgt_succ, packD, show (f 0 + 16 * packD N fun a => f (a + 1)) / 16 =
        packD N fun a => f (a + 1) by omega]
      exact dgt_packD N (fun a => f (a + 1)) (fun a ha => h (a + 1) (by omega)) a (by omega)

/-- **The powers of the numerators** of a packed label, for the change `m`. -/
def Chg.num (m : Chg) (N κ : ℕ) : ℕ :=
  packD N fun a => if a ∈ m.ls.map Prod.fst then 0 else 6 - dgt κ a

/-- The digit `b` of the label with the powers of the lines. -/
def Chg.dig (m : Chg) (κ b : ℕ) : ℕ :=
  match m.ls.find? fun w => decide (w.2 = b) with
  | some w => dgt κ w.1
  | none => 6

/-- **The packed label of the new family with the powers of the lines.** -/
def Chg.base (m : Chg) (N κ : ℕ) : ℕ := m.k' * 16 ^ N + packD N (m.dig κ)

theorem Chg.dig_lt (m : Chg) (κ b : ℕ) : m.dig κ b < 16 := by
  rw [Chg.dig]
  split
  · exact dgt_lt _ _
  · norm_num

theorem Chg.dgt_base (m : Chg) (N κ : ℕ) {b : ℕ} (hb : b < N) :
    dgt (m.base N κ) b = m.dig κ b := by
  rw [Chg.base, dgt_add_mul _ N _ b hb, dgt_packD N _ (fun a _ => m.dig_lt κ a) b hb]

theorem Chg.base_div (m : Chg) (N κ : ℕ) : m.base N κ / 16 ^ N = m.k' := by
  have h1 := packD_lt N (m.dig κ) fun a _ => m.dig_lt κ a
  rw [Chg.base, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]

/-- Lowering the digits of a label. -/
theorem label_sub : ∀ (N κ e : ℕ), e < 16 ^ N → (∀ a < N, dgt e a ≤ dgt κ a) → e ≤ κ ∧
    (κ - e) / 16 ^ N = κ / 16 ^ N ∧ ∀ a < N, dgt (κ - e) a = dgt κ a - dgt e a
  | 0, κ, e, he, _ => by
    obtain rfl : e = 0 := by simpa using he
    exact ⟨Nat.zero_le _, rfl, fun a ha => absurd ha a.not_lt_zero⟩
  | N + 1, κ, e, he, h => by
    obtain ⟨h1, h2, h3⟩ := label_sub N (κ / 16) (e / 16) (by rw [pow_succ'] at he; omega)
      fun a ha => by
        have := h (a + 1) (by omega)
        rwa [dgt_succ, dgt_succ] at this
    have h0 := h 0 (by omega)
    rw [dgt_zero, dgt_zero] at h0
    have h4 : (κ - e) / 16 = κ / 16 - e / 16 := by omega
    refine ⟨by omega, ?_, fun a ha => ?_⟩
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, h4, h2, Nat.div_div_eq_div_mul]
    · rcases a with _ | a
      · rw [dgt_zero, dgt_zero, dgt_zero]
        omega
      · rw [dgt_succ, dgt_succ, dgt_succ, h4]
        exact h3 a (by omega)

/-- **The relation of a change of the momenta for packed labels.** The powers of the variables that
are not listed are at most `0`, and their sum is `-r` with `r ≤ 6`. The digits of the listed lines
are at least `r`, so their powers are at least `r - 6`. The list `expn m.fs (m.num N κ)` depends
only on the change and on the powers of the variables that are not listed. -/
theorem Prob.move_pack {N κ : ℕ} (h : P.ChgOk m)
    (hd : 0 < d) (ht : 0 ≤ t) (hF : P.Fine d t m.k) (hF' : P.Fine d t m.k')
    (hN : (P.sec m.k).K = N) (hN' : (P.sec m.k').K = N) (hκ : κ / 16 ^ N = m.k)
    (hl : ∀ a < N, a ∈ m.ls.map Prod.fst → digSum N (m.num N κ) ≤ dgt κ a)
    (hn : ∀ a < N, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum N (m.num N κ) ≤ 6) :
    (m.D : ℂ) ^ digSum N (m.num N κ) * P.packVal N d t κ =
      ((expn m.fs (m.num N κ)).map fun u => (u.2 : ℂ) * (t : ℂ) ^ (u.1 % 16) *
        P.packVal N d t (m.base N κ - u.1 / 16)).sum := by
  have hnd' := h.snd
  have hls := h.line
  have hw (a : ℕ) (ha : a < N) : dgt (m.num N κ) a =
      if a ∈ m.ls.map Prod.fst then 0 else 6 - dgt κ a :=
    dgt_packD N _ (fun a _ => by split_ifs <;> omega) a ha
  have hw0 (a : ℕ) (ha : a ∈ m.ls.map Prod.fst) : dgt (m.num N κ) a = 0 := by
    obtain ⟨w, h1, rfl⟩ := List.mem_map.1 ha
    rw [hw _ (((hls w h1).1.trans_le (Nat.le_add_right _ _)).trans_eq hN), ite_eq_left ha]
  have hdig (w : ℕ × ℕ) (hw : w ∈ m.ls) : m.dig κ w.2 = dgt κ w.1 := by
    rw [Chg.dig]
    cases h1 : m.ls.find? fun v => decide (v.2 = w.2) with
    | none => exact absurd (decide_eq_true (rfl : w.2 = w.2)) (List.find?_eq_none.1 h1 w hw)
    | some v =>
      have h2 := List.find?_some h1
      have h3 := List.inj_on_of_nodup_map hnd' (List.mem_of_find?_eq_some h1) hw
        (by simpa using h2)
      rw [h3]
  have hdig0 (b : ℕ) (hb : b ∉ m.ls.map Prod.snd) : m.dig κ b = 6 := by
    rw [Chg.dig]
    cases h1 : m.ls.find? fun v => decide (v.2 = b) with
    | none => rfl
    | some v =>
      have h2 : v.2 = b := by simpa using List.find?_some h1
      exact absurd (h2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h1)) hb
  have hdig6 (b : ℕ) : digSum N (m.num N κ) ≤ m.dig κ b := by
    by_cases hb : b ∈ m.ls.map Prod.snd
    · obtain ⟨w, h1, rfl⟩ := List.mem_map.1 hb
      rw [hdig w h1]
      exact hl _ (((hls w h1).1.trans_le (Nat.le_add_right _ _)).trans_eq hN)
        (List.mem_map_of_mem h1)
    · exact hr.trans_eq (hdig0 b hb).symm
  have h1 := P.move h hd ht hF hF' (n := idx _ κ) (n' := fun b => (m.dig κ b : ℤ) - 6)
    (w := m.num N κ) hw0 (fun a ha => ?_) (fun w hw a b ha hb => ?_) (fun b hb => ?_)
    (by rw [hN]; omega)
  · rw [P.packVal_eq hN hκ, ← congrArg (digSum · (m.num N κ)) hN, h1]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have h2 := (P.expn_keys (t := t) h hw0 (by rw [hN]; omega)).2 u hu
    rw [hN, hN'] at h2
    obtain ⟨-, h3, h4⟩ := label_sub N (m.base N κ) (u.1 / 16)
      (by have := h2.2; rw [pow_succ'] at this; omega) fun a ha => by
        have h5 := h2.1 (a + 1) ha
        rw [dgt_succ] at h5
        rw [m.dgt_base N κ ha]
        have := hdig6 a
        omega
    rw [P.packVal_eq hN' (h3.trans (m.base_div N κ))]
    congr 2
    funext b
    have hb := b.2.trans_eq hN'
    have h5 := h2.1 (b + 1) hb
    rw [dgt_succ] at h5
    have h6 := hdig6 b
    rw [idx, h4 b hb, m.dgt_base N κ hb]
    omega
  · have h2 := hn a (a.2.trans_eq hN) ha
    rw [hw a (a.2.trans_eq hN), ite_eq_right ha, idx]
    omega
  · rw [idx, ha, hb, hdig w hw]
  · rw [hdig0 b hb]
    norm_num

/-- The relation `move_pack` with one element for each label. The numbers of `collect T` are the
values of these polynomials at `T` (`collect_eq`). -/
theorem Prob.move_collect {N κ : ℕ} (h : P.ChgOk m)
    (hd : 0 < d) (ht : 0 ≤ t) (hF : P.Fine d t m.k) (hF' : P.Fine d t m.k')
    (hN : (P.sec m.k).K = N) (hN' : (P.sec m.k').K = N) (hκ : κ / 16 ^ N = m.k)
    (hl : ∀ a < N, a ∈ m.ls.map Prod.fst → digSum N (m.num N κ) ≤ dgt κ a)
    (hn : ∀ a < N, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum N (m.num N κ) ≤ 6) :
    (m.D : ℂ) ^ digSum N (m.num N κ) * P.packVal N d t κ =
      ((collectP (expn m.fs (m.num N κ))).map fun u =>
        (u.2.1.eval₂ (Nat.castRingHom ℂ) t - u.2.2.eval₂ (Nat.castRingHom ℂ) t) *
          P.packVal N d t (m.base N κ - u.1)).sum := by
  rw [P.move_pack h hd ht hF hF' hN hN' hκ hl hn hr]
  exact (collect_sum (t : ℂ) (fun e => P.packVal N d t (m.base N κ - e)) _).symm

end Move

/-! ### The case `t = 1` -/

/-- The variable with the constants at `t = 1`. -/
def Var.one (w : Var) : Var := ⟨w.a + w.b, 0, w.u, w.v⟩

/-- The sector with the constants at `t = 1`. -/
def Sec.one (S : Sec) : Sec := ⟨S.N, S.M, S.vars.map Var.one⟩

/-- **The problem at `t = 1`.** Here two lines are the same when their constants agree at `t = 1`,
so there are more changes of the momenta than for the problem itself. -/
def Prob.one (P : Prob) : Prob := ⟨P.L, P.s₀ + P.s₁, 0, P.secs.map Sec.one⟩

theorem Sec.one_var (S : Sec) (h : ℕ) : S.one.var h = (S.var h).one := by
  rw [Sec.var, Sec.var, Sec.one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases S.vars[h]? <;> rfl

theorem Prob.one_sec (P : Prob) (k : ℕ) : P.one.sec k = (P.sec k).one := by
  rw [Prob.sec, Prob.sec, Prob.one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases P.secs[k]? <;> rfl

theorem Prob.one_sq (P : Prob) (t : ℝ) : P.one.sq t = P.sq 1 := by
  simp [Prob.sq, Prob.one]

theorem Sec.one_form (S : Sec) (L : ℕ) (t : ℝ) : S.one.form L t = S.form L 1 := by
  have h1 : (S.one.form L t).B = (S.form L 1).B := by
    funext h
    ext i j
    simp only [Sec.form, Sec.one_var, of_apply]
    rfl
  have h2 : (S.one.form L t).m = (S.form L 1).m := by
    funext h
    simp only [Sec.form, Sec.one_var, Var.one]
    push_cast
    ring
  exact congrArg₂ (GaussForm.mk (L := L) (K := S.N + S.M)) h1 h2

/-- The conditions at `t = 1`. -/
theorem Prob.one_fine {P : Prob} {d : ℝ} {k : ℕ} (h : P.Fine d 1 k) (t : ℝ) :
    P.one.Fine d t k := by
  have h1 (S : Sec) (s : ℝ) (hS : (S.form P.L 1).Lines S.lines s ∧
      (S.form P.L 1).Valued S.lines d s) : (S.one.form P.L t).Lines S.one.lines s ∧
        (S.one.form P.L t).Valued S.one.lines d s := by
    rw [Sec.one_form]
    exact hS
  rw [Prob.Fine, P.one_sq, P.one_sec]
  exact h1 _ _ h

/-- **The values at `t = 1`.** -/
theorem Prob.one_packVal (P : Prob) (N : ℕ) (d t : ℝ) (κ : ℕ) :
    P.one.packVal N d t κ = P.packVal N d 1 κ := by
  have h1 (S : Sec) (s : ℝ) : (S.one.form P.L t).val S.one.lines d s (idx _ κ) =
      (S.form P.L 1).val S.lines d s (idx _ κ) := by
    rw [Sec.one_form]
    rfl
  rw [Prob.packVal, Prob.packVal, Prob.val, Prob.val, P.one_sq, P.one_sec]
  exact h1 _ _

theorem Prob.one_K (P : Prob) (k : ℕ) : (P.one.sec k).K = (P.sec k).K := by
  rw [P.one_sec]
  rfl

end QED.DimReg.GaussCert

end
