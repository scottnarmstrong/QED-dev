/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QED.FourLoop.LoopB.LabelStored
public import QED.FourLoop.LoopB.PackedForms

/-!
# A verified solution of the relations

The relations are linear forms in columns, with polynomials in `x` as coefficients, and they tend
to zero for `d → 4`. Some columns are open: they have to be expressed by the other ones. The
elimination is not repeated here. The result is given, and it is verified.

* `Solution`: the open columns, `m` of them, with the expression `n j / q j` for each, and `m`
  relations `f i`. The numbers below `m` are divided into `B` blocks, and in the relations of a
  block no open column of a later block occurs;
* `Solution.At`: the values of the columns satisfy the expressions at the point `x`;
* `Solution.Solves f`: **the form `f` vanishes when the open columns are replaced**;
* `Solution.RowInv`: the test of one row of a block: modulo `p`, at the integer `x₀`, the matrix of
  its open columns has an inverse;
* `Solution.Ok`: all tests. Each of them concerns one relation, one expression or one block;
* `Solution.zeros`: the zeros of the denominators and of the determinants of the blocks;
* `Solution.Ok.vanishes`: **the expressions hold at `d = 4`** outside these points: the forms
  `q j` times the column minus `n j` tend to zero;
* `Solution.Ok.row_vanishes`: **a form reduces to its stored row**;
* `Solution.Ok.rows_vanish`: **all stored rows tend to zero**.
-/

@[expose] public section

noncomputable section

open Filter Topology QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (toFour Small list_sum_sub)
open QED.FourLoop.LoopB.NumberB (RowsVanish)

namespace QED.FourLoop.LoopB.Passage

/-- **Relations with a solution.** The open columns are `o j` for `j < m`, and `pos` is the inverse
of `o`; for a column that is not open `pos` is at least `m`. The expression of the column `o j` is
`n j / q j`. The relations are `f i` for `i < m`. The block `s < B` has the numbers from `b s` on
and below `b (s + 1)`. -/
structure Solution where
  m : ℕ
  o : ℕ → ℕ
  pos : ℕ → ℕ
  q : ℕ → List ℤ
  n : ℕ → Form
  f : ℕ → Form
  B : ℕ
  b : ℕ → ℕ

namespace Solution

/-- The values `v` of the columns satisfy the expressions at the point `x`, and no denominator is
zero there. -/
def At (S : Solution) (x : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ j < S.m, evp (S.q j) x ≠ 0 ∧ evp (S.q j) x * v (S.o j) = (S.n j).sum (fun l => evp l x) v

/-- **The form vanishes when the open columns are replaced by their expressions.** Finitely many
points `x` may be left out. -/
def Solves (S : Solution) (f : Form) : Prop :=
  ∃ Z : Finset ℝ, ∀ x ∉ Z, ∀ v, S.At x v → f.sum (fun l => evp l x) v = 0

/-- **The form `f` reduces to the row `r`**: when the open columns are replaced by their
expressions, `h` times `f` is `g` times `r`. Finitely many points `x` may be left out. -/
def Reduces (S : Solution) (h g : List ℤ) (f r : Form) : Prop :=
  ∃ Z : Finset ℝ, ∀ x ∉ Z, ∀ v, S.At x v →
    evp h x * f.sum (fun l => evp l x) v = evp g x * r.sum (fun l => evp l x) v

/-- The columns of the form that are open have numbers below `e`. -/
def Below (S : Solution) (e : ℕ) (f : Form) : Prop := ∀ u ∈ f, S.pos u.1 < S.m → S.pos u.1 < e

/-- **The test of the relation `i` in the block `s`** with the matrix `N`: modulo `p` its open
columns in the block, with the coefficients at the integer `x₀`, give a row of the unit matrix. -/
def RowInv (S : Solution) (s : ℕ) (p x₀ : ℤ) (N : ℕ → ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ l, S.b s ≤ l → l < S.b (s + 1) → ((S.f i).sum (evZ x₀) fun c =>
    if S.b s ≤ S.pos c ∧ S.pos c < S.b (s + 1) then N (S.pos c) l else 0) % p =
      if i = l then 1 else 0

/-- **All tests of the solution.** -/
structure Ok (S : Solution) : Prop where
  /-- The function `pos` is the inverse of `o`. -/
  pos_o : ∀ j < S.m, S.pos (S.o j) = j
  o_pos : ∀ c, S.pos c < S.m → S.o (S.pos c) = c
  /-- The denominators are not zero. -/
  den : ∀ j < S.m, zeroL (S.q j) = false
  /-- No open column occurs in the expressions. -/
  num : ∀ j < S.m, ∀ u ∈ S.n j, S.m ≤ S.pos u.1
  /-- The blocks cover the numbers below `m`. -/
  first : S.b 0 = 0
  last : S.b S.B = S.m
  le : ∀ s < S.B, S.b (s + 1) ≤ S.m
  /-- The relations of a block have no open column of a later block. -/
  below : ∀ s < S.B, ∀ i, S.b s ≤ i → i < S.b (s + 1) → S.Below (S.b (s + 1)) (S.f i)
  /-- The matrix of each block has an inverse modulo some number. -/
  inv : ∀ s < S.B, ∃ p x₀ N, 1 < p ∧ ∀ i, S.b s ≤ i → i < S.b (s + 1) → S.RowInv s p x₀ N i
  /-- **The expressions solve the relations.** -/
  solves : ∀ i < S.m, S.Solves (S.f i)

/-- The matrix of the block `s`: the coefficients of its open columns in its relations. -/
def mat (S : Solution) (s : ℕ) :
    Matrix (Fin (S.b (s + 1) - S.b s)) (Fin (S.b (s + 1) - S.b s)) (Polynomial ℝ) :=
  .of fun i j => listPoly ((S.f (S.b s + i)).col (S.o (S.b s + j)))

/-- **The points that are left out**: the zeros of the denominators and of the determinants. -/
def zeros (S : Solution) : Finset ℝ := by
  classical
  exact ((Finset.range S.m).biUnion fun j => (listPoly (S.q j)).roots.toFinset) ∪
    (Finset.range S.B).biUnion fun s => (S.mat s).det.roots.toFinset

/-- The form of the expression `j`: `q j` times the open column minus `n j`. -/
def form (S : Solution) (j : ℕ) : Form :=
  (S.o j, S.q j) :: (S.n j).map fun u => (u.1, scaleL (-1) u.2)

variable {S : Solution} {bad : Finset ℝ} {V : ℝ → ℝ → ℕ → ℝ}

/-! ### The values of the expressions -/

/-- The values `v`, with the open columns replaced by their expressions. -/
def val (S : Solution) (x : ℝ) (v : ℕ → ℝ) (c : ℕ) : ℝ :=
  if S.pos c < S.m then (S.n (S.pos c)).sum (fun l => evp l x) v / evp (S.q (S.pos c)) x else v c

theorem sum_congr {φ : List ℤ → ℝ} {v w : ℕ → ℝ} {f : Form} (h : ∀ u ∈ f, v u.1 = w u.1) :
    f.sum φ v = f.sum φ w :=
  congrArg List.sum (List.map_congr_left fun u hu => by rw [h u hu])

theorem Ok.at_val (h : S.Ok) {x : ℝ} (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) (v : ℕ → ℝ) :
    S.At x (S.val x v) := by
  intro j hj
  refine ⟨hx j hj, ?_⟩
  have h1 : (S.n j).sum (fun l => evp l x) (S.val x v) = (S.n j).sum (fun l => evp l x) v :=
    sum_congr fun u hu => ite_eq_right (not_lt.2 (h.num j hj u hu))
  rw [h1, val, h.pos_o j hj, ite_eq_left hj, mul_div_cancel₀ _ (hx j hj)]

theorem continuousAt_sum {w : ℝ → ℕ → ℝ} {x : ℝ} : ∀ {f : Form},
    (∀ u ∈ f, ContinuousAt (fun y => w y u.1) x) →
      ContinuousAt (fun y => f.sum (fun l => evp l y) (w y)) x
  | [], _ => continuousAt_const
  | u :: f, h => by
    simp only [Form.sum, List.map_cons, List.sum_cons]
    exact ((continuous_evp u.2).continuousAt.mul (h u List.mem_cons_self)).add
      (continuousAt_sum fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem continuousAt_val {x : ℝ} (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) (v : ℕ → ℝ) (c : ℕ) :
    ContinuousAt (fun y => S.val y v c) x := by
  simp only [val]
  split_ifs with h
  · exact (continuousAt_sum fun _ _ => continuousAt_const).div
      (continuous_evp _).continuousAt (hx _ h)
  · exact continuousAt_const

/-- Near a point where no denominator is zero this holds, too. -/
theorem eventually_den {x : ℝ} (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ j < S.m, evp (S.q j) y ≠ 0 := by
  have h := (Finset.range S.m).eventually_all.2 fun j hj =>
    (continuous_evp (S.q j)).continuousAt.eventually_ne (hx j (Finset.mem_range.1 hj))
  exact h.mono fun y hy j hj => hy j (Finset.mem_range.2 hj)

/-- **An identity for all `x` except finitely many holds at each point** where no denominator is
zero. -/
theorem eq_of_finite {x : ℝ} (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousAt φ x) (hψ : ContinuousAt ψ x) {Z : Finset ℝ}
    (h : ∀ y ∉ Z, (∀ j < S.m, evp (S.q j) y ≠ 0) → φ y = ψ y) : φ x = ψ x := by
  have h1 : ∀ᶠ y in 𝓝[≠] x, y ∉ Z := by
    have h2 : ((Z : Set ℝ) \ {x})ᶜ ∈ 𝓝 x :=
      (Z.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with y hy hn hZ
    exact hy ⟨hZ, hn⟩
  have h3 : φ =ᶠ[𝓝[≠] x] ψ := by
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (eventually_den hx)] with y hy hq
    exact h y hy hq
  exact tendsto_nhds_unique ((hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' h3)
    (hψ.tendsto.mono_left nhdsWithin_le_nhds)

theorem Ok.solves_val (h : S.Ok) {f : Form} (hf : S.Solves f) {x : ℝ}
    (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) (v : ℕ → ℝ) :
    f.sum (fun l => evp l x) (S.val x v) = 0 := by
  obtain ⟨Z, hZ⟩ := hf
  exact eq_of_finite hx (φ := fun y => f.sum (fun l => evp l y) (S.val y v)) (ψ := fun _ => 0)
    (continuousAt_sum fun u _ => continuousAt_val hx v u.1) continuousAt_const
    fun y hy hq => hZ y hy _ (h.at_val hq v)

theorem Ok.reduces_val (h : S.Ok) {k g : List ℤ} {f r : Form} (hf : S.Reduces k g f r) {x : ℝ}
    (hx : ∀ j < S.m, evp (S.q j) x ≠ 0) (v : ℕ → ℝ) :
    evp k x * f.sum (fun l => evp l x) (S.val x v) =
      evp g x * r.sum (fun l => evp l x) (S.val x v) := by
  obtain ⟨Z, hZ⟩ := hf
  exact eq_of_finite hx
    (φ := fun y => evp k y * f.sum (fun l => evp l y) (S.val y v))
    (ψ := fun y => evp g y * r.sum (fun l => evp l y) (S.val y v))
    ((continuous_evp k).continuousAt.mul (continuousAt_sum fun u _ => continuousAt_val hx v u.1))
    ((continuous_evp g).continuousAt.mul (continuousAt_sum fun u _ => continuousAt_val hx v u.1))
    fun y hy hq => hZ y hy _ (h.at_val hq v)

/-! ### The matrix of a block -/

/-- A form in values that are zero outside a block is a row of the matrix of the block. -/
theorem Ok.sum_block (h : S.Ok) {R : Type*} [CommRing R] {φ : List ℤ → R} (hφ : IsEval φ)
    {W : ℕ → R} {b b' : ℕ} (hb : b' ≤ S.m) (hW : ∀ c, ¬ (b ≤ S.pos c ∧ S.pos c < b') → W c = 0)
    (f : Form) :
    f.sum φ W = ∑ j : Fin (b' - b), φ (f.col (S.o (b + j))) * W (S.o (b + j)) := by
  induction f with
  | nil => simp [Form.sum, Form.col, hφ.nil]
  | cons u f ih =>
    have h1 (c : ℕ) : φ (Form.col (u :: f) c) * W c =
        (if u.1 = c then φ u.2 * W c else 0) + φ (Form.col f c) * W c := by
      change φ (if u.1 = c then addL u.2 (Form.col f c) else Form.col f c) * W c = _
      split_ifs
      · rw [hφ.add, add_mul]
      · rw [zero_add]
    have h2 : Form.sum φ W (u :: f) = φ u.2 * W u.1 + Form.sum φ W f := rfl
    simp only [h1, Finset.sum_add_distrib]
    rw [← ih, h2]
    congr 1
    by_cases h3 : b ≤ S.pos u.1 ∧ S.pos u.1 < b'
    · have h4 : S.o (b + (S.pos u.1 - b)) = u.1 := by
        rw [Nat.add_sub_cancel' h3.1, h.o_pos _ (by omega)]
      rw [Finset.sum_eq_single (⟨S.pos u.1 - b, by omega⟩ : Fin (b' - b))]
      · dsimp only
        rw [h4, ite_eq_left rfl]
      · intro j _ hj
        refine ite_eq_right fun e => hj (Fin.ext ?_)
        have := h.pos_o (b + j) (by omega)
        rw [← e] at this
        dsimp only
        omega
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hW _ h3, mul_zero, Finset.sum_eq_zero fun j _ => ?_]
      refine ite_eq_right fun e => h3 ?_
      have := h.pos_o (b + j) (by omega)
      rw [← e] at this
      omega

theorem evp_int (x : ℤ) (l : List ℤ) : evp l (x : ℝ) = (evZ x l : ℝ) := by
  induction l with
  | nil => simp [evZ]
  | cons c l ih => rw [evp_cons, ih, evZ_cons]; push_cast; ring

/-- **The determinant of a block is not zero.** -/
theorem Ok.det_ne (h : S.Ok) {s : ℕ} (hs : s < S.B) : (S.mat s).det ≠ 0 := by
  obtain ⟨p, x₀, N, hp, hi⟩ := h.inv s hs
  set k := S.b (s + 1) - S.b s with hk
  set M : Matrix (Fin k) (Fin k) ℤ :=
    .of fun i j => evZ x₀ ((S.f (S.b s + i)).col (S.o (S.b s + j))) with hM
  set M' : Matrix (Fin k) (Fin k) ℤ := .of fun j l => N (S.b s + j) (S.b s + l) with hM'
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  have : Fact (1 < P) := ⟨by exact_mod_cast hp⟩
  let r := Int.castRingHom (ZMod P)
  have h1 : r.mapMatrix (M * M') = 1 := by
    ext i l
    have h2 := hi (S.b s + i) (by omega) (by omega) (S.b s + l) (by omega) (by omega)
    rw [h.sum_block (isEval_evZ x₀) (h.le s hs)
      (fun c hc => ite_eq_right hc) (S.f (S.b s + i))] at h2
    have h3 : (M * M') i l = ∑ j : Fin k, evZ x₀ ((S.f (S.b s + i)).col (S.o (S.b s + j))) *
        if S.b s ≤ S.pos (S.o (S.b s + j)) ∧ S.pos (S.o (S.b s + j)) < S.b (s + 1) then
          N (S.pos (S.o (S.b s + j))) (S.b s + l) else 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := h.le s hs
      rw [h.pos_o _ (by omega), ite_eq_left (by omega)]
      rfl
    rw [← h3] at h2
    have h4 : r ((M * M') i l) = r (if S.b s + i = S.b s + l then 1 else 0) := by
      rw [← h2]
      exact ((ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod_of_dvd _ dvd_rfl)).symm
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h4, Matrix.one_apply]
    simp only [Nat.add_left_cancel_iff, Fin.val_inj]
    split_ifs <;> simp
  have h5 : r M.det * r M'.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, RingHom.map_det, h1, Matrix.det_one]
  have h6 : M.det ≠ 0 := fun h0 => by simp [h0] at h5
  intro h0
  refine h6 ?_
  have h7 := RingHom.map_det (Polynomial.evalRingHom (x₀ : ℝ)) (S.mat s)
  rw [h0, map_zero] at h7
  have h8 : (Polynomial.evalRingHom (x₀ : ℝ)).mapMatrix (S.mat s) =
      (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, hM, Matrix.of_apply,
      Polynomial.coe_evalRingHom, eval_listPoly, evp_int, eq_intCast]
  rw [h8, ← RingHom.map_det] at h7
  exact Int.cast_eq_zero.1 h7.symm

/-! ### The limits -/

/-- The error of the expression for the column `c`. -/
def err (S : Solution) (V : ℝ → ℝ → ℕ → ℝ) (c : ℕ) (d x : ℝ) : ℝ := V d x c - S.val x (V d x) c

theorem err_eq (d x : ℝ) (f : Form) :
    f.sum (fun l => evp l x) (fun c => S.err V c d x) =
      f.sum (fun l => evp l x) (V d x) - f.sum (fun l => evp l x) (S.val x (V d x)) := by
  simp only [Form.sum, err, mul_sub]
  exact list_sum_sub f _ _

theorem err_zero {c : ℕ} (hc : S.m ≤ S.pos c) (d x : ℝ) : S.err V c d x = 0 := by
  rw [err, val, ite_eq_right (not_lt.2 hc), sub_self]

/-- A form in functions that tend to zero tends to zero. -/
theorem small_sum {W : ℕ → ℝ → ℝ → ℝ} {f : Form} (h : ∀ u ∈ f, Small bad (W u.1)) :
    Small bad fun d x => f.sum (fun l => evp l x) fun c => W c d x :=
  Small.list_sum fun u hu => small_mul (continuous_evp u.2) (h u hu)

theorem den_ne (h : S.Ok) (hb : S.zeros ⊆ bad) {x : ℝ} (hx : x ∉ bad) :
    ∀ j < S.m, evp (S.q j) x ≠ 0 := by
  classical
  intro j hj h0
  refine hx (hb (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩)))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne (h.den j hj)), Polynomial.IsRoot,
    eval_listPoly, h0]

/-- The matrix of a block at the point `x`. -/
def matAt (S : Solution) (s : ℕ) (x : ℝ) :
    Matrix (Fin (S.b (s + 1) - S.b s)) (Fin (S.b (s + 1) - S.b s)) ℝ :=
  (Polynomial.evalRingHom x).mapMatrix (S.mat s)

theorem det_matAt (s : ℕ) (x : ℝ) : (S.matAt s x).det = (S.mat s).det.eval x :=
  (RingHom.map_det (Polynomial.evalRingHom x) (S.mat s)).symm

theorem matDet_ne (h : S.Ok) (hb : S.zeros ⊆ bad) {s : ℕ} (hs : s < S.B) {x : ℝ} (hx : x ∉ bad) :
    (S.mat s).det.eval x ≠ 0 := by
  classical
  intro h0
  refine hx (hb (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, ?_⟩)))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.det_ne hs)]
  exact h0

/-- A number below the start of the block `s` belongs to an earlier block. -/
theorem Ok.block (h : S.Ok) {j : ℕ} : ∀ {s : ℕ}, j < S.b s → ∃ t < s, S.b t ≤ j ∧ j < S.b (t + 1)
  | 0, hj => by rw [h.first] at hj; exact absurd hj (Nat.not_lt_zero j)
  | s + 1, hj => by
    by_cases h1 : S.b s ≤ j
    · exact ⟨s, Nat.lt_succ_self s, h1, hj⟩
    · obtain ⟨t, h2, h3⟩ := h.block (not_le.1 h1)
      exact ⟨t, h2.trans (Nat.lt_succ_self s), h3⟩

/-- **The errors in a block tend to zero** if those in the earlier blocks do. -/
theorem Ok.small_block (h : S.Ok) (hb : S.zeros ⊆ bad) (hf : ∀ i < S.m, (S.f i).Vanishes bad V)
    {s : ℕ} (hs : s < S.B) (ih : ∀ c, S.pos c < S.b s → Small bad (S.err V c)) :
    ∀ j, S.b s ≤ j → j < S.b (s + 1) → Small bad (S.err V (S.o j)) := by
  intro j hj hj' x₀ h0 hx
  have hm := h.le s hs
  -- the part of a relation in this block
  let W (c : ℕ) (d x : ℝ) : ℝ :=
    if S.b s ≤ S.pos c ∧ S.pos c < S.b (s + 1) then S.err V c d x else 0
  let W' (c : ℕ) (d x : ℝ) : ℝ := if S.pos c < S.b s then S.err V c d x else 0
  have hW' (c : ℕ) : Small bad (W' c) := by
    by_cases hc : S.pos c < S.b s
    · simpa only [W', ite_eq_left hc] using ih c hc
    · simp only [W', ite_eq_right hc]
      exact fun _ _ _ => tendsto_const_nhds
  have hq := den_ne h hb hx
  have part (i : Fin (S.b (s + 1) - S.b s)) : Tendsto (fun p : ℝ × ℝ =>
      (S.f (S.b s + i)).sum (fun l => evp l p.2) fun c => W c p.1 p.2) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have hi : S.b s + i < S.m := by omega
    have h1 := (hf _ hi x₀ h0 hx).sub
      (small_sum (f := S.f (S.b s + i)) (fun u _ => hW' u.1) x₀ h0 hx)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_den hq)] with p hp
    have h2 := err_eq (S := S) (V := V) p.1 p.2 (S.f (S.b s + i))
    rw [h.solves_val (h.solves _ hi) hp, sub_zero] at h2
    rw [← h2, sub_eq_iff_eq_add]
    simp only [Form.sum]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [← mul_add]
    congr 1
    have h3 := h.below s hs _ (Nat.le_add_right _ i) (by omega) u hu
    simp only [W, W']
    by_cases h4 : S.pos u.1 < S.b s
    · rw [ite_eq_right (by omega), ite_eq_left h4, zero_add]
    · rw [ite_eq_right h4, add_zero]
      by_cases h5 : S.pos u.1 < S.m
      · rw [ite_eq_left ⟨not_lt.1 h4, h3 h5⟩]
      · rw [err_zero (not_lt.1 h5), ite_self]
  -- the matrix times the errors
  let w (p : ℝ × ℝ) (j : Fin (S.b (s + 1) - S.b s)) : ℝ := S.err V (S.o (S.b s + j)) p.1 p.2
  have mul (p : ℝ × ℝ) (i : Fin (S.b (s + 1) - S.b s)) : (S.matAt s p.2).mulVec (w p) i =
      (S.f (S.b s + i)).sum (fun l => evp l p.2) fun c => W c p.1 p.2 := by
    rw [h.sum_block (isEval_evp p.2) hm (fun c hc => ite_eq_right hc) (S.f (S.b s + i)),
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.pos_o _ (by omega), ite_eq_left (by omega)]
    simp only [matAt, RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
      Polynomial.coe_evalRingHom, eval_listPoly, w]
  have adj (p : ℝ × ℝ) : (S.mat s).det.eval p.2 * w p ⟨j - S.b s, by omega⟩ =
      ∑ i, ((S.mat s).adjugate ⟨j - S.b s, by omega⟩ i).eval p.2 *
        (S.f (S.b s + i)).sum (fun l => evp l p.2) fun c => W c p.1 p.2 := by
    have h1 : (S.matAt s p.2).adjugate.mulVec ((S.matAt s p.2).mulVec (w p)) =
        (S.matAt s p.2).det • w p := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 ⟨j - S.b s, by omega⟩
    rw [Pi.smul_apply, smul_eq_mul, det_matAt] at h2
    rw [← h2, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul p i, matAt, ← RingHom.map_adjugate]
    rfl
  have lim : Tendsto (fun p : ℝ × ℝ => (S.mat s).det.eval p.2 * w p ⟨j - S.b s, by omega⟩)
      (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    simp only [adj]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin (S.b (s + 1) - S.b s))))]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 := (((S.mat s).adjugate ⟨j - S.b s, by omega⟩ i).continuous.tendsto x₀).comp
      (tendsto_snd (f := toFour))
    simpa only [mul_zero, Function.comp_apply] using h1.mul (part i)
  have hd := matDet_ne h hb hs hx
  have h2 := (((S.mat s).det.continuous.tendsto x₀).comp (tendsto_snd (f := toFour)))
  have h3 := (h2.inv₀ hd).mul lim
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually_ne hd] with p hp
  have h4 : S.b s + (j - S.b s) = j := by omega
  simp only [Function.comp_apply] at hp ⊢
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  simp only [w, h4]

/-- **All errors tend to zero.** -/
theorem Ok.small_err (h : S.Ok) (hb : S.zeros ⊆ bad) (hf : ∀ i < S.m, (S.f i).Vanishes bad V)
    (c : ℕ) : Small bad (S.err V c) := by
  have key : ∀ s < S.B, ∀ j, S.b s ≤ j → j < S.b (s + 1) → Small bad (S.err V (S.o j)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      refine h.small_block hb hf hs fun c hc => ?_
      obtain ⟨t, h1, h2, h3⟩ := h.block hc
      have h4 := ih t h1 (h1.trans hs) _ h2 h3
      rwa [h.o_pos c (h3.trans_le (h.le t (h1.trans hs)))] at h4
  by_cases hc : S.pos c < S.m
  · obtain ⟨t, h1, h2, h3⟩ := h.block (s := S.B) (by rwa [h.last])
    have h4 := key t h1 _ h2 h3
    rwa [h.o_pos c hc] at h4
  · have e : S.err V c = fun _ _ => 0 := funext₂ fun d x => err_zero (not_lt.1 hc) d x
    rw [e]
    exact fun _ _ _ => tendsto_const_nhds

/-- **The expressions hold at `d = 4`** if the relations do. -/
theorem Ok.vanishes (h : S.Ok) (hb : S.zeros ⊆ bad) (hf : ∀ i < S.m, (S.f i).Vanishes bad V) :
    ∀ j < S.m, (S.form j).Vanishes bad V := by
  intro j hj x₀ h0 hx
  refine (small_mul (continuous_evp (S.q j)) (h.small_err hb hf (S.o j)) x₀ h0 hx).congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_den (den_ne h hb hx))] with p hp
  have h1 : (S.form j).sum (fun l => evp l p.2) (V p.1 p.2) =
      evp (S.q j) p.2 * V p.1 p.2 (S.o j) - (S.n j).sum (fun l => evp l p.2) (V p.1 p.2) := by
    simp only [Form.sum, form, List.map_cons, List.sum_cons, List.map_map]
    rw [sub_eq_add_neg, neg_eq_neg_one_mul (List.sum _), ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_apply, evp_scaleL]
    push_cast
    ring
  rw [h1, err, val, h.pos_o j hj, ite_eq_left hj, mul_sub, mul_div_cancel₀ _ (hp j hj)]

/-- **A form reduces to its stored row**: if it tends to zero, the row does. The set `bad` contains
the zeros of the factor `g`. -/
theorem Ok.row_vanishes (h : S.Ok) (hb : S.zeros ⊆ bad) (hf : ∀ i < S.m, (S.f i).Vanishes bad V)
    {k g : List ℤ} {f r : Form} (hr : S.Reduces k g f r) (hg : zeroL g = false)
    (hz : (listPoly g).roots.toFinset ⊆ bad) (h0 : f.Vanishes bad V)
    (free : ∀ u ∈ r, S.m ≤ S.pos u.1) : r.Vanishes bad V := by
  classical
  intro x₀ hx₀ hx
  have g0 : evp g x₀ ≠ 0 := fun h1 => hx (hz (by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne hg), Polynomial.IsRoot,
      eval_listPoly, h1]))
  have h1 := small_mul (continuous_evp k) (f := fun d x => f.sum (fun l => evp l x) (V d x) -
    f.sum (fun l => evp l x) fun c => S.err V c d x)
    (fun y h1 h2 => by
      simpa only [sub_zero] using (h0 y h1 h2).sub
        (small_sum (f := f) (fun u _ => h.small_err hb hf u.1) y h1 h2)) x₀ hx₀ hx
  have h2 := ((continuous_evp g).tendsto x₀).comp (tendsto_snd (f := toFour))
  have h3 := (h2.inv₀ g0).mul h1
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually_ne g0,
    tendsto_snd.eventually (eventually_den (den_ne h hb hx))] with p hp hq
  simp only [Function.comp_apply] at hp ⊢
  rw [err_eq, sub_sub_cancel, h.reduces_val hr hq, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  exact sum_congr fun u hu => ite_eq_right (not_lt.2 (free u hu))

/-! ### All rows -/

/-- **The points that are left out for `r` rows** with the factors `g i`. -/
def rowZeros (S : Solution) (g : ℕ → List ℤ) (r : ℕ) : Finset ℝ := by
  classical
  exact S.zeros ∪ (Finset.range r).biUnion fun i => (listPoly (g i)).roots.toFinset

/-- **The test of one row**: the form `F` reduces to the row `R`, in which no open column
occurs. -/
structure RowOk (S : Solution) (k g : List ℤ) (F R : Form) : Prop where
  factor : zeroL g = false
  free : ∀ u ∈ R, S.m ≤ S.pos u.1
  reduces : S.Reduces k g F R

/-- **The stored rows tend to zero.** The forms `F i` tend to zero, and each reduces to the row
`(R i).2`. The first number of `R i` is not used. -/
theorem Ok.rows_vanish (h : S.Ok) {r : ℕ} {k g : ℕ → List ℤ} {F : ℕ → Form} {R : ℕ → ℕ × Form}
    (hb : S.rowZeros g r ⊆ bad) (hf : ∀ i < S.m, (S.f i).Vanishes bad V)
    (hF : ∀ i < r, (F i).Vanishes bad V) (hR : ∀ i < r, S.RowOk (k i) (g i) (F i) (R i).2) :
    RowsVanish bad V ((List.range r).map R) := by
  classical
  have key : ∀ l : List (ℕ × Form), (∀ q ∈ l, q.2.Vanishes bad V) → RowsVanish bad V l := by
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons q l ih =>
      exact fun h => ⟨h q List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  refine key _ fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  have hi := List.mem_range.1 hi
  refine h.row_vanishes (Finset.subset_union_left.trans hb) hf (hR i hi).reduces (hR i hi).factor
    (fun x hx => hb (Finset.mem_union_right _ ?_)) (hF i hi) (hR i hi).free
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hx⟩

end Solution

end QED.FourLoop.LoopB.Passage

end
