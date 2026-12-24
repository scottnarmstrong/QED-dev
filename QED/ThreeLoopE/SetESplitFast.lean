/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitEval
public import QED.ThreeLoopE.SetEEnginePack

/-!
# A fast comparison of the numerators of a split

`Split.check` expands both numerators into lists of monomials. For the letters with a long
numerator on a massive two-loop block this needs too much memory. `Split.numFast` proves the same
identity from one value: the variable `i` is replaced by `2 ^ (K * 64 ^ i)`. An integer polynomial
with exponents at most `63` and with the sum of the absolute values of its coefficients below
`2 ^ K` is zero as soon as this value is zero (`Small.eq_zero`).

* The sizes are bounded without an expansion, from bounds for the factors (`Small`).
* The value is computed as a packed polynomial (`Pack.PPoly`), in which a power of `d / 2` is part
  of the integer coefficients. The numerator of the large block is packed once and multiplied by
  the few terms of the other blocks.
-/

@[expose] public section

open QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

open CPoly

namespace Fast

/-! ### The check -/

/-- A list of coded terms: `(k, z)` stands for `z * y ^ k`. -/
abbrev CL := List (ℕ × ℤ)

/-- The coded terms of a polynomial. -/
def cod (P : CPoly) : CL := P.map fun t => (CPoly.code t.1, t.2)

/-- Product of coded polynomials. -/
def cmul (A B : CL) : CL := A.flatMap fun t => B.map fun u => (Nat.add t.1 u.1, Int.mul t.2 u.2)

/-- Powers of coded polynomials. -/
def cpow (A : CL) : ℕ → CL
  | 0 => [(0, 1)]
  | 1 => A
  | k + 2 => cmul A (cpow A (k + 1))

/-- A monomial at coded polynomials (compare `CPoly.monoSubstL`). -/
def cmono : List CL → Mono → CL
  | _, [] => [(0, 1)]
  | [], e :: m => bif Nat.beq e 0 then cmono [] m else []
  | q :: s, e :: m => bif Nat.beq e 0 then cmono s m else cmul (cpow q e) (cmono s m)

/-- A polynomial at coded polynomials. -/
def csub (s : List CL) (P : CPoly) : CL :=
  P.flatMap fun t => (cmono s t.1).map fun u => (u.1, Int.mul t.2 u.2)

/-- The packing: one key for all powers of `d / 2`. -/
def par (K : ℕ) : Pack.Par := ⟨[], [], 64, K⟩

/-- The packed form of a coded polynomial. -/
def pk (K : ℕ) (l : CL) : Pack.PPoly := Pack.sumTree 40 (l.map fun t => Pack.push (par K) t [])

/-- The value of a coefficient, a polynomial in `d`. -/
def dval (K : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: c => Int.add a (Pack.shl (dval K c) (K + 1))

/-- The sum of the exponents. -/
def msum : Mono → ℕ
  | [] => 0
  | e :: m => Nat.add e (msum m)

/-- The sum of the absolute values of the coefficients of `dPoly 0 1 c`. -/
def dnrm : List ℤ → ℕ
  | [] => 0
  | a :: c => Nat.add (Int.natAbs a) (Nat.mul 2 (dnrm c))

/-- A sum over a long list, in pieces. -/
def psum {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  (Pack.pieces 64 1000 l).foldr (fun q s => Nat.add (q.foldr (fun t r => Nat.add (f t) r) 0) s) 0

/-- A polynomial with exponents at most `e` and coefficients of absolute sum at most `n`. -/
def polyS (e n : ℕ) (P : CPoly) : Bool :=
  P.all (fun t => Nat.ble t.1.length 32 && t.1.all (Nat.ble · e)) && Nat.ble (Pack.norm1 P) n

/-- Parameters: number of bits, bounds of the exponents and of the coefficients of the atoms, and
bound of the total degree in the atoms. -/
structure Par where
  K : ℕ
  e : ℕ
  n : ℕ
  T : ℕ

end Fast

namespace Split

open Fast

variable (C : Split)

/-- The powers of the parameters in the data. -/
def shiftM (D : ThmR.Data) : Mono := 0 :: (List.range C.N).map fun i => D.nu.getD i 0 - 1

/-- The size conditions (the powers of the parameters in the data are at most `3`). -/
def fastSize (p : Fast.Par) (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  (Nat.ble 1 p.n && (C.reps.all (fun r => polyS p.e p.n r.2) &&
    ((List.range C.fs.length).all (fun b => (C.glob b).all (polyS p.e p.n)) &&
      polyS 3 p.n [(C.shiftM D, 1)]))) &&
  ((X.num.all (fun m => Nat.ble (msum (m.2.map Prod.snd)) p.T && Nat.ble m.1.length p.T) &&
    C.num.all fun Ns => (List.range C.fs.length).all fun b => (Ns.getD b []).all fun t =>
      Nat.ble (msum t.1) p.T) &&
  ((Nat.ble (3 + (p.T * p.e + p.T)) 63 && Nat.ble (C.fs.length * (p.T * p.e)) 63) &&
    Nat.blt (p.n * (p.n ^ p.T * psum (fun m => dnrm m.1) X.num) +
      psum (fun Ns => (List.range C.fs.length).foldr (fun b s =>
        Pack.norm1 (Ns.getD b []) * p.n ^ p.T * s) 1) C.num) (2 ^ p.K)))

/-- The packed value of the numerator of the data. -/
def fastL (K : ℕ) (D : ThmR.Data) (X : ThmR.Term) : Pack.PPoly :=
  let R := C.reps.map fun r => (r.1, cod r.2)
  Pack.mulT (par K) (CPoly.code (C.shiftM D), 1) (pk K (X.num.flatMap fun m =>
    (m.2.foldr (fun q r => cmul (cpow ((R.find? (·.1 == q.1)).getD (0, [])).2 q.2) r)
      [(0, 1)]).map fun u => (u.1, Int.mul u.2 (dval K m.1))))

/-- The packed value of one product of numerators of the blocks. -/
def fastR (K : ℕ) (Ns : List CPoly) : Pack.PPoly :=
  (List.range C.fs.length).foldr (fun b Q => Pack.sumTree 40
    ((csub ((C.glob b).map cod) (Ns.getD b [])).map fun t => Pack.mulT (par K) t Q)) [(0, 1)]

/-- **The fast comparison** of the numerators. -/
def numFast (p : Fast.Par) (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  C.fastSize p D X && (Pack.sumTree 40 (C.fastL p.K D X ::
    C.num.map fun Ns => Pack.mulT (par p.K) (0, -1) (C.fastR p.K Ns))).all fun u => intIsZero u.2

end Split

/-! ### Polynomials of bounded size -/

/-- The function `f` of the atoms is an integer polynomial with exponents at most `e` and with
coefficients of absolute sum at most `n`. -/
def Small (f : (ℕ → ℝ) → ℝ) (e n : ℕ) : Prop :=
  ∃ P : CPoly, (∀ v, P.eval v = f v) ∧ (∀ t ∈ P, t.1.length ≤ 32 ∧ ∀ x ∈ t.1, x ≤ e) ∧
    Pack.nrm P ≤ n

namespace Small

variable {f g : (ℕ → ℝ) → ℝ} {e e' n n' : ℕ}

theorem mono (h : Small f e n) (he : e ≤ e') (hn : n ≤ n') : Small f e' n' := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P, h1, fun t ht => ⟨(h2 t ht).1, fun x hx => ((h2 t ht).2 x hx).trans he⟩, h3.trans hn⟩

theorem zero : Small (fun _ => 0) e n := ⟨[], by simp, by simp, by simp [Pack.nrm]⟩

theorem one : Small (fun _ => 1) 0 1 :=
  ⟨[([], 1)], by simp [Mono.eval_nil], by simp, by simp [Pack.nrm]⟩

theorem of_polyS {P : CPoly} (h : Fast.polyS e n P = true) : Small P.eval e n := by
  simp only [Fast.polyS, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨P, fun _ => rfl, fun t ht => ⟨Nat.le_of_ble_eq_true (h.1 t ht).1, fun x hx =>
    Nat.le_of_ble_eq_true ((h.1 t ht).2 x hx)⟩, ?_⟩
  rw [← Pack.norm1_eq]
  exact Nat.le_of_ble_eq_true h.2

theorem add (hf : Small f e n) (hg : Small g e n') : Small (fun v => f v + g v) e (n + n') := by
  obtain ⟨P, h1, h2, h3⟩ := hf
  obtain ⟨Q, k1, k2, k3⟩ := hg
  refine ⟨P ++ Q, fun v => by rw [Pack.eval_append, h1, k1], fun t ht => ?_, ?_⟩
  · exact (List.mem_append.1 ht).elim (h2 t) (k2 t)
  · rw [Pack.nrm_append]; omega

theorem madd_length : ∀ p q : Mono, (madd p q).length = max p.length q.length
  | [], q => by simp [madd]
  | a :: p, [] => by simp [madd]
  | a :: p, b :: q => by simp [madd, madd_length p q]

theorem madd_le : ∀ p q : Mono, (∀ x ∈ p, x ≤ e) → (∀ x ∈ q, x ≤ e') → ∀ x ∈ madd p q, x ≤ e + e'
  | [], q, _, h, x, hx => by have := h x (by simpa [madd] using hx); omega
  | a :: p, [], h, _, x, hx => by have := h x (by simpa [madd] using hx); omega
  | a :: p, b :: q, h, k, x, hx => by
    simp only [madd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h a List.mem_cons_self
      have := k b List.mem_cons_self
      simp only [Nat.add_eq]
      omega
    · exact madd_le p q (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => k y (List.mem_cons_of_mem _ hy)) x hx

theorem mul (hf : Small f e n) (hg : Small g e' n') :
    Small (fun v => f v * g v) (e + e') (n * n') := by
  obtain ⟨P, h1, h2, h3⟩ := hf
  obtain ⟨Q, k1, k2, k3⟩ := hg
  refine ⟨rawMul P Q, fun v => by rw [eval_rawMul, h1, k1], fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    refine ⟨?_, madd_le _ _ (h2 s hs).2 (k2 u hu).2⟩
    rw [madd_length]
    exact max_le (h2 s hs).1 (k2 u hu).1
  · rw [rawMul, Pack.nrm_flatMap]
    simp only [Pack.nrm_mulT, List.sum_map_mul_right]
    exact Nat.mul_le_mul h3 k3

theorem neg (hf : Small f e n) : Small (fun v => -f v) e n := by
  obtain ⟨P, h1, h2, h3⟩ := hf
  refine ⟨smul (-1) P, fun v => by rw [eval_smul, h1]; simp, fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact h2 s hs
  · refine le_of_eq_of_le ?_ h3
    simp [Pack.nrm, smul, Function.comp_def]

theorem pow (hf : Small f e n) : ∀ k, Small (fun v => f v ^ k) (k * e) (n ^ k)
  | 0 => by simpa using one
  | k + 1 => by
    have h := (pow hf k).mul hf
    simp only [← pow_succ] at h
    exact h.mono (by rw [Nat.succ_mul]) le_rfl

theorem sum {α : Type} {F : α → (ℕ → ℝ) → ℝ} {N : α → ℕ} : ∀ l : List α,
    (∀ a ∈ l, Small (F a) e (N a)) → Small (fun v => (l.map fun a => F a v).sum) e (l.map N).sum
  | [], _ => by simpa using zero
  | a :: l, h => by
    simpa using (h a List.mem_cons_self).add (sum l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem prod {α : Type} {F : α → (ℕ → ℝ) → ℝ} {N : α → ℕ} : ∀ l : List α,
    (∀ a ∈ l, Small (F a) e (N a)) →
      Small (fun v => (l.map fun a => F a v).prod) (l.length * e) (l.map N).prod
  | [], _ => by simpa using one
  | a :: l, h => by
    have := (h a List.mem_cons_self).mul (prod l fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact this.mono (by rw [Nat.succ_mul, Nat.add_comm]) le_rfl

theorem msubst : ∀ (m : Mono) {s : ℕ → (ℕ → ℝ) → ℝ}, (∀ i, Small (s i) e n) →
    Small (fun v => m.eval fun i => s i v) (Fast.msum m * e) (n ^ Fast.msum m)
  | [], _, _ => by simpa [Mono.eval_nil, Fast.msum] using one
  | k :: m, s, h => by
    have := ((h 0).pow k).mul (msubst m fun i => h (i + 1))
    simp only [Mono.eval_cons, Fast.msum, Nat.add_eq]
    exact this.mono (by rw [Nat.add_mul]) (by rw [Nat.pow_add])

theorem subst {P : CPoly} {T : ℕ} {s : ℕ → (ℕ → ℝ) → ℝ} (h : ∀ i, Small (s i) e n) (hn : 1 ≤ n)
    (hT : ∀ t ∈ P, Fast.msum t.1 ≤ T) :
    Small (fun v => P.eval fun i => s i v) (T * e) (Pack.nrm P * n ^ T) := by
  have := sum (F := fun (t : Mono × ℤ) v => (t.2 : ℝ) * t.1.eval fun i => s i v) (e := T * e)
    (N := fun t => t.2.natAbs * n ^ T) P fun t ht => by
      have c : Small (fun _ => (t.2 : ℝ)) 0 t.2.natAbs :=
        ⟨[([], t.2)], by simp [Mono.eval_nil], by simp, by simp [Pack.nrm]⟩
      exact (c.mul (msubst t.1 h)).mono
        (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (hT t ht))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (hT t ht)))
  rw [List.sum_map_mul_right] at this
  exact this

/-- The point: the variable `i` is `y ^ (64 ^ i)`. -/
def _root_.QED.ThreeLoopE.Engine.Fast.at64 (y : ℝ) (i : ℕ) : ℝ := y ^ 64 ^ i

open Fast in
theorem eval_at64 : ∀ (m : Mono) (y : ℝ), m.eval (at64 y) = y ^ CPoly.code m
  | [], y => by simp [Mono.eval_nil, CPoly.code]
  | k :: m, y => by
    have h : (fun i => at64 y (i + 1)) = at64 (y ^ 64) := by
      funext i
      simp only [at64]
      rw [← pow_mul, pow_succ']
    rw [Mono.eval_cons, h, eval_at64 m, CPoly.code, at64, ← pow_mul]
    simp only [pow_zero, one_mul, Nat.add_eq, Nat.mul_eq]
    rw [pow_add, pow_mul]

/-- **A polynomial of bounded size is zero if one value is zero.** -/
theorem eq_zero {K : ℕ} (h : Small f e n) (he : e ≤ 63) (hn : n < 2 ^ K)
    (h0 : f (Fast.at64 (2 ^ K)) = 0) (v : ℕ → ℝ) : f v = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := h
  rw [← h1] at h0 ⊢
  set l : List (ℕ × ℤ) := P.map fun t => (CPoly.code t.1, t.2) with hl
  have e0 : (l.map fun t => t.2 * ((2 ^ K : ℕ) : ℤ) ^ t.1).sum = 0 := by
    have : (((l.map fun t => t.2 * ((2 ^ K : ℕ) : ℤ) ^ t.1).sum : ℤ) : ℝ) = 0 := by
      rw [← h0, CPoly.eval, hl, Int.cast_list_sum, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun t _ => ?_)
      simp [eval_at64]
    exact_mod_cast this
  have hN : ∀ t ∈ l, t.1 < (l.map Prod.fst).sum + 1 := fun t ht =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem ht))
  have hb : Pack.nrm l < 2 ^ K := by
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ h3) hn
    simp [Pack.nrm, hl, Function.comp_def]
  have := Pack.sum_eq_zero_of_value _ l hN hb e0 fun k => (CPoly.dec 32 k).eval v
  rw [hl, List.map_map] at this
  rw [← this, CPoly.eval]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  simp only [Function.comp_apply]
  rw [eval_dec_code v 32 t.1 (h2 t ht).1 (List.all_eq_true.2 fun x hx =>
    Nat.ble_eq_true_of_le (((h2 t ht).2 x hx).trans he))]

end Small

/-! ### The values -/

namespace Fast

/-- The value of a coded polynomial. -/
noncomputable def CL.val (y : ℝ) (l : CL) : ℝ := (l.map fun t => (t.2 : ℝ) * y ^ t.1).sum

variable {y : ℝ}

@[simp] theorem val_nil : CL.val y [] = 0 := rfl

@[simp] theorem val_cons (t : ℕ × ℤ) (l : CL) :
    CL.val y (t :: l) = t.2 * y ^ t.1 + CL.val y l := by simp [CL.val]

theorem val_one : CL.val y [(0, 1)] = 1 := by simp

theorem val_flatMap {α : Type} (l : List α) (F : α → CL) :
    CL.val y (l.flatMap F) = (l.map fun a => CL.val y (F a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [CL.val]

theorem val_cod (P : CPoly) : CL.val y (cod P) = P.eval (at64 y) := by
  simp [CL.val, cod, CPoly.eval, Function.comp_def, Small.eval_at64]

theorem val_mulr (c : ℤ) (k : ℕ) (B : CL) :
    CL.val y (B.map fun u => (Nat.add k u.1, Int.mul c u.2)) = c * y ^ k * CL.val y B := by
  induction B with
  | nil => simp
  | cons u B ih =>
    rw [List.map_cons, val_cons, val_cons, ih]
    simp only [Nat.add_eq, Int.mul_def, Int.cast_mul, pow_add]
    ring

theorem val_cmul (A B : CL) : CL.val y (cmul A B) = CL.val y A * CL.val y B := by
  rw [cmul, val_flatMap]
  simp only [val_mulr]
  rw [List.sum_map_mul_right]
  rfl

theorem val_cpow (A : CL) : ∀ k, CL.val y (cpow A k) = CL.val y A ^ k
  | 0 => by simp [cpow]
  | 1 => by simp [cpow]
  | k + 2 => by rw [cpow, val_cmul, val_cpow A (k + 1), pow_succ' _ (k + 1)]

theorem val_cmono : ∀ (s : List CL) (m : Mono),
    CL.val y (cmono s m) = m.eval fun i => CL.val y (s.getD i [])
  | s, [] => by cases s <;> simp [cmono, Mono.eval_nil]
  | [], e :: m => by
    have ih := val_cmono [] m
    rw [cmono, Mono.eval_cons]
    by_cases he : e = 0
    · subst he
      simpa using ih
    · have : Nat.beq e 0 = false := Bool.eq_false_iff.2 fun h => he (Nat.eq_of_beq_eq_true h)
      simp [he, this]
  | q :: s, e :: m => by
    have ih := val_cmono s m
    rw [cmono, Mono.eval_cons]
    by_cases he : e = 0
    · subst he
      simpa using ih
    · have : Nat.beq e 0 = false := Bool.eq_false_iff.2 fun h => he (Nat.eq_of_beq_eq_true h)
      simp [this, val_cmul, val_cpow, ih]

theorem val_csub (s : List CL) (P : CPoly) :
    CL.val y (csub s P) = P.eval fun i => CL.val y (s.getD i []) := by
  rw [csub, val_flatMap, CPoly.eval]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  have := val_mulr (y := y) t.2 0 (cmono s t.1)
  simp only [Nat.add_eq, Nat.zero_add, pow_zero, mul_one] at this
  rw [this, val_cmono]

theorem val_scale (c : ℤ) (B : CL) :
    CL.val y (B.map fun u => (u.1, Int.mul u.2 c)) = CL.val y B * c := by
  induction B with
  | nil => simp
  | cons u B ih =>
    rw [List.map_cons, val_cons, val_cons, ih]
    simp only [Int.mul_def, Int.cast_mul]
    ring

theorem val_pk (K : ℕ) (l : CL) : Pack.PPoly.val (par K) (pk K l) = CL.val (2 ^ K) l := by
  rw [pk, Pack.val_sumTree, List.map_map]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, Pack.val_push]
  simp [par, pow_mul, Pack.PPoly.val]

theorem val_mulT (K : ℕ) (t : ℕ × ℤ) (Q : Pack.PPoly) :
    Pack.PPoly.val (par K) (Pack.mulT (par K) t Q) =
      t.2 * (2 ^ K) ^ t.1 * Pack.PPoly.val (par K) Q := by
  rw [Pack.val_mulT, ← pow_mul]; rfl

theorem dval_eq (K : ℕ) : ∀ c : List ℤ,
    ((dval K c : ℤ) : ℝ) = (dPoly 0 1 c).eval (at64 (2 ^ K)) := by
  have h : ∀ (c : List ℤ) (k : ℕ), (dPoly k (2 ^ k) c).eval (at64 (2 ^ K)) =
      (2 * 2 ^ K) ^ k * (dval K c : ℝ) := by
    intro c
    induction c with
    | nil => intro k; simp [dPoly, dval]
    | cons a c ih =>
      intro k
      rw [dPoly, CPoly.eval_cons, ← pow_succ', ih, dval, Small.eval_at64]
      simp only [Int.add_def, Int.cast_add, Pack.cast_shl, CPoly.code, Nat.add_eq, Nat.mul_eq]
      push_cast
      ring
  intro c
  have := h c 0
  simp only [pow_zero, one_mul] at this
  exact this.symm

theorem psum_eq {α : Type} (f : α → ℕ) (l : List α) : psum f l = (l.map f).sum := by
  have h1 : ∀ q : List α, q.foldr (fun t r => Nat.add (f t) r) 0 = (q.map f).sum := fun q => by
    induction q with
    | nil => rfl
    | cons t q ih => rw [List.foldr_cons, ih]; simp
  have h2 : ∀ ps : List (List α), ps.foldr (fun q s =>
      Nat.add (q.foldr (fun t r => Nat.add (f t) r) 0) s) 0 = (ps.flatten.map f).sum := fun ps => by
    induction ps with
    | nil => rfl
    | cons q ps ih => rw [List.foldr_cons, ih, h1]; simp
  rw [psum, h2, Pack.flatten_pieces]

theorem small_dPoly {T : ℕ} (c : List ℤ) (h : c.length ≤ T) :
    Small (dPoly 0 1 c).eval T (dnrm c) := by
  have h1 : ∀ (c : List ℤ) (k : ℕ) (q : ℤ), (∀ t ∈ dPoly k q c, t.1.length ≤ 32 ∧
      ∀ x ∈ t.1, x ≤ k + c.length) ∧ Pack.nrm (dPoly k q c) = q.natAbs * dnrm c := by
    intro c
    induction c with
    | nil => intro k q; simp [dPoly, Pack.nrm, dnrm]
    | cons a c ih =>
      intro k q
      obtain ⟨i1, i2⟩ := ih (k + 1) (2 * q)
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [dPoly, List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp
        · refine ⟨(i1 t ht).1, fun x hx => ?_⟩
          have := (i1 t ht).2 x hx
          simp only [List.length_cons]
          omega
      · have : Pack.nrm (dPoly k q (a :: c)) =
            (a * q).natAbs + Pack.nrm (dPoly (k + 1) (2 * q) c) := by
          simp [dPoly, Pack.nrm]
        rw [this, i2, dnrm, Int.natAbs_mul, Int.natAbs_mul]
        simp only [Nat.add_eq, Nat.mul_eq]
        ring
  obtain ⟨i1, i2⟩ := h1 c 0 1
  exact ⟨_, fun _ => rfl, fun t ht => ⟨(i1 t ht).1, fun x hx => by
    have := (i1 t ht).2 x hx; omega⟩, by simp [i2]⟩

end Fast

/-! ### Soundness -/

namespace Split

open Fast

variable {C : Split} {D : ThmR.Data} {X : ThmR.Term}

theorem eval_numL' (v : ℕ → ℝ) : (C.numL D X).eval v = CPoly.eval [(C.shiftM D, 1)] v *
    (X.num.map fun m => (m.2.map fun q => (C.rep q.1).eval v ^ q.2).prod *
      (dPoly 0 1 m.1).eval v).sum := by
  rw [numL, eval_mulT, CPoly.eval_flatMap]
  have h : ∀ l : List (ℕ × ℕ), (l.foldr (fun q r => mul (pow (C.rep q.1) q.2) r) one).eval v =
      (l.map fun q => (C.rep q.1).eval v ^ q.2).prod := fun l => by
    induction l with
    | nil => simp [eval_one]
    | cons q l ih => simp [eval_mul, eval_pow, ih]
  simp only [eval_mul, h]
  simp [shiftM]

theorem eval_numR' (v : ℕ → ℝ) : C.numR.eval v = (C.num.map fun Ns =>
    ((List.range C.fs.length).map fun b =>
      (Ns.getD b []).eval fun i => ((C.glob b).getD i []).eval v).prod).sum := by
  rw [numR, CPoly.eval_flatMap]
  refine congrArg _ (List.map_congr_left fun Ns _ => ?_)
  induction List.range C.fs.length with
  | nil => simp [eval_one]
  | cons b l ih => simp only [List.map_cons, List.foldr_cons, eval_rawMul, eval_rawSubst, ih,
      List.prod_cons]

theorem val_fastL (K : ℕ) :
    Pack.PPoly.val (par K) (C.fastL K D X) = (C.numL D X).eval (at64 (2 ^ K)) := by
  rw [fastL, val_mulT, val_pk, eval_numL', val_flatMap]
  congr 1
  · simp [Small.eval_at64]
  · refine congrArg _ (List.map_congr_left fun m _ => ?_)
    rw [val_scale, dval_eq]
    congr 1
    induction m.2 with
    | nil => simp
    | cons q l ih =>
      rw [List.foldr_cons, val_cmul, val_cpow, ih, List.map_cons, List.prod_cons]
      congr 2
      rw [rep, ← val_cod]
      congr 1
      rw [List.find?_map]
      change _ = cod ((List.find? ((·.1 == q.1)) C.reps).getD (0, [])).2
      have : ((fun x : ℕ × CL => x.1 == q.1) ∘ fun r : ℕ × CPoly => (r.1, cod r.2)) =
        fun x => x.1 == q.1 := rfl
      rw [this]
      cases List.find? (fun x => x.1 == q.1) C.reps <;> rfl

theorem val_fastR (K : ℕ) (Ns : List CPoly) : Pack.PPoly.val (par K) (C.fastR K Ns) =
    ((List.range C.fs.length).map fun b => (Ns.getD b []).eval fun i =>
      ((C.glob b).getD i []).eval (at64 (2 ^ K))).prod := by
  rw [fastR]
  induction List.range C.fs.length with
  | nil => simp [Pack.PPoly.val]
  | cons b l ih =>
    rw [List.foldr_cons, Pack.val_sumTree, List.map_map, List.map_cons, List.prod_cons, ← ih]
    simp only [Function.comp_def, val_mulT]
    rw [List.sum_map_mul_right]
    congr 1
    change CL.val _ _ = _
    rw [val_csub]
    congr 1
    funext i
    rw [← val_cod]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (C.glob b)[i]? <;> rfl

/-- **Soundness of the fast comparison.** -/
theorem eval_num_of_fast {p : Fast.Par} (h : C.numFast p D X = true) (v : ℕ → ℝ) :
    (C.numL D X).eval v = C.numR.eval v := by
  rw [numFast, Bool.and_eq_true] at h
  obtain ⟨hs, hz⟩ := h
  simp only [fastSize, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hn, hr, hg, hm⟩, ⟨hx, hN⟩, ⟨he1, he2⟩, hK⟩ := hs
  replace hn := Nat.le_of_ble_eq_true hn
  replace hK := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hK)
  have sr : ∀ a, Small (C.rep a).eval p.e p.n := fun a => by
    rw [rep]
    cases hf : C.reps.find? (·.1 == a) with
    | none => exact Small.zero
    | some r => exact Small.of_polyS (hr r (List.mem_of_find?_eq_some hf))
  have sL := (Small.of_polyS hm).mul (Small.sum (e := p.T * p.e + p.T)
    (F := fun (m : List ℤ × List (ℕ × ℕ)) v => (m.2.map fun q => (C.rep q.1).eval v ^ q.2).prod *
      (dPoly 0 1 m.1).eval v) (N := fun m => p.n ^ p.T * dnrm m.1) X.num fun m hm' => by
    obtain ⟨h1, h2⟩ := hx m hm'
    refine Small.mul ?_ (small_dPoly _ (Nat.le_of_ble_eq_true h2))
    have : ∀ l : List (ℕ × ℕ), Small (fun v => (l.map fun q => (C.rep q.1).eval v ^ q.2).prod)
        (msum (l.map Prod.snd) * p.e) (p.n ^ msum (l.map Prod.snd)) := fun l => by
      induction l with
      | nil => simpa [msum] using Small.one
      | cons q l ih =>
        have := ((sr q.1).pow q.2).mul ih
        simp only [List.map_cons, List.prod_cons, msum, Nat.add_eq]
        exact this.mono (by rw [Nat.add_mul]) (by rw [Nat.pow_add])
    have h1 := Nat.le_of_ble_eq_true h1
    exact (this m.2).mono (Nat.mul_le_mul_right _ h1) (Nat.pow_le_pow_right hn h1))
  have sR := (Small.sum (e := C.fs.length * (p.T * p.e)) (F := fun (Ns : List CPoly) v =>
    ((List.range C.fs.length).map fun b =>
      (Ns.getD b []).eval fun i => ((C.glob b).getD i []).eval v).prod)
    (N := fun Ns => ((List.range C.fs.length).map fun b =>
      Pack.norm1 (Ns.getD b []) * p.n ^ p.T).prod) C.num fun Ns hNs => by
    have := Small.prod (F := fun b v => (Ns.getD b []).eval fun i =>
      ((C.glob b).getD i []).eval v) (e := p.T * p.e)
      (N := fun b => Pack.norm1 (Ns.getD b []) * p.n ^ p.T) (List.range C.fs.length) fun b hb => by
        rw [Pack.norm1_eq]
        refine Small.subst (fun i => ?_) hn fun t ht =>
          Nat.le_of_ble_eq_true (hN Ns hNs b hb t ht)
        rw [List.getD_eq_getElem?_getD]
        cases hi : (C.glob b)[i]? with
        | none => exact Small.zero
        | some P => exact Small.of_polyS (hg b hb P (List.mem_of_getElem? hi))
    simpa using this).neg
  have he1 := Nat.le_of_ble_eq_true he1
  have he2 := Nat.le_of_ble_eq_true he2
  have key := (sL.mono he1 le_rfl).add (sR.mono he2 le_rfl)
  have := key.eq_zero (K := p.K) le_rfl ?_ ?_ v
  · rw [eval_numL', eval_numR']
    linarith
  · refine lt_of_le_of_lt (le_of_eq ?_) hK
    rw [psum_eq, psum_eq, List.sum_map_mul_left]
    congr 3
    funext Ns
    induction List.range C.fs.length with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.prod_cons, List.foldr_cons, ih]
  · have z : ∀ Q : Pack.PPoly, (Q.all fun u => intIsZero u.2) = true →
        Pack.PPoly.val (par p.K) Q = 0 := fun Q hQ => by
      induction Q with
      | nil => simp [Pack.PPoly.val]
      | cons u Q ih =>
        rw [List.all_cons, Bool.and_eq_true] at hQ
        rw [Pack.val_cons, ih hQ.2, eq_zero_of_intIsZero hQ.1]
        simp
    have := z _ hz
    rw [Pack.val_sumTree, List.map_cons, List.sum_cons, val_fastL, List.map_map] at this
    simp only [Function.comp_def, val_mulT, val_fastR] at this
    rw [← eval_numL', ← this]
    congr 1
    rw [List.sum_map_mul_left]
    simp

/-- A split is valid if its structure is right and the fast comparison passes. -/
theorem Valid.of_fast (hs : C.shape D X = true) (p : Fast.Par) (h : C.numFast p D X = true) :
    C.Valid D X := ⟨hs, eval_num_of_fast h⟩

end Split

/-- `N = c₁ G₁ + c₂ G₂`, compared by one packed value. -/
theorem eval_comb_of_isZero {N c₁ G₁ c₂ G₂ : CPoly} (p : Pack.Par)
    (h : Pack.isZero p [(N, [(none, [([], -1)])]), (G₁, [(none, c₁)]), (G₂, [(none, c₂)])] = true)
    (v : ℕ → ℝ) : N.eval v = c₁.eval v * G₁.eval v + c₂.eval v * G₂.eval v := by
  have := Pack.isZero_sound h v
  simp only [Pack.Prods.eval, Pack.der, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    CPoly.eval_cons, CPoly.eval_nil, Mono.eval_nil] at this
  push_cast at this
  linarith

end QED.ThreeLoopE.Engine
