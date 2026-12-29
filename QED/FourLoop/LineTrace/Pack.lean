/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Bound
public import QED.FourLoop.LineTrace.KernelPoly
public import QED.FourLoop.SetFour.TracePack

/-!
# A packed value determines a Laurent polynomial

The kernel computes with numbers modulo `M = 2 ^ N - 1`, with a key for some of the labels. The
exponents of the other labels and of the dimension are places in these numbers. If the exponents
are in a known set, and the coefficients are small, then the packed value determines the polynomial.

* `Lay`: the labels in the key and the labels in the number, with lower bounds of the exponents;
* `Lay.unit`, `Lay.pack`: the values of the variables, and the packed value of a polynomial;
* `enumP`, `dis`: the list of the possible exponents, and the check that all places are different;
* `Lay.In`: the known set of the exponents;
* `eq_zero_of_pack`: **a polynomial with the packed value zero is zero**.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Kernel

namespace QED.FourLoop.LineTrace

/-- The way to pack the variables. The dimension is the variable `0`. -/
structure Lay where
  /-- The variables in the key; for each of them a number `l` such that the exponent is at least
  `-l`. -/
  K : List (ℕ × ℕ)
  /-- The variables in the number, with the same bounds and with their places. -/
  P : List (ℕ × ℕ × ℕ)
  /-- The largest exponent of the dimension. -/
  a : ℕ
  /-- The largest sum of the positive exponents of the labels. -/
  n : ℕ
  /-- The number of the bits of a coefficient. -/
  W : ℕ
  /-- The number of the bits. -/
  N : ℕ

/-- The key of a variable. -/
def kOf : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (j, _) :: K, i => (if i = j then 1 else 0) + 16 * kOf K i

/-- The place of a variable. -/
def wOf : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (j, _, w) :: P, i => (if i = j then w else 0) + wOf P i

/-- The exponents of the variables in the number. The positive part of their sum is at most `n`,
the lower bounds are added. -/
def enumP : List (ℕ × ℕ × ℕ) → ℕ → List (List ℕ)
  | [], _ => [[]]
  | (_, l, _) :: P, n => (List.range (n + l + 1)).flatMap
    fun e => (enumP P (n - (e - l))).map (e :: ·)

/-- The place of a list of exponents. -/
def plc : List (ℕ × ℕ × ℕ) → List ℕ → ℕ
  | (_, _, w) :: P, e :: t => w * e + plc P t
  | _, _ => 0

/-- The numbers of the list are different from each other and from the places of the bits of `b`. -/
def dis : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, b => !b.testBit a && dis l (b ||| 2 ^ a)

/-- If `dis l b` is true then the numbers in `l` are different from each other, and their bits in
`b` are not set. -/
theorem dis_spec {l : List ℕ} {b : ℕ} (h : dis l b = true) :
    l.Nodup ∧ ∀ a ∈ l, b.testBit a = false := by
  induction l generalizing b with
  | nil => exact ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    rw [dis, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih h.2
    have h3 (c : ℕ) (hc : c ∈ l) : b.testBit c = false ∧ c ≠ a := by
      have h4 := h2 c hc
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at h4
      exact ⟨h4.1, fun e => of_decide_eq_false h4.2 e.symm⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hc => (h3 a hc).2 rfl, h1⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact (h3 c hc).1

noncomputable section

namespace Lay

variable (L : Lay)

/-- The modulus. -/
def M : ℕ := 2 ^ L.N - 1

/-- The number of the bits for all powers of the dimension. -/
def U : ℕ := L.W * (L.a + 1)

/-- The key of a monomial. -/
def kv : List (ℕ × ℕ) → Exps →+ ℤ
  | [] => 0
  | (j, _) :: K => Finsupp.applyAddHom j + (16 : ℤ) • kv K

/-- The place of a monomial in the labels. -/
def pv : List (ℕ × ℕ × ℕ) → Exps →+ ℤ
  | [] => 0
  | (j, _, w) :: P => (w : ℤ) • Finsupp.applyAddHom j + pv P

/-- The key of a variable is `kOf K i`. -/
theorem kv_single (K : List (ℕ × ℕ)) (i : ℕ) : kv K (.single i 1) = kOf K i := by
  classical
  induction K with
  | nil => rfl
  | cons e K ih =>
    rw [kv, kOf, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, ih, Finsupp.applyAddHom_apply,
      Finsupp.single_apply]
    push_cast
    rfl

/-- The place of a variable is `wOf P i`. -/
theorem pv_single (P : List (ℕ × ℕ × ℕ)) (i : ℕ) : pv P (.single i 1) = wOf P i := by
  classical
  induction P with
  | nil => rfl
  | cons e P ih =>
    rw [pv, wOf, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, ih, Finsupp.applyAddHom_apply,
      Finsupp.single_apply]
    push_cast
    split_ifs <;> simp

/-- The number `2` as a unit. -/
def two (h : 0 < L.N) : (ZMod L.M)ˣ where
  val := 2
  inv := 2 ^ (L.N - 1)
  val_inv := by
    have h1 : ((2 ^ L.N - 1 : ℕ) : ZMod L.M) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h1
    rw [← pow_succ', Nat.sub_add_cancel h]
    exact_mod_cast h1
  inv_val := by
    have h1 : ((2 ^ L.N - 1 : ℕ) : ZMod L.M) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h1
    rw [← pow_succ, Nat.sub_add_cancel h]
    exact_mod_cast h1

/-- The power of `2` of a variable. -/
def exOf (i : ℕ) : ℕ := if i = 0 then L.W else L.U * wOf L.P i

/-- The monomials of the kernel, with the key `x.1` and the power `x.2` of `2`. -/
def kmon (h : 0 < L.N) : ℤ × ℤ →+ Additive (Lau L.M)ˣ where
  toFun x := .ofMul
    { val := .single x.1 ((L.two h ^ x.2 : (ZMod L.M)ˣ) : ZMod L.M)
      inv := .single (-x.1) ((L.two h ^ (-x.2) : (ZMod L.M)ˣ) : ZMod L.M)
      val_inv := by
        rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one]
        rfl
      inv_val := by
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, ← Units.val_mul, ← zpow_add,
          neg_add_cancel, zpow_zero, Units.val_one]
        rfl }
  map_zero' := by
    apply Additive.toMul.injective
    ext1
    change AddMonoidAlgebra.single 0 ((L.two h ^ (0 : ℤ) : (ZMod L.M)ˣ) : ZMod L.M) = 1
    rw [zpow_zero, Units.val_one]
    rfl
  map_add' x y := by
    apply Additive.toMul.injective
    ext1
    change AddMonoidAlgebra.single (x.1 + y.1) ((L.two h ^ (x.2 + y.2) : (ZMod L.M)ˣ) : ZMod L.M) =
      .single x.1 _ * .single y.1 _
    rw [AddMonoidAlgebra.single_mul_single, zpow_add, Units.val_mul]

/-- The values of the variables. -/
def unit (h : 0 < L.N) (i : ℕ) : (Lau L.M)ˣ :=
  (L.kmon h (((if i = 0 then 0 else kOf L.K i : ℕ) : ℤ), (L.exOf i : ℤ))).toMul

/-- The packed value of a polynomial. -/
def pack (h : 0 < L.N) : Lab →+* Lau L.M := ev (L.unit h)

/-- The power of `2` of a monomial. -/
def ex : Exps →+ ℤ := (L.W : ℤ) • Finsupp.applyAddHom 0 + (L.U : ℤ) • pv L.P

/-- The labels in the key and the labels in the number. -/
def labels : List ℕ := L.K.map Prod.fst ++ L.P.map Prod.fst

end Lay

/-- The key of the variable `0` is zero if the key variables do not contain it. -/
theorem kOf_zero {K : List (ℕ × ℕ)} (h : 0 ∉ K.map Prod.fst) : kOf K 0 = 0 := by
  induction K with
  | nil => rfl
  | cons e K ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [kOf, ih h.2, ite_eq_right h.1]

/-- The place of the variable `0` is zero if the variables in the number do not contain it. -/
theorem wOf_zero {P : List (ℕ × ℕ × ℕ)} (h : 0 ∉ P.map Prod.fst) : wOf P 0 = 0 := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [wOf, ih h.2, ite_eq_right h.1]

namespace Lay

variable {L : Lay}

/-- **The packed value of a monomial.** -/
theorem pack_single (hN : 0 < L.N) (h0 : 0 ∉ L.labels) (m : Exps) (c : ℤ) :
    L.pack hN (.single m c) =
      .single (kv L.K m) (c * ((L.two hN ^ L.ex m : (ZMod L.M)ˣ) : ZMod L.M)) := by
  rw [labels, List.mem_append, not_or] at h0
  have key : monoAdd (L.unit hN) = (L.kmon hN).comp ((kv L.K).prod L.ex) := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply, monoAdd, Finsupp.liftAddHom_apply_single, AddMonoidHom.prod_apply,
      kv_single, zmultiplesHom_apply, one_zsmul]
    change L.kmon hN _ = _
    congr 1
    refine Prod.ext ?_ ?_
    · split_ifs with e
      · rw [e, kOf_zero h0.1]
      · rfl
    · rw [ex, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, pv_single,
        Finsupp.applyAddHom_apply, Finsupp.single_apply, exOf]
      split_ifs with e
      · rw [e, wOf_zero h0.2]
        simp
      · simp
  rw [pack, ev_single, mono, key]
  change (c : Lau L.M) * .single _ _ = _
  rw [show (c : Lau L.M) = .single 0 (c : ZMod L.M) from rfl, AddMonoidAlgebra.single_mul_single,
    zero_add]
  rfl

end Lay

/-! ### The set of the exponents -/

/-- The condition for a list of exponents of the variables in the number. -/
def okP : List (ℕ × ℕ × ℕ) → ℕ → List ℕ → Bool
  | [], _, [] => true
  | (_, l, _) :: P, n, e :: t => Nat.ble (e - l) n && okP P (n - (e - l)) t
  | _, _, _ => false

/-- A list of exponents that satisfies `okP` belongs to the list `enumP`. -/
theorem mem_enumP {P : List (ℕ × ℕ × ℕ)} {n : ℕ} {t : List ℕ} (h : okP P n t = true) :
    t ∈ enumP P n := by
  induction P generalizing n t with
  | nil =>
    cases t with
    | nil => exact List.mem_singleton_self _
    | cons => exact absurd h Bool.false_ne_true
  | cons p P ih =>
    cases t with
    | nil => exact absurd h Bool.false_ne_true
    | cons e t =>
      obtain ⟨j, l, w⟩ := p
      rw [okP, Bool.and_eq_true, Nat.ble_eq] at h
      exact List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨t, ih h.2, rfl⟩⟩

/-- The exponents of the variables in the number, with the lower bounds added. -/
def digP (P : List (ℕ × ℕ × ℕ)) (m : Exps) : List ℕ := P.map fun p => (m p.1 + p.2.1).toNat

/-- The known set of the exponents. -/
structure Lay.In (L : Lay) (m : Exps) : Prop where
  zero : ∀ i, i ∉ 0 :: L.labels → m i = 0
  dim : 0 ≤ m 0 ∧ m 0 ≤ L.a
  key : ∀ e ∈ L.K, 0 ≤ m e.1 + e.2 ∧ m e.1 + e.2 < 16
  low : ∀ p ∈ L.P, 0 ≤ m p.1 + p.2.1
  mem : digP L.P m ∈ enumP L.P L.n

/-- The conditions on a layout. -/
structure Lay.Good (L : Lay) : Prop where
  nodup : (0 :: L.labels).Nodup
  lo : ∀ e ∈ L.K, L.n + e.2 < 16
  dis : dis ((enumP L.P L.n).map (plc L.P)) 0 = true
  lt : ∀ t ∈ enumP L.P L.n, L.U * (plc L.P t + 1) < L.N
  odd : L.N % 2 = 1
  pos : 0 < L.W

/-- The number of the lower bounds. -/
def cst (P : List (ℕ × ℕ × ℕ)) : ℕ := (P.map fun p => p.2.2 * p.2.1).sum

/-- The place of the shifted exponents of a monomial is the place of the monomial plus the place of
the lower bounds. -/
theorem plc_digP {P : List (ℕ × ℕ × ℕ)} {m : Exps} (h : ∀ p ∈ P, 0 ≤ m p.1 + p.2.1) :
    (plc P (digP P m) : ℤ) = Lay.pv P m + cst P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨j, l, w⟩ := p
    have h1 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h2 := h _ List.mem_cons_self
    rw [digP] at h1
    have h3 : cst ((j, l, w) :: P) = w * l + cst P := by rw [cst, List.map_cons, List.sum_cons]; rfl
    rw [digP, List.map_cons, plc, Nat.cast_add, h1, Nat.cast_mul, Int.toNat_of_nonneg h2, Lay.pv,
      h3, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, smul_eq_mul]
    push_cast
    ring

/-- Two monomials whose key digits are between `0` and `15` and that have the same key have the same
exponents in the key variables. -/
theorem kv_inj {K : List (ℕ × ℕ)} {m m' : Exps}
    (h : ∀ e ∈ K, 0 ≤ m e.1 + e.2 ∧ m e.1 + e.2 < 16)
    (h' : ∀ e ∈ K, 0 ≤ m' e.1 + e.2 ∧ m' e.1 + e.2 < 16) (e : Lay.kv K m = Lay.kv K m') :
    ∀ j ∈ K.map Prod.fst, m j = m' j := by
  induction K with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons p K ih =>
    obtain ⟨j, l⟩ := p
    have h1 := h _ List.mem_cons_self
    have h2 := h' _ List.mem_cons_self
    simp only [Lay.kv, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply,
      smul_eq_mul] at e h1 h2
    have h3 := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      (fun e he => h' e (List.mem_cons_of_mem _ he)) (by omega)
    intro i hi
    rcases List.mem_cons.mp hi with e' | hi
    · rw [e']
      change m j = m' j
      omega
    · exact h3 i hi

/-- Two monomials with nonnegative shifted exponents that give the same list have the same exponents
in the variables in the number. -/
theorem digP_inj {P : List (ℕ × ℕ × ℕ)} {m m' : Exps} (h : ∀ p ∈ P, 0 ≤ m p.1 + p.2.1)
    (h' : ∀ p ∈ P, 0 ≤ m' p.1 + p.2.1) (e : digP P m = digP P m') :
    ∀ j ∈ P.map Prod.fst, m j = m' j := by
  intro j hj
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
  have h1 := List.map_inj_left.mp e p hp
  have h2 := h p hp
  have h3 := h' p hp
  omega

/-- The sum of the exponents of some of the labels. -/
theorem sum_le_degL {J : List ℕ} (hJ : (0 :: J).Nodup) {y : Exps} (hy : ∀ i, 0 ≤ y i) :
    (J.map y).sum ≤ degL y := by
  classical
  rw [List.nodup_cons] at hJ
  have h1 : degL y = ∑ i ∈ J.toFinset ∪ y.support, if i = 0 then 0 else y i := by
    rw [degL, Finsupp.liftAddHom_apply, Finsupp.sum_of_support_subset _ subset_union_right]
    · exact sum_congr rfl fun i _ => by split_ifs <;> rfl
    · exact fun i _ => map_zero _
  rw [h1, ← List.sum_toFinset _ hJ.2]
  refine (sum_congr rfl fun i hi => ?_).le.trans
    (sum_le_sum_of_subset_of_nonneg subset_union_left fun i _ _ => ?_)
  · rw [ite_eq_right fun e : i = 0 => hJ.1 (e ▸ List.mem_toFinset.mp hi)]
  · split_ifs
    exacts [le_rfl, hy i]

/-- If a monomial `m` times a monomial `s` has nonnegative exponents with label sum at most `n`, and
`s` is below the lower bounds, then the list of `m` satisfies `okP`. -/
theorem okP_digP {P : List (ℕ × ℕ × ℕ)} {n : ℕ} {m s : Exps} (h0 : ∀ i, 0 ≤ s i)
    (h1 : ∀ i, 0 ≤ (m + s) i) (h2 : ∀ p ∈ P, s p.1 ≤ p.2.1)
    (h3 : ((P.map Prod.fst).map (m + s)).sum ≤ n) : okP P n (digP P m) = true := by
  induction P generalizing n with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨j, l, w⟩ := p
    have h4 := h2 _ List.mem_cons_self
    have h5 := h1 j
    have h6 := h0 j
    have h7 : 0 ≤ ((P.map Prod.fst).map (m + s)).sum :=
      List.sum_nonneg fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact h1 i
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply] at h3 h4 h5
    rw [digP, List.map_cons, okP, Bool.and_eq_true, Nat.ble_eq]
    dsimp only
    refine ⟨by omega, ih (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) ?_⟩
    omega

/-- The exponents of the terms of a program are in the known set. -/
theorem in_of_ok {L : Lay} (hL : L.Good) {Z : ℕ} (hZ : ∀ i ≤ Z, i ∈ 0 :: L.labels) {m s : Exps}
    (h : Ok Z L.a L.n (m + s)) (h0 : ∀ i, 0 ≤ s i) (hs : ∀ i, i ∉ L.labels → s i = 0)
    (h1 : ∀ e ∈ L.K, s e.1 ≤ e.2) (h2 : ∀ p ∈ L.P, s p.1 ≤ p.2.1) : L.In m := by
  have h3 : 0 ∉ L.labels := (List.nodup_cons.mp hL.nodup).1
  have h4 := hs 0 h3
  have h5 := h.nonneg 0
  have h6 := h.dim
  rw [Finsupp.add_apply] at h5 h6
  have h7 := (sum_le_degL hL.nodup h.nonneg).trans h.deg
  rw [Lay.labels, List.map_append, List.sum_append] at h7
  have h8 (J : List ℕ) : 0 ≤ (J.map (m + s)).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact h.nonneg i
  refine ⟨fun i hi => ?_, by omega, fun e he => ?_, fun p hp => ?_, mem_enumP ?_⟩
  · have h9 := h.zero i (by by_contra e; exact hi (hZ i (by omega)))
    rw [Finsupp.add_apply, hs i fun e => hi (List.mem_cons_of_mem _ e), add_zero] at h9
    exact h9
  · have h9 := h.nonneg e.1
    have h10 := h1 e he
    have h11 := hL.lo e he
    have h12 : (m + s) e.1 ≤ ((L.K.map Prod.fst).map (m + s)).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact h.nonneg i) _
        (List.mem_map_of_mem (List.mem_map_of_mem he))
    have h13 := h8 (L.P.map Prod.fst)
    have h14 := h0 e.1
    rw [Finsupp.add_apply] at h9 h12
    omega
  · have h9 := h.nonneg p.1
    have h10 := h2 p hp
    rw [Finsupp.add_apply] at h9
    omega
  · exact okP_digP h0 h.nonneg h2 (by have := h8 (L.K.map Prod.fst); omega)

/-! ### The packed value determines the polynomial -/

/-- **A polynomial with the packed value zero is zero.** -/
theorem eq_zero_of_pack {L : Lay} (hL : L.Good) (hN : 0 < L.N) {x : Lab}
    (hx : ∀ m, x.coeff m ≠ 0 → L.In m) (hc : ∀ m, |x.coeff m| < 2 ^ L.W)
    (h0 : L.pack hN x = 0) : x = 0 := by
  classical
  ext m₀
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hm
  let S := x.coeff.support.filter fun m => Lay.kv L.K m = Lay.kv L.K m₀
  let f : Exps → ℕ := fun m => (m 0).toNat + (L.a + 1) * plc L.P (digP L.P m)
  have hS : ∀ m ∈ S, L.In m := fun m h => hx m (Finsupp.mem_support_iff.mp (mem_filter.mp h).1)
  have hf0 : ∀ m ∈ S, (L.W * f m : ℤ) = L.ex m + L.U * cst L.P := fun m h => by
    have h1 := plc_digP (hS m h).low
    have h2 := Int.toNat_of_nonneg (hS m h).dim.1
    simp only [f, Lay.ex, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      Finsupp.applyAddHom_apply, smul_eq_mul, Lay.U]
    push_cast
    rw [h1, h2]
    ring
  refine hm (TracePack.eq_zero_of_digits (B := L.W) (n := (L.N - 1) / L.W) (N := L.N) (e := 0) S
    (fun m => x.coeff m) f ?_ ?_ (fun m _ => hc m) ?_ (Nat.odd_iff.mpr hL.odd) ?_ m₀
    (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm, rfl⟩))
  · intro m h m' h' e
    have i1 := hS m h
    have i2 := hS m' h'
    have h1 := i1.dim
    have h2 := i2.dim
    simp only [f] at e
    have h3 : (m 0).toNat = (m' 0).toNat ∧
        plc L.P (digP L.P m) = plc L.P (digP L.P m') := by
      have e1 := congrArg (· % (L.a + 1)) e
      have e2 := congrArg (· / (L.a + 1)) e
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.succ_pos L.a)] at e1 e2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add, zero_add] at e2
      exact ⟨e1, e2⟩
    have h4 := List.inj_on_of_nodup_map (dis_spec hL.dis).1 i1.mem i2.mem h3.2
    have h5 := digP_inj i1.low i2.low h4
    have h6 := kv_inj i1.key i2.key ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    ext i
    by_cases hi : i ∈ 0 :: L.labels
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · rcases List.mem_append.mp hi with hi | hi
        exacts [h6 i hi, h5 i hi]
    · rw [i1.zero i hi, i2.zero i hi]
  · intro m h
    have i1 := hS m h
    have h1 := hL.lt _ i1.mem
    have h2 := i1.dim
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL.pos]
    have h3 : (f m + 1) * L.W ≤ L.U * (plc L.P (digP L.P m) + 1) := by
      rw [Lay.U, mul_comm (f m + 1), mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      simp only [f]
      have : (L.a + 1) * (plc L.P (digP L.P m) + 1) =
        (L.a + 1) * plc L.P (digP L.P m) + (L.a + 1) := by ring
      omega
    omega
  · have := Nat.mul_div_le (L.N - 1) L.W
    omega
  · have h1 : (x.coeff.sum fun m c => L.pack hN (.single m c)) = 0 := by
      rw [← h0, ← map_finsuppSum]
      congr 1
      ext m
      simp
    have h2 := congrArg (fun z : Lau L.M => z.coeff (Lay.kv L.K m₀)) h1
    simp only [Lay.pack_single hN (List.nodup_cons.mp hL.nodup).1] at h2
    rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Finsupp.sum] at h2
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
    rw [← sum_filter] at h2
    have h3 : ((∑ m ∈ S, x.coeff m * 2 ^ (L.W * f m) : ℤ) : ZMod L.M) = 0 := by
      have h4 := congrArg (· * ((L.two hN ^ (L.U * cst L.P : ℤ) : (ZMod L.M)ˣ) : ZMod L.M)) h2
      simp only [zero_mul, sum_mul] at h4
      rw [Int.cast_sum, ← h4]
      refine sum_congr rfl fun m h => ?_
      rw [mul_assoc, ← Units.val_mul, ← zpow_add, ← hf0 m h, ← Nat.cast_mul, zpow_natCast,
        Units.val_pow_eq_pow_val]
      push_cast
      rfl
    rw [pow_zero, one_mul]
    have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
    rwa [Lay.M, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one] at h5

end

end QED.FourLoop.LineTrace

end
