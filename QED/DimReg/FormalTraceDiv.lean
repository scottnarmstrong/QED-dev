/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceInner
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The divergence of a trace with an open index

A trace depends on a momentum `k` through the scalar products. If the vector `v` contains `k` with
the coefficient `c v`, then the derivative of a trace is the sum over its vectors `v`, each replaced
by the direction of the derivative, with the factor `c v`.

* `rep c z K l`: the sum over the vectors `v` of the word `l` of `c v * K l'`, where `v` is replaced
  by the letter `z` in `l'`;
* `deriv_letterTrace`: the derivative of a trace in the direction of a vector;
* `openB`: scalar products with values in a square-zero extension, for one more vector, whose scalar
  products are the coordinates. The trace with this vector at the place of an index `q` has the
  components `C a`;
* `div_letterTrace`: **the divergence** `∑ D a (C a) + d * C j` is the sum over the vectors, each
  replaced by the contracted index `q`; `contract_letterTrace`: the product of `C` with a vector;
* `slots`, `openT`, `div_wordTrace`, `contract_wordTrace`: the same for words with propagators;
* `wordTrace_insert_vec`, `wordTrace_insert_idx`: a letter between two equal propagators.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

universe u v

variable {V : Type u} {R : Type v} [CommRing R] {d M : R} {B : V → V → R} {c : V → R}

/-! ### Replacement of one vector -/

/-- The factor of a letter: that of its vector, or zero for an index. -/
def coe (c : V → R) : Letter V → R
  | .vec v => c v
  | .idx _ => 0

/-- **The sum over the vectors of a word**, each replaced by the letter `z`. -/
def rep (c : V → R) (z : Letter V) : (List (Letter V) → R) → List (Letter V) → R
  | _, [] => 0
  | K, a :: l => coe c a * K (z :: l) + rep c z (fun n => K (a :: n)) l

section Rep

variable {z : Letter V} {K : List (Letter V) → R}

theorem rep_mul (r : R) (K : List (Letter V) → R) (l : List (Letter V)) :
    rep c z (fun n => r * K n) l = r * rep c z K l := by
  induction l generalizing K with
  | nil => rw [rep, rep, mul_zero]
  | cons a l ih => rw [rep, rep, ih fun n => K (a :: n)]; ring

theorem rep_sub (K H : List (Letter V) → R) (l : List (Letter V)) :
    rep c z (fun n => K n - H n) l = rep c z K l - rep c z H l := by
  induction l generalizing K H with
  | nil => rw [rep, rep, rep, sub_zero]
  | cons a l ih => rw [rep, rep, rep, ih (fun n => K (a :: n)) fun n => H (a :: n)]; ring

theorem rep_append (K : List (Letter V) → R) (x y : List (Letter V)) : rep c z K (x ++ y) =
    rep c z (fun n => K (n ++ y)) x + rep c z (fun n => K (x ++ n)) y := by
  induction x generalizing K with
  | nil => rw [rep, zero_add]; rfl
  | cons a x ih => rw [List.cons_append, rep, rep, ih fun n => K (a :: n)]; simp [add_assoc]

theorem rep_congr {K H : List (Letter V) → R} {l : List (Letter V)}
    (h : ∀ n, (∀ q, count q n = count q l + count q [z]) → K n = H n) :
    rep c z K l = rep c z H l := by
  induction l generalizing K H with
  | nil => rfl
  | cons a l ih =>
    have h1 (q : ℕ) (n : List (Letter V)) (a : Letter V) :
        count q (a :: n) = count q n + count q [a] := by
      rcases a with v | r <;> simp
    rw [rep, rep, ih fun n hn => h (a :: n) fun q => by rw [h1, hn, h1 q l]; omega]
    rcases a with v | r
    · rw [h (z :: l) fun q => by rw [h1, count_vec]]
    · simp [coe]

/-- The letter which is inserted is changed. -/
theorem rep_put (q : ℕ) (y : Letter V) (K : List (Letter V) → R) {l : List (Letter V)}
    (h : count q l = 0) : rep c (.idx q) (fun n => K (n.map (Letter.put q y))) l = rep c y K l := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    have h1 : count q l = 0 := Nat.le_zero.1 (h ▸ count_le_cons q a l)
    have h2 := put_eq_self (z := y) h
    rw [List.map_cons, List.cons.injEq] at h2
    rw [rep, rep, List.map_cons, put_eq_self h1]
    simp only [List.map_cons, h2.1]
    rw [ih (fun n => K (a :: n)) h1]
    simp [Letter.put]

theorem rep_of_zero {r : ℕ} (y : Letter V) (hz : z ≠ .idx r) (K : List (Letter V) → R)
    {l : List (Letter V)} (h : count r l = 0) :
    rep c z (fun n => K (n.map (Letter.put r y))) l = rep c z K l := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    have h1 : count r l = 0 := Nat.le_zero.1 (h ▸ count_le_cons r a l)
    have h2 := put_eq_self (z := y) h
    rw [List.map_cons, List.cons.injEq] at h2
    rw [rep, rep, List.map_cons, put_eq_self h1, put_of_ne y hz]
    simp only [List.map_cons, h2.1]
    rw [ih (fun n => K (a :: n)) h1]

/-- A word where a letter has been put at the place of an index. -/
theorem rep_of_one {r : ℕ} (y : Letter V) (hz : z ≠ .idx r) (K : List (Letter V) → R)
    {l : List (Letter V)} (h : count r l = 1) : rep c z K (l.map (Letter.put r y)) =
      rep c z (fun n => K (n.map (Letter.put r y))) l + coe c y * K (l.map (Letter.put r z)) := by
  induction l generalizing K with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a = .idx r
    · subst ha
      have h1 : count r l = 0 := by simpa using h
      have h2 (x : Letter V) : Letter.put r x (.idx r) = x := by simp [Letter.put]
      simp only [List.map_cons, rep, h2, put_eq_self h1, coe, zero_mul, zero_add]
      rw [rep_of_zero y hz (fun n => K (y :: n)) h1, add_comm]
    · have h1 : count r l = 1 := by
        rcases a with v | s
        · simpa using h
        · rw [count_idx, ite_eq_right fun e => ha (congrArg _ e)] at h
          exact h
      simp only [List.map_cons, rep, put_of_ne _ ha, put_of_ne _ hz]
      rw [ih (fun n => K (a :: n)) h1, add_assoc]

theorem rep_of_idx {r : ℕ} (s : ℕ) (hz : z ≠ .idx r) (K : List (Letter V) → R)
    (l : List (Letter V)) : rep c z K (l.map (Letter.put r (.idx s))) =
      rep c z (fun n => K (n.map (Letter.put r (.idx s)))) l := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    have h1 : coe c (Letter.put r (.idx s) a) = coe c a := by
      rcases a with v | t
      · rfl
      · by_cases h : t = r <;> simp [Letter.put, h, coe]
    simp only [List.map_cons, rep, h1, put_of_ne _ hz]
    rw [ih fun n => K (Letter.put r (.idx s) a :: n)]

/-- The replacement under the sum over the first pairing. -/
theorem rep_con (F : Letter V → List (Letter V) → R) (l : List (Letter V)) :
    rep c z (con F) l = con (fun y n => rep c z (F y) n + coe c y * F z n) l := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [rep, con, con]
    have h1 : (fun n => con F (a :: n)) = fun n => F a n - con (fun y m => F y (a :: m)) n := rfl
    have h2 : (fun y m => rep c z (F y) (a :: m) + coe c y * F z (a :: m)) = fun y m =>
        coe c a * F y (z :: m) + (rep c z (fun n => F y (a :: n)) m + coe c y * F z (a :: m)) := by
      funext y m
      rw [rep, add_assoc]
    rw [h1, rep_sub, ih fun y m => F y (a :: m), h2, con_add (fun y m => coe c a * F y (z :: m)),
      con_mul (coe c a) fun y m => F y (z :: m)]
    ring

end Rep

/-! ### The derivative of a trace -/

/-- One term of the trace: the first letter `a` is paired with `z`. -/
def term (d : R) (B : V → V → R) (a z : Letter V) (m : List (Letter V)) : R :=
  -(pairing d B a z) * letterTrace d B (joined a z m)

theorem letterTrace_con (d : R) (B : V → V → R) (a : Letter V) (l : List (Letter V)) :
    letterTrace d B (a :: l) = con (term d B a) l := by
  rw [letterTrace_cons, ← neg_one_mul, ← con_mul]
  congr 1
  funext z m
  rw [term]; ring

theorem map_con_add {S : Type*} [CommRing S] (φ : R →+ S) (F : Letter V → List (Letter V) → R)
    (l : List (Letter V)) : φ (con F l) = con (fun z m => φ (F z m)) l := by
  induction l generalizing F with
  | nil => exact map_zero φ
  | cons z l ih => rw [con, con, map_sub, ih]

section Deriv

variable {k : Type*} [CommRing k] [Algebra k R]

theorem sum_deriv {ι : Type*} (S : Finset ι) (r : ι → R) (D : ι → Derivation k R R) (y : R) :
    (∑ a ∈ S, r a • D a) y = ∑ a ∈ S, r a * D a y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]
    rfl

/-- **The derivative of a trace** in the direction of the vector `e`. -/
theorem deriv_letterTrace (hB : ∀ v w, B v w = B w v) (D : Derivation k R R) {e : V}
    (hd : D d = 0) (hD : ∀ v w, D (B v w) = c v * B e w + c w * B e v) (l : List (Letter V))
    (hl : Paired l) : D (letterTrace d B l) = rep c (.vec e) (letterTrace d B) l := by
  induction l using word_induction with
  | h0 =>
    rw [letterTrace_nil, rep]
    exact D.map_natCast 4
  | h a l ih =>
    have h1 : (fun n => letterTrace d B (a :: n)) = con (term d B a) :=
      funext (letterTrace_con d B a)
    rw [rep, h1, letterTrace_con, letterTrace_con, rep_con, ← con_mul, ← con_add]
    have h2 : D (con (term d B a) l) = con (fun z m => D (term d B a z m)) l :=
      map_con_add D.toLinearMap.toAddMonoidHom _ _
    rw [h2]
    refine con_congr fun z m hm => ?_
    have hp : Paired (a :: z :: m) := hl.perm (hm.symm.cons a)
    have hj := ih (joined a z m) (by rw [length_joined]; exact length_lt_of_perm hm) hp.joined
    have h3 : D (term d B a z m) = -(D (pairing d B a z) * letterTrace d B (joined a z m) +
        pairing d B a z * rep c (.vec e) (letterTrace d B) (joined a z m)) := by
      rw [term, Derivation.leibniz, hj, map_neg, smul_eq_mul, smul_eq_mul]; ring
    have h4 : rep c (.vec e) (term d B a z) m = -(pairing d B a z) *
        rep c (.vec e) (fun n => letterTrace d B (joined a z n)) m := rep_mul _ _ _
    rw [h3, h4]
    rcases a with v | q <;> rcases z with w | r
    · simp only [term, pairing, joined, coe, hD, hB v e]; ring
    · have h5 := rep_of_one (c := c) (z := .vec e) (.vec v) (by simp) (letterTrace d B)
        (Paired.count_one (paired_vec.1 hp))
      simp only [term, pairing, joined, coe] at h5 ⊢
      rw [h5, D.map_one_eq_zero]; ring
    · have h5 := rep_of_one (c := c) (z := .vec e) (.vec w) (by simp) (letterTrace d B)
        (Paired.count_one (paired_vec.1 (hp.perm (List.Perm.swap _ _ _))))
      simp only [term, pairing, joined, coe] at h5 ⊢
      rw [h5, D.map_one_eq_zero]; ring
    · have h5 := rep_of_idx (c := c) (z := .vec e) (r := q) r (by simp) (letterTrace d B) m
      have h6 : D (pairing d B (.idx q) (.idx r)) = 0 := by
        rw [pairing]; split_ifs; exacts [hd, D.map_one_eq_zero]
      simp only [term, joined, coe] at h5 ⊢
      rw [h5, h6]; ring

end Deriv

/-! ### One more vector -/

section Open

variable {ι : Type*} [Fintype ι]

/-- The scalar products with one more vector `none`, whose scalar product with `v` has the
components `x v`. -/
def openB (B : V → V → R) (x : V → ι → ℤ) : Option V → Option V → TrivSqZeroExt R (ι → R)
  | none, none => 0
  | none, some v => TrivSqZeroExt.inr fun a => (x v a : R)
  | some v, none => TrivSqZeroExt.inr fun a => (x v a : R)
  | some v, some w => TrivSqZeroExt.inl (B v w)

variable {x : V → ι → ℤ}

omit [Fintype ι] in
theorem openB_comm (hB : ∀ v w, B v w = B w v) (v w : Option V) :
    openB B x v w = openB B x w v := by
  rcases v with _ | v <;> rcases w with _ | w <;> simp only [openB]
  rw [hB]

/-- The word with the additional vector at the place of the index `q`. -/
def openW (q : ℕ) (l : List (Letter V)) : List (Letter (Option V)) :=
  (l.map (Letter.on some)).map (Letter.put q (.vec none))

omit [Fintype ι] in
/-- The trace without the additional vector. -/
theorem openB_trace (l : List (Letter V)) : letterTrace (TrivSqZeroExt.inl d) (openB B x)
    (l.map (Letter.on some)) = TrivSqZeroExt.inl (letterTrace d B l) := by
  rw [← letterTrace_on (B := fun v w => TrivSqZeroExt.inl (B v w)) (TrivSqZeroExt.inl d) some l
    fun _ _ _ _ => rfl]
  exact (map_letterTrace (TrivSqZeroExt.inlHom R (ι → R)) d B l).symm

/-- **The product of the open index with a vector.** `β a v` are the scalar products with the
generators. -/
theorem contract_letterTrace (hB : ∀ v w, B v w = B w v) {β : ι → V → R}
    (hβ : ∀ v w, B v w = ∑ a, (x v a : R) * β a w) (v : V) {q : ℕ} {l : List (Letter V)}
    (hl : Paired (.idx q :: l)) : ∑ a, β a v *
      (letterTrace (TrivSqZeroExt.inl d) (openB B x) (openW q l)).snd a =
        letterTrace d B (l.map (Letter.put q (.vec v))) := by
  classical
  let f : (ι → R) →ₗ[R] R := ∑ a, β a v • LinearMap.proj a
  have hf (y : ι → R) : f y = ∑ a, β a v * y a := by simp [f, LinearMap.sum_apply]
  let ψ : TrivSqZeroExt R (ι → R) →+* TrivSqZeroExt R R := (TrivSqZeroExt.map f).toRingHom
  have hψ1 (r : R) : ψ (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl r := TrivSqZeroExt.map_inl f r
  have hψ2 (y : ι → R) : ψ (TrivSqZeroExt.inr y) = TrivSqZeroExt.inr (f y) :=
    TrivSqZeroExt.map_inr f y
  have hψ3 (p) : (ψ p).snd = f p.snd := TrivSqZeroExt.snd_map f p
  let B' : Option V → Option V → TrivSqZeroExt R R := fun v w => ψ (openB B x v w)
  have hB' (v w) : B' v w = B' w v := congrArg ψ (openB_comm hB v w)
  have hv (w : V) : f (fun a => (x w a : R)) = B v w := by
    rw [hf, hB, hβ]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h1 : ∀ w, B' none w = ∑ _i ∈ ({()} : Finset Unit),
      (TrivSqZeroExt.inr 1 : TrivSqZeroExt R R) * B' (some v) w := by
    intro w
    rw [Finset.sum_singleton]
    rcases w with _ | w
    · change ψ 0 = _ * ψ (TrivSqZeroExt.inr _)
      rw [map_zero, hψ2, TrivSqZeroExt.inr_mul_inr]
    · change ψ (TrivSqZeroExt.inr _) = _ * ψ (TrivSqZeroExt.inl _)
      rw [hψ2, hψ1, hv, TrivSqZeroExt.inr_mul_inl]
      congr 1
      simp
  have hl' : Paired (.idx q :: l.map (Letter.on (some : V → Option V))) := hl.on some
  have h2 := letterTrace_put_sum ({()} : Finset Unit) (TrivSqZeroExt.inl d) hB'
    (x := fun _ => TrivSqZeroExt.inr 1) (e := fun _ => some v) h1 _ q hl'
  rw [Finset.sum_singleton] at h2
  have h3 : letterTrace (TrivSqZeroExt.inl d) B'
      ((l.map (Letter.on some)).map (Letter.put q (.vec (some v)))) =
        TrivSqZeroExt.inl (letterTrace d B (l.map (Letter.put q (.vec v)))) := by
    have h4 := on_put (some : V → Option V) q (.vec v) l
    have h5 := congrArg ψ (openB_trace (d := d) (B := B) (x := x) (l.map (Letter.put q (.vec v))))
    rw [map_letterTrace, hψ1, hψ1, h4] at h5
    exact h5
  have h6 := congrArg TrivSqZeroExt.snd (map_letterTrace ψ (TrivSqZeroExt.inl d) (openB B x)
    (openW q l))
  rw [hψ3, hf, hψ1] at h6
  rw [h6]
  refine (congrArg TrivSqZeroExt.snd (h2.trans (congrArg _ h3))).trans ?_
  simp

variable {k : Type*} [CommRing k] [Algebra k R] (D : ι → Derivation k R R) (j : ι)

/-- The divergence `∑ D a (C a) + d * C j` of the components. -/
def divg (d : R) : TrivSqZeroExt R (ι → R) →+ R where
  toFun p := ∑ a, D a (p.snd a) + d * p.snd j
  map_zero' := by simp
  map_add' p q := by
    simp only [TrivSqZeroExt.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; ring

variable {D j}

/-- **The divergence of a trace with an open index.** The derivatives of the scalar products are
those for the momentum `j`, and `β a v` are the scalar products with the generators. -/
theorem div_letterTrace (hB : ∀ v w, B v w = B w v) {β : ι → V → R}
    (hβ : ∀ v w, B v w = ∑ a, (x v a : R) * β a w) (hd : ∀ a, D a d = 0)
    (hD : ∀ a v w, D a (B v w) = (x v j : R) * β a w + (x w j : R) * β a v) {q : ℕ}
    (l : List (Letter V)) (hl : Paired (.idx q :: l)) :
    divg D j d (letterTrace (TrivSqZeroExt.inl d) (openB B x) (openW q l)) =
      rep (fun v => (x v j : R)) (.idx q) (letterTrace d B) l := by
  classical
  set c : V → R := fun v => (x v j : R) with hc
  set d' : TrivSqZeroExt R (ι → R) := TrivSqZeroExt.inl d with hd'
  -- the word with the open index in front, from the shorter words
  have turn : ∀ (n : ℕ) (q : ℕ) (l : List (Letter V)), l.length = n + 1 → Paired (.idx q :: l) →
      (∀ m : List (Letter V), m.length = n → Paired m → count q m = 0 →
        divg D j d (letterTrace d' (openB B x) (.vec none :: m.map (Letter.on some))) =
          rep c (.idx q) (fun n => letterTrace d B (.idx q :: n)) m) →
      divg D j d (letterTrace d' (openB B x) (openW q l)) =
        rep c (.idx q) (letterTrace d B) l := by
    intro n q l hn hl ih
    obtain ⟨y, z, rfl, hy, hz⟩ := exists_split hl.count_one
    have hp : Paired (y ++ z) := (Paired.of_pair (hl.perm (List.perm_middle.cons _))).2
    have hp' : Paired (z ++ y) := hp.perm List.perm_append_comm
    have h0 : count q (z ++ y) = 0 := by rw [count_append, hy, hz]
    have e1 : openW q (y ++ .idx q :: z) =
        y.map (Letter.on some) ++ .vec none :: z.map (Letter.on some) := by
      rw [openW, List.map_append, List.map_cons]
      exact put_split (by rw [count_on, hy]) (by rw [count_on, hz]) _
    have e2 := letterTrace_append_comm (d := d') (openB_comm (x := x) hB) (y.map (Letter.on some))
      (.vec none :: z.map (Letter.on some)) (paired_insert' (by
        rw [← List.map_append]; exact hp.on some) none)
    rw [e1, e2, List.cons_append, ← List.map_append, ih (z ++ y) (by
      simp only [List.length_append, List.length_cons] at hn ⊢; omega) hp' h0,
      rep_append, rep_append, rep, coe, zero_mul, zero_add, add_comm]
    have pq (y z n : List (Letter V)) (hp : Paired (y ++ z)) (hq : count q (y ++ z) = 0)
        (hn : ∀ r, count r n = count r y + count r [(.idx q : Letter V)]) :
        Paired (n ++ .idx q :: z) := by
      intro r
      have h1 := hp r
      rw [count_append] at h1 hq
      rw [count_append, hn, count_idx, count_idx, count_nil]
      by_cases e : q = r
      · subst e; simp only [ite_true]; omega
      · simp only [ite_eq_right e]; omega
    congr 1
    · refine rep_congr fun n hn => ?_
      exact (letterTrace_append_comm hB n (.idx q :: z) (pq y z n hp (by
        rw [count_append, hy, hz]) hn)).symm
    · refine rep_congr fun n hn => ?_
      have h1 := pq z y n hp' h0 hn
      have h2 : Paired (y ++ .idx q :: n) := h1.perm
        (List.perm_append_comm.trans List.perm_middle.symm)
      exact (letterTrace_append_comm hB y (.idx q :: n) h2).symm
  -- the open index in front
  have head : ∀ (n q : ℕ) (m : List (Letter V)), m.length = n → Paired m → count q m = 0 →
      divg D j d (letterTrace d' (openB B x) (.vec none :: m.map (Letter.on some))) =
        rep c (.idx q) (fun n => letterTrace d B (.idx q :: n)) m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q m hm hp hq
      have h1 : (fun n => letterTrace d B (.idx q :: n)) = con (term d B (.idx q)) :=
        funext (letterTrace_con d B _)
      rw [h1, rep_con, letterTrace_con, con_map, map_con_add]
      refine con_congr fun z l hl => ?_
      have hzl : Paired (z :: l) := hp.perm hl.symm
      have hq' : count q (z :: l) = 0 := (count_perm hl q).trans hq
      have hq0 : count q l = 0 := Nat.le_zero.1 (hq' ▸ count_le_cons q z l)
      have hln : l.length + 1 = n := by rw [← hm, ← hl.length_eq, List.length_cons]
      have h2 : rep c (.idx q) (term d B (.idx q) z) l = -(pairing d B (.idx q) z) *
          rep c (.idx q) (fun n => letterTrace d B (joined (.idx q) z n)) l := rep_mul _ _ _
      rw [h2]
      rcases z with v | r
      · have hl2 : Paired l := paired_vec.1 hzl
        have h3 := rep_put (c := c) q (.vec v) (letterTrace d B) hq0
        have h4 : ∑ a, (x v a : R) * D a (letterTrace d B l) =
            rep c (.vec v) (letterTrace d B) l := by
          have h5 := deriv_letterTrace (d := d) (c := c) (e := v) hB (∑ a, (x v a : R) • D a)
            (by rw [sum_deriv]; simp [hd]) (fun w w' => by
              rw [sum_deriv, hβ v w', hβ v w, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => by rw [hD, hc]; ring) l hl2
          rw [← h5, sum_deriv]
        have h6 : term d' (openB B x) (.vec none) (Letter.on some (.vec v))
            (l.map (Letter.on some)) = TrivSqZeroExt.inr fun a =>
              -((x v a : R) * letterTrace d B l) := by
          change -(TrivSqZeroExt.inr fun a => (x v a : R)) * letterTrace d' (openB B x)
            (l.map (Letter.on some)) = _
          rw [hd', openB_trace, ← TrivSqZeroExt.inr_neg, TrivSqZeroExt.inr_mul_inl]
          congr 1
          funext a
          simp
        rw [h6]
        have h7 : divg D j d (TrivSqZeroExt.inr fun a => -((x v a : R) * letterTrace d B l)) =
            -(∑ a, (x v a : R) * D a (letterTrace d B l)) -
              d * (x v j : R) * letterTrace d B l := by
          change ∑ a, D a (-((x v a : R) * letterTrace d B l)) +
            d * -((x v j : R) * letterTrace d B l) = _
          simp only [map_neg, Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero,
            add_zero, Finset.sum_neg_distrib]
          ring
        rw [h7, h4]
        simp only [joined, pairing, term, coe, put_self, ite_true] at h3 ⊢
        rw [h3, hc]; ring
      · have hqr : r ≠ q := fun e => by simp [e] at hq'
        have h3 := rep_put (c := c) q (.idx r) (letterTrace d B) hq0
        have h4 : term d' (openB B x) (.vec none) (Letter.on some (.idx r))
            (l.map (Letter.on some)) = -letterTrace d' (openB B x) (openW r l) := by
          change -(1 : TrivSqZeroExt R (ι → R)) * _ = _
          rw [neg_one_mul]; rfl
        obtain ⟨n', hn'⟩ : ∃ n', l.length = n' + 1 := by
          have := hzl.count_one
          rcases l with _ | ⟨a, l⟩
          · simp at this
          · exact ⟨l.length, rfl⟩
        rw [h4, map_neg, turn n' r l hn' hzl fun m h5 h6 h7 => ih n' (by omega) r m h5 h6 h7]
        simp only [joined, pairing, coe, ite_eq_right hqr.symm] at h3 ⊢
        rw [h3]; ring
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := by
    have := hl.count_one
    rcases l with _ | ⟨a, l⟩
    · simp at this
    · exact ⟨l.length, rfl⟩
  exact turn n q l hn hl fun m h1 h2 h3 => head n q m h1 h2 h3

end Open

/-! ### Words with propagators -/

/-- The sum over the vectors of a word with propagators, each replaced by the site `z`. The
numerator of a propagator is `M - slash v`. -/
def slots (c : V → R) (z : Letter V) : (List (Factor V) → R) → List (Factor V) → R
  | _, [] => 0
  | K, .site y :: s => coe c y * K (.site z :: s) + slots c z (fun n => K (.site y :: n)) s
  | K, .prop v :: s => -(c v * K (.site z :: s)) + slots c z (fun n => K (.prop v :: n)) s

theorem slots_lin (z : Letter V) (r : R) (K H : List (Factor V) → R) (s : List (Factor V)) :
    slots c z (fun n => r * K n - H n) s = r * slots c z K s - slots c z H s := by
  induction s generalizing K H with
  | nil => simp [slots]
  | cons y s ih =>
    rcases y with y | v
    · rw [slots, slots, slots, ih (fun n => K (.site y :: n)) fun n => H (.site y :: n)]; ring
    · rw [slots, slots, slots, ih (fun n => K (.prop v :: n)) fun n => H (.prop v :: n)]; ring

theorem ev_lin (r : R) (f g : List (Letter V) → R) (w : List (Factor V)) :
    ev (fun l => r * f l - g l) M w = r * ev f M w - ev g M w := by
  have h := ev_add (fun l => r * f l) (fun l => -1 * g l) M w
  rw [ev_mul, ev_mul] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- **The replacement in a word that is multiplied out.** -/
theorem ev_rep (z : Letter V) (f : List (Letter V) → R) (w : List (Factor V)) :
    ev (rep c z f) M w = slots c z (ev f M) w := by
  induction w generalizing f with
  | nil => rw [ev_nil]; rfl
  | cons y w ih =>
    rcases y with y | v
    · have h1 : (fun s => ev f M (.site y :: s)) = ev (fun l => f (y :: l)) M :=
        funext fun s => ev_site _ _ _ _
      rw [slots, h1, ← ih, ev_site, ev_site, ← ev_mul, ← ev_add]
      rfl
    · have h1 : (fun s => ev f M (.prop v :: s)) = fun s => M * ev f M s -
          ev (fun l => f (.vec v :: l)) M s := funext fun s => by rw [ev_prop, ev_lin]
      rw [slots, h1, slots_lin, ← ih, ← ih, ev_site, ev_prop]
      have h2 : (fun l => M * rep c z f l - rep c z f (.vec v :: l)) = fun l =>
          M * rep c z f l - (c v * f (z :: l) + rep c z (fun n => f (.vec v :: n)) l) := rfl
      rw [h2, ev_lin, ev_add, ev_mul]
      ring

/-- An additive map that commutes with the mass. -/
theorem map_ev_add {S : Type*} [CommRing S] (φ : S →+ R) {m : S} (h : ∀ t, φ (m * t) = M * φ t)
    (f : List (Letter V) → S) (w : List (Factor V)) :
    φ (ev f m w) = ev (fun l => φ (f l)) M w := by
  induction w generalizing f with
  | nil => rw [ev_nil, ev_nil]
  | cons y w ih =>
    rcases y with y | v
    · rw [ev_site, ev_site, ih]
    · rw [ev_prop, ev_prop, ih]
      simp only [map_sub, h]

theorem ev_mem {S : Subring R} (hM : M ∈ S) {f : List (Letter V) → R} (hf : ∀ l, f l ∈ S)
    (w : List (Factor V)) : ev f M w ∈ S := by
  induction w generalizing f with
  | nil => rw [ev_nil]; exact hf _
  | cons y w ih =>
    rcases y with y | v
    · rw [ev_site]; exact ih fun l => hf _
    · rw [ev_prop]; exact ih fun l => S.sub_mem (S.mul_mem hM (hf _)) (hf _)

/-! ### Words with an open index -/

section OpenWord

variable {ι : Type*} [Fintype ι] {x : V → ι → ℤ} {q : ℕ} {s : List (Factor V)}

omit [Fintype ι] in
/-- The trace of a word with propagators, with the additional vector at the place of `q`. -/
def openT (d M : R) (B : V → V → R) (x : V → ι → ℤ) (q : ℕ) (s : List (Factor V)) :
    TrivSqZeroExt R (ι → R) :=
  ev (fun l => letterTrace (TrivSqZeroExt.inl d) (openB B x) (openW q l)) (TrivSqZeroExt.inl M) s

omit [CommRing R] in
theorem PairedF.mark (hp : PairedF (.site (.idx q) :: s)) {l : List (Letter V)}
    (hl : ∀ r, count r l = countF r s) : Paired (.idx q :: l) := fun r => by
  have := hp r
  rw [countF_idx] at this
  rwa [count_idx, hl]

/-- **The product of the open index with a vector**, for a word with propagators. -/
theorem contract_wordTrace (hB : ∀ v w, B v w = B w v) {β : ι → V → R}
    (hβ : ∀ v w, B v w = ∑ a, (x v a : R) * β a w) (v : V)
    (hp : PairedF (.site (.idx q) :: s)) : ∑ a, β a v * (openT d M B x q s).snd a =
      ev (fun l => letterTrace d B (l.map (Letter.put q (.vec v)))) M s := by
  let φ : TrivSqZeroExt R (ι → R) →+ R :=
    { toFun := fun p => ∑ a, β a v * p.snd a
      map_zero' := by simp
      map_add' := fun p r => by
        simp only [TrivSqZeroExt.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  refine (map_ev_add (M := M) φ (fun t => ?_) _ s).trans
    (ev_congr fun l hl => contract_letterTrace hB hβ v (hp.mark hl))
  change ∑ a, β a v * (TrivSqZeroExt.inl M * t).snd a = M * ∑ a, β a v * t.snd a
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by simp; ring

/-- **The divergence of a word with an open index.** -/
theorem div_wordTrace {k : Type*} [CommRing k] [Algebra k R] {D : ι → Derivation k R R} {j : ι}
    (hB : ∀ v w, B v w = B w v) {β : ι → V → R}
    (hβ : ∀ v w, B v w = ∑ a, (x v a : R) * β a w) (hd : ∀ a, D a d = 0) (hM : ∀ a, D a M = 0)
    (hD : ∀ a v w, D a (B v w) = (x v j : R) * β a w + (x w j : R) * β a v)
    (hp : PairedF (.site (.idx q) :: s)) :
    ∑ a, D a ((openT d M B x q s).snd a) + d * (openT d M B x q s).snd j =
      slots (fun v => (x v j : R)) (.idx q) (wordTrace d B M) s := by
  have h1 : slots (fun v => (x v j : R)) (.idx q) (wordTrace d B M) s =
      ev (rep (fun v => (x v j : R)) (.idx q) (letterTrace d B)) M s := (ev_rep _ _ _).symm
  rw [h1]
  refine (map_ev_add (M := M) (divg D j d) (fun t => ?_) _ s).trans
    (ev_congr fun l hl => div_letterTrace hB hβ hd hD l (hp.mark hl))
  change ∑ a, D a ((TrivSqZeroExt.inl M * t).snd a) + d * (TrivSqZeroExt.inl M * t).snd j =
    M * (∑ a, D a (t.snd a) + d * t.snd j)
  have h2 (a) : (TrivSqZeroExt.inl M * t).snd a = M * t.snd a := by simp
  have h3 (a) : D a (M * t.snd a) = M * D a (t.snd a) := by
    rw [Derivation.leibniz, hM, smul_zero, add_zero, smul_eq_mul]
  simp only [h2, h3, Finset.mul_sum, mul_add]
  ring

omit [Fintype ι] in
/-- The components of the open index lie in the subring of the scalar products. -/
theorem openT_mem {S : Subring R} (hd : d ∈ S) (hM : M ∈ S) (hB : ∀ v w, B v w ∈ S) (a : ι) :
    (openT d M B x q s).snd a ∈ S := by
  let S' : Subring (TrivSqZeroExt R (ι → R)) :=
    { carrier := {p | p.fst ∈ S ∧ ∀ a, p.snd a ∈ S}
      mul_mem' := fun {p r} hp hr => ⟨by
        rw [TrivSqZeroExt.fst_mul]; exact S.mul_mem hp.1 hr.1, fun a => by
        have : (p * r).snd a = p.fst * r.snd a + r.fst * p.snd a := by simp
        rw [this]
        exact S.add_mem (S.mul_mem hp.1 (hr.2 a)) (S.mul_mem hr.1 (hp.2 a))⟩
      one_mem' := ⟨S.one_mem, fun a => S.zero_mem⟩
      add_mem' := fun {p r} hp hr =>
        ⟨S.add_mem hp.1 hr.1, fun a => S.add_mem (hp.2 a) (hr.2 a)⟩
      zero_mem' := ⟨S.zero_mem, fun a => S.zero_mem⟩
      neg_mem' := fun {p} hp => ⟨S.neg_mem hp.1, fun a => S.neg_mem (hp.2 a)⟩ }
  have h1 {r : R} (hr : r ∈ S) : TrivSqZeroExt.inl r ∈ S' := ⟨hr, fun a => S.zero_mem⟩
  have h2 (v : V) : TrivSqZeroExt.inr (fun a => (x v a : R)) ∈ S' :=
    ⟨S.zero_mem, fun a => intCast_mem S _⟩
  have h3 : openT d M B x q s ∈ S' := by
    refine ev_mem (h1 hM) (fun l => letterTrace_mem (P := fun _ => True) ⟨h1 hd,
      fun v w _ _ => ?_⟩ _ fun _ _ => trivial) s
    rcases v with _ | v <;> rcases w with _ | w
    exacts [S'.zero_mem, h2 w, h2 v, h1 (hB v w)]
  exact h3.2 a

end OpenWord

/-! ### The insertion in a propagator -/

section Insert

variable (hB : ∀ v w, B v w = B w v) (v : V) {a s : List (Factor V)}
include hB

/-- **The insertion of a vector** between two propagators with the momentum `v`. -/
theorem wordTrace_insert_vec (e : V) (h : PairedF (a ++ s)) :
    wordTrace d B M (a ++ .prop v :: .site (.vec e) :: .prop v :: s) =
      (B v v + M ^ 2) * wordTrace d B M (a ++ .site (.vec e) :: s) +
        2 * (B v e * wordTrace d B M (a ++ .prop v :: s)) := by
  simp only [wordTrace_eq_ev, ev_append, ev_prop, ev_site]
  rw [← ev_mul, ← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ?_
  rw [← ev_mul, ← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun m hm => ?_
  have hp : Paired (l ++ m) := h.letters hl hm
  have h1 := letterTrace_swap d hB l m v e hp
  have h2 := letterTrace_swap d hB l (.vec v :: m) v e (paired_insert' hp v)
  have h3 := letterTrace_vec_vec d hB (l ++ [.vec e]) m v (paired_insert hp e)
  simp only [List.append_assoc, List.singleton_append] at h3
  linear_combination -M * h1 + h2 - h3

/-- **The insertion of an index** between two propagators with the momentum `v`. The other place of
the index gets the vector `v`. -/
theorem wordTrace_insert_idx {q : ℕ} (h : PairedF (.site (.idx q) :: (a ++ s))) :
    wordTrace d B M (a ++ .prop v :: .site (.idx q) :: .prop v :: s) =
      (B v v + M ^ 2) * wordTrace d B M (a ++ .site (.idx q) :: s) + 2 *
        ev (fun l => letterTrace d B (l.map (Letter.put q (.vec v)))) M (a ++ .prop v :: s) := by
  simp only [wordTrace_eq_ev, ev_append, ev_prop, ev_site]
  rw [← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ?_
  rw [← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun m hm => ?_
  have hp : Paired (.idx q :: (l ++ m)) := fun r => by
    have h0 := h r
    rw [countF_idx, countF_append] at h0
    rw [count_idx, count_append, hl, hm]
    exact h0
  have hp2 : Paired (l ++ .idx q :: m) := hp.perm List.perm_middle.symm
  have h1 := letterTrace_swap_idx d hB l m v q hp
  have h2 := letterTrace_swap_idx d hB l (.vec v :: m) v q (paired_vec.1 ((paired_vec.2 hp).perm
    ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons _)) |> fun h3 =>
      (paired_vec (v := v)).2 h3))
  have h3 := letterTrace_vec_vec d hB (l ++ [.idx q]) m v (by simpa using hp2)
  simp only [List.append_assoc, List.singleton_append] at h3
  have h4 : (l ++ .vec v :: m).map (Letter.put q (.vec v)) =
      l.map (Letter.put q (.vec v)) ++ .vec v :: m.map (Letter.put q (.vec v)) := by
    rw [List.map_append, List.map_cons]; rfl
  linear_combination -M * h1 + h2 - h3

end Insert

end QED.DimReg.FormalTrace

end
