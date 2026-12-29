/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.EndSums
import Mathlib.Tactic.Ring

/-!
# A fast test of the ends of a row

The tests `EndBlock.test` and `Block.finFirst`, `Block.farFirst` compare the first coefficients of
the stored row with those of the sum of the multiples of the further rows. The test `endTest` The
    tests here do
the same with the sums of `QED.FourLoop.GroupV.Rows.EndSums`, in one pass over the functions. The
functions can be tested in parts; the time of the kernel grows faster than the number of functions
in one theorem.

* `funK`: the test of one function; `endHead`, `endPart`: **the test** of a block at an end, without
  the functions, and for some of the functions;
* `endParts_sound`: they imply the tests of `RowEndTest` and `RowEndLimit`, and give the weights of
  the constants;
* `FinEndOk`, `FarEndOk`: all tests of a block on the first and on the last leg; `finCon_of`,
  `farCon_of`: the conditions `FinCon`, `FarCon` for all blocks of the leg.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open Polynomial Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {cv pre : List ℤ → List ℤ} {ps : List ℕ} {D n : ℕ}

/-! ### The tests of one function -/

/-- The first `n` numbers of the list are zero; the test `k` of the others. -/
def zeroK (n : ℕ) : List ℤ → (List ℤ → Bool) → Bool :=
  Nat.rec (motive := fun _ => List ℤ → (List ℤ → Bool) → Bool) (fun l k => k l)
    (fun _ ih l k => List.rec (motive := fun _ => Bool) false
      (fun y l _ => and (Nat.beq (Int.natAbs y) 0) (ih l k)) l) n

private theorem zeroK_sound : ∀ {n : ℕ} {l : List ℤ} {k : List ℤ → Bool}, zeroK n l k = true →
    (∀ i < n, l.getD i 0 = 0) ∧ k (l.drop n) = true
  | 0, _, _, h => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | _ + 1, [], _, h => absurd h Bool.false_ne_true
  | n + 1, y :: l, k, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨h3, h4⟩ := zeroK_sound (n := n) (l := l) h2
    refine ⟨fun i hi => ?_, h4⟩
    cases i with
    | zero => exact Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true h1)
    | succ i => exact h3 i (Nat.lt_of_succ_lt_succ hi)

/-- The first `n` numbers of the list times `e`, divided by `c`; if `b` is true, the test that
nothing is left. -/
def quotK (c e : ℕ) (b : Bool) (n : ℕ) : List ℤ → (List ℤ → List ℤ → Bool) → Bool :=
  Nat.rec (motive := fun _ => List ℤ → (List ℤ → List ℤ → Bool) → Bool) (fun l k => k [] l)
    (fun _ ih l k => List.rec (motive := fun _ => Bool) false
      (fun y l _ => bindM (Int.mul (Int.ofNat e) y) fun a => bindM
          (Int.ediv a (Int.ofNat c)) fun z =>
        and (or (not b) (Nat.beq (Nat.mod (Int.natAbs a) c) 0)) (ih l fun q => k (z :: q))) l) n

private theorem quotK_sound {c e : ℕ} {b : Bool} : ∀ {n : ℕ} {l : List ℤ}
    {k : List ℤ → List ℤ → Bool},
    quotK c e b n l k = true → ∃ q : List ℤ, q.length = n ∧ n ≤ l.length ∧
      (∀ i < n, q.getD i 0 = Int.ediv (e * l.getD i 0) c ∧
        (b = true → (c : ℤ) * q.getD i 0 = e * l.getD i 0)) ∧ k q (l.drop n) = true
  | 0, _, _, h => ⟨[], rfl, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | _ + 1, [], _, h => absurd h Bool.false_ne_true
  | n + 1, y :: l, k, h => by
    replace h : bindM ((e : ℤ) * y) (fun a => bindM (Int.ediv a (Int.ofNat c)) fun z =>
      and (or (not b) (Nat.beq (Nat.mod (Int.natAbs a) c) 0))
        (quotK c e b n l fun q => k (z :: q))) = true := h
    rw [bindM_eq, bindM_eq] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨q, h3, h4, h5, h6⟩ := quotK_sound (n := n) (l := l) h2
    refine ⟨Int.ediv (e * y) c :: q, congrArg Nat.succ h3, Nat.succ_le_succ h4, fun i hi => ?_, h6⟩
    cases i with
    | succ i => simpa using h5 i (Nat.lt_of_succ_lt_succ hi)
    | zero =>
      refine ⟨rfl, fun hb => ?_⟩
      rw [hb, Bool.not_true, Bool.false_or] at h1
      have h7 : (c : ℤ) ∣ e * y := Int.natCast_dvd.2
        (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1))
      exact Int.mul_ediv_cancel' h7

/-- The first coefficients of the row for one power of the logarithm: `d` coefficients of the sums
are zero, `n - d` are divisible, both only up to the number `n`. -/
def plainK (c e d n : ℕ) (l : List ℤ) (k : List ℤ → Bool) : Bool :=
  zeroK (Nat.min d n) l fun l => quotK c e true (Nat.sub n d) l fun q _ => k q

/-- The same for a function with a constant term, whose number is `n'`. The coefficients between
are not tested, and the coefficient `r` of the row belongs to the constant term `x`. -/
def constK (c e d n n' : ℕ) (r x : ℤ) (l : List ℤ) (k : List ℤ → Bool) : Bool :=
  and (and (Nat.ble d n) (Nat.ble n n')) (zeroK d l fun l => quotK c e true (Nat.sub n d)
      l fun q l =>
    quotK c e false (Nat.sub n' n) l fun q' l => List.rec (motive := fun _ => Bool) false
      (fun y _ _ => and (decide (Int.sub (Int.mul (Int.ofNat c) r) (Int.mul (Int.ofNat e) y) = x))
        (k (q ++ (q' ++ [r])))) l)

/-- The lists for the other powers of the logarithm. -/
def plainsK (c e d n : ℕ) (K : List (List ℤ)) : (List (List ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List ℤ) → Bool) → Bool) (fun k => k [])
    (fun l _ ih k => plainK c e d n l fun q => ih fun L => k (q :: L)) K

/-- The list `q` contains the coefficients of the row up to the number `n`. -/
def Quots (B : EndBlock) (d q j n : ℕ) (l l' : List ℤ) : Prop :=
  l' = (List.range (n - d)).map (fun i => Int.ediv (B.de j * l.getD (i + d) 0)
      (B.den * B.nu j * q)) ∧
    ∀ i < n, B.diff d q j l' l i = 0

private theorem list_eq_map {l : List ℤ} {n : ℕ} {f : ℕ → ℤ} (h : l.length = n)
    (h1 : ∀ i < n, l.getD i 0 = f i) : l = (List.range n).map f := by
  refine List.ext_getElem (by simpa using h) fun i h2 h3 => ?_
  rw [List.getElem_map, List.getElem_range, ← h1 i (h ▸ h2), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

private theorem getD_drop (l : List ℤ) (d i : ℕ) : (l.drop d).getD i 0 = l.getD (i + d) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD, add_comm]

private theorem quots_of {B : EndBlock} {d q j n : ℕ} {l l' : List ℤ}
    (h1 : ∀ i < min d n, l.getD i 0 = 0)
    (h2 : l'.length = n - d) (h3 : ∀ i < n - d,
      l'.getD i 0 = Int.ediv (B.de j * l.getD (i + d) 0) (B.den * B.nu j * q) ∧
        (B.den * B.nu j * q : ℤ) * l'.getD i 0 = B.de j * l.getD (i + d) 0) :
    Quots B d q j n l l' := by
  refine ⟨list_eq_map h2 fun i hi => (h3 i hi).1, fun i hi => ?_⟩
  rw [EndBlock.diff]
  by_cases h : i < d
  · rw [Nat.blt_eq.to_iff.2 h, Bool.cond_true, h1 i (lt_min h hi), mul_zero, sub_zero]
  · rw [Bool.eq_false_iff.2 fun h' => h (Nat.blt_eq.to_iff.1 h'), Bool.cond_false,
      (h3 (i - d) (by omega)).2, Nat.sub_add_cancel (not_lt.1 h), sub_self]

private theorem plainK_sound {B : EndBlock} {d q j n : ℕ} {l : List ℤ} {k : List ℤ → Bool}
    (h : plainK (B.den * B.nu j * q) (B.de j) d n l k = true) :
    ∃ l', Quots B d q j n l l' ∧ k l' = true := by
  obtain ⟨h1, h2⟩ := zeroK_sound h
  obtain ⟨l', h3, -, h4, h5⟩ := quotK_sound h2
  refine ⟨l', quots_of h1 h3 fun i hi => ?_, h5⟩
  obtain ⟨h6, h7⟩ := h4 i hi
  have h8 : min d n = d := min_eq_left (by omega)
  have e1 : (l.drop (Nat.min d n)).getD i 0 = l.getD (i + d) 0 := by
    rw [show Nat.min d n = d from h8, getD_drop]
  rw [e1] at h6 h7
  exact ⟨by simpa using h6, by simpa using h7 rfl⟩

private theorem plainsK_sound {B : EndBlock} {d q j n : ℕ} : ∀ {K : List (List ℤ)}
    {k : List (List ℤ) → Bool}, plainsK (B.den * B.nu j * q) (B.de j) d n K k = true →
      ∃ L : List (List ℤ), (∀ t < K.length, Quots B d q j n (K.getD t [])
          (L.getD t [])) ∧ k L = true
  | [], _, h => ⟨[], fun t ht => absurd ht (Nat.not_lt_zero t), h⟩
  | l :: K, k, h => by
    obtain ⟨l', h1, h2⟩ := plainK_sound (k := fun q' => plainsK (B.den * B.nu j * q) (B.de j) d n K
      fun L => k (q' :: L)) h
    obtain ⟨L, h3, h4⟩ := plainsK_sound (K := K) h2
    refine ⟨l' :: L, fun t ht => ?_, h4⟩
    cases t with
    | zero => exact h1
    | succ t => simpa using h3 t (Nat.lt_of_succ_lt_succ ht)

/-- **The tests of the weight of the function `j`** with the sums `K`, all of length `n`; the size
of the function is a bound with the exponent `P j / w`. The number `x j` is the constant term,
times the denominators. The test `f` gets the first coefficients of the row. -/
def funK (B : EndBlock) (P : ℕ → ℤ) (w : ℕ) (con : ℕ → Bool) (x : ℕ → ℤ) (m q j : ℕ)
    (K : List (List ℤ)) (f : List (List ℤ) → Bool) : Bool :=
  bindM (P j) fun p => bindN (Size.num (.bd p w) B.s B.a m) fun n =>
  bindN (Nat.add m (B.E j)) fun d => bindN (Nat.mul (Nat.mul B.den (B.nu j)) q) fun c =>
  bindN (B.de j) fun e =>
  and (decide ((2 * w * (B.a + m) : ℤ) < w * B.s + 2 * p + 2 * w * n))
    (Bool.rec (and (decide (x j = 0)) (plainsK c e d n K f))
      (List.rec (motive := fun _ => Bool) false (fun l K _ =>
        constK c e d n (B.conNum m) (B.r j) (x j) l fun l => plainsK c e d n K fun L => f
            (l :: L)) K)
          (con j && B.hasC m))

section

variable {B : EndBlock} {Xs : List Further} {P : ℕ → ℤ} {w e : ℕ} {τ : ℕ → Size} {con : ℕ → Bool}
  {x : ℕ → ℤ} {m q j : ℕ} {K : List (List ℤ)}

/-- What the test of one function gives. -/
structure FunOk (B : EndBlock) (cv : List ℤ → List ℤ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (x : ℕ → ℤ) (m q q' j : ℕ) (L : List (List ℤ)) : Prop where
  test : B.funTest cv Xs σ m q j = true
  tgt : ∀ t < B.T, B.tgtC cv Xs σ con m q j t = L.getD t []
  val : B.conVal cv Xs σ con m q j = x j / (B.den * 2 ^ B.P * B.de j * q')

private theorem first_eq (B : EndBlock) {d q n j t : ℕ} (k : List ℤ) : B.first d q n false j t k =
    (List.range (n - d)).map fun i => Int.ediv (B.de j * k.getD (i + d) 0)
        (B.den * B.nu j * q) := rfl

private theorem first_scale (B : EndBlock) {f d q n n' j t : ℕ} {lim : Bool} {k k' : List ℤ}
    (hf : 0 < f)
    (hn : n' ≤ n) (h : ∀ i < n, k'.getD i 0 = f * k.getD i 0) :
    B.first d (f * q) n' lim j t k' = B.first d q n' lim j t k := by
  refine List.map_congr_left fun i hi => ?_
  rw [h (i + d) (by have := List.mem_range.1 hi; omega)]
  have h1 : (B.de j : ℤ) * (f * k.getD (i + d) 0) = f * (B.de j * k.getD (i + d) 0) := by ring
  have h2 : (B.den * B.nu j * (f * q : ℕ) : ℤ) = f * (B.den * B.nu j * q) := by push_cast; ring
  have h3 : ((B.de j : ℤ) * (f * k.getD (i + d) 0)).ediv (B.den * B.nu j * (f * q : ℕ)) =
      ((B.de j : ℤ) * k.getD (i + d) 0).ediv (B.den * B.nu j * q) := by
    rw [h1, h2]
    exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hf)
  exact congrArg (fun z => cond _ _ z) h3

private theorem diff_scale (B : EndBlock) {f d q n j i : ℕ} {l k k' : List ℤ} (hi : i < n)
    (h : ∀ i < n, k'.getD i 0 = f * k.getD i 0) :
    B.diff d (f * q) j l k' i = f * B.diff d q j l k i := by
  rw [EndBlock.diff, EndBlock.diff, h i hi]
  cases Nat.blt i d <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

/-- The sums over the further rows, if all entries have the factor `f`. -/
theorem comb_scale {cv cv' : List ℤ → List ℤ} {f n : ℕ}
    (hs : ∀ l, ∀ i < n, (cv l).getD i 0 = f * (cv' l).getD i 0) (g : Further → List ℤ) (t : ℕ)
    (Xs : List Further) (w : List Weight) {i : ℕ} (hi : i < n) :
    (comb cv g t Xs w).getD i 0 = f * (comb cv' g t Xs w).getD i 0 := by
  rw [← coeff_polL, ← coeff_polL, ← coeff_C_mul, polL_comb, polL_comb, mul_sum, finsetSum_coeff,
    finsetSum_coeff]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, coeff_mul_congr (r := C (f : ℤ) * polL (cv' (g Xs[e]))) (fun i hi => by
    rw [coeff_C_mul, coeff_polL, coeff_polL, hs _ i hi]) hi]
  congr 1
  ring_nf

/-- **The soundness of the test of one function.** The sums `K` have the length `n`. They are
computed without the common factor `φ`. -/
theorem funK_sound {φ : ℕ} {cv' : List ℤ → List ℤ} (hf : 0 < φ)
    (hs : ∀ l, ∀ i < n, (cv l).getD i 0 = φ * (cv' l).getD i 0) (hT : 0 < B.T) (hl : B.T ≤ K.length)
    (hK : ∀ t < B.T, (K.getD t []).length = n ∧
      Starts (K.getD t []) (polL (comb cv' (fun X => X.get j) t Xs B.w)))
    {f : List (List ℤ) → Bool} (h : funK B P w con x m q j K f = true)
    (hn : Size.num (.bd (P j) w) B.s B.a m ≤ n) (hn' : (con j && B.hasC m) = true →
        B.conNum m < n) :
    ∃ L, FunOk B cv Xs (fun j => .bd (P j) w) con x m (φ * q) q j L ∧ f L = true := by
  rw [funK, bindM_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h⟩ := h
  set ν := Size.num (.bd (P j) w) B.s B.a m with hν
  have hk (t : ℕ) (ht : t < B.T) : ∀ i < n, (comb cv (fun X => X.get j) t Xs B.w).getD i 0 =
      φ * (K.getD t []).getD i 0 := fun i hi => by
    rw [(hK t ht).2 i ((hK t ht).1 ▸ hi), coeff_polL, comb_scale hs _ _ _ _ hi]
  -- the test of the weight from the lists of quotients
  have key (g : ℕ → List ℤ) (hg : ∀ t < B.T, g t = B.first (m + B.E j) q ν false j t (K.getD t []) ∧
      ∀ i < ν, B.diff (m + B.E j) q j (g t) (K.getD t []) i = 0) :
      B.funTest cv Xs (fun j => .bd (P j) w) m (φ * q) j = true := by
    have h2 (t : ℕ) (ht : t < B.T) (i : ℕ) (hi : i < ν) :
        B.funCf cv Xs (fun j => .bd (P j) w) m (φ * q) j t i = 0 := by
      have h3 : B.funCf cv Xs (fun j => .bd (P j) w) m (φ * q) j t i =
          B.diff (m + B.E j) (φ * q) j (B.first (m + B.E j) (φ * q) ν false j t
            (comb cv (fun X => X.get j) t Xs B.w)) (comb cv (fun X => X.get j) t Xs B.w) i := rfl
      rw [h3, first_scale B hf hn (hk t ht), diff_scale B (hi.trans_le hn) (hk t ht), ← (hg t ht).1,
        (hg t ht).2 i hi, mul_zero]
    refine (Bool.and_eq_true _ _).to_iff.2 ⟨(Bool.and_eq_true _ _).to_iff.2 ⟨h1, rfl⟩, ?_⟩
    exact allBelow_of fun t ht => allBelow_of fun i hi => decide_eq_true (h2 t ht i hi)
  have hquot {t : ℕ} {l' : List ℤ} (hq : Quots B (m + B.E j) q j ν (K.getD t []) l') :
      l' = B.first (m + B.E j) q ν false j t (K.getD t []) := hq.1
  have htgt (t : ℕ) (ht : t < B.T) : B.tgt cv Xs (fun j => .bd (P j) w) m (φ * q) j t =
      B.first (m + B.E j) q ν false j t (K.getD t []) := first_scale B hf hn (hk t ht)
  cases hc : con j && B.hasC m with
  | false =>
    rw [hc] at h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨L, h4, h5⟩ := plainsK_sound h3
    replace h4 := fun t ht => h4 t (lt_of_lt_of_le ht hl)
    refine ⟨L, ⟨key (fun t => L.getD t []) fun t ht => ⟨hquot (h4 t ht), (h4 t ht).2⟩,
      fun t ht => ?_, ?_⟩, h5⟩
    · rw [EndBlock.tgtC, hc, htgt t ht, hquot (h4 t ht)]
      rfl
    · rw [EndBlock.conVal, hc, of_decide_eq_true h2, Bool.cond_false]
      simp
  | true =>
    rw [hc] at h
    have hn' := hn' hc
    cases K with
    | nil => exact absurd h Bool.false_ne_true
    | cons l K =>
      obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h
      obtain ⟨h2, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
      have h2 : m + B.E j ≤ ν := Nat.le_of_ble_eq_true h2
      have h4 : ν ≤ B.conNum m := Nat.le_of_ble_eq_true h4
      obtain ⟨h5, h6⟩ := zeroK_sound h3
      obtain ⟨a, a1, -, a2, h7⟩ := quotK_sound h6
      obtain ⟨b, b1, -, b2, h8⟩ := quotK_sound h7
      rw [List.drop_drop, List.drop_drop] at h8
      have e1 : Nat.add m (B.E j) + (Nat.sub ν (Nat.add m (B.E j)) + Nat.sub (B.conNum m) ν) =
        B.conNum m := by change m + B.E j + (ν - (m + B.E j) + (B.conNum m - ν)) = _; omega
      have e2 : Nat.add m (B.E j) + Nat.sub ν (Nat.add m (B.E j)) = ν := by
        change m + B.E j + (ν - (m + B.E j)) = _; omega
      rw [e1] at h8
      rw [List.drop_drop, e2] at b2
      have h0 : (0 : ℕ) < B.T := hT
      have e3 : (l.drop (B.conNum m)).getD 0 0 = l.getD (B.conNum m) 0 :=
          by rw [getD_drop, zero_add]
      cases hl' : l.drop (B.conNum m) with
      | nil => rw [hl'] at h8; exact absurd h8 Bool.false_ne_true
      | cons y l' =>
        rw [hl'] at h8 e3
        have e3 : y = l.getD (B.conNum m) 0 := e3
        obtain ⟨h9, h10⟩ := (Bool.and_eq_true _ _).to_iff.1 h8
        have h9 := of_decide_eq_true h9
        obtain ⟨L, h11, h12⟩ := plainsK_sound h10
        have hK' : B.T ≤ K.length + 1 := hl
        have h13 : Quots B (m + B.E j) q j ν l a := by
          refine quots_of (fun i hi => h5 i (lt_of_lt_of_le hi (min_le_left _ _))) a1 fun i hi => ?_
          obtain ⟨h6, h7⟩ := a2 i hi
          rw [getD_drop] at h6 h7
          exact ⟨by simpa using h6, by simpa using h7 rfl⟩
        have h14 : B.first (m + B.E j) q (B.conNum m + 1) true j 0 l = a ++ (b ++ [B.r j]) := by
          symm
          refine list_eq_map ?_ fun i hi => ?_
          · simp only [List.length_append, a1, b1, List.length_singleton]
            change ν - (m + B.E j) + (B.conNum m - ν + 1) = B.conNum m + 1 - (m + B.E j)
            omega
          · have a1' : a.length = ν - (m + B.E j) := a1
            have b1' : b.length = B.conNum m - ν := b1
            rcases lt_or_ge i (ν - (m + B.E j)) with c1 | c1
            · rw [Bool.true_and, Nat.beq_refl, Bool.true_and, beq_ne (by omega), Bool.cond_false,
                List.getD_eq_getElem?_getD, List.getElem?_append_left (a1' ▸ c1),
                ← List.getD_eq_getElem?_getD, (a2 i c1).1, getD_drop]
              simp
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (a1' ▸ c1), a1']
              rcases lt_or_ge (i - (ν - (m + B.E j))) (B.conNum m - ν) with c2 | c2
              · rw [Bool.true_and, Nat.beq_refl, Bool.true_and, beq_ne (by omega), Bool.cond_false,
                  List.getElem?_append_left (b1' ▸ c2), ← List.getD_eq_getElem?_getD,
                  (b2 _ c2).1, getD_drop,
                  show i - (ν - (m + B.E j)) + ν = i + (m + B.E j) by omega]
                simp
              · obtain rfl : i = B.conNum m - (m + B.E j) := by omega
                rw [Bool.true_and, Nat.beq_refl, Bool.true_and,
                  show Nat.beq (Nat.succ (B.conNum m - (m + B.E j)))
                      (B.conNum m + 1 - (m + B.E j)) =
                    true by rw [Nat.succ_eq_add_one, ← Nat.sub_add_comm (h2.trans h4)]; exact
                        Nat.beq_refl _,
                  Bool.cond_true, List.getElem?_append_right (b1' ▸ c2), b1',
                  show B.conNum m - (m + B.E j) - (ν - (m + B.E j)) - (B.conNum m - ν) = 0 by omega]
                rfl
        have h16 : B.tgtC cv Xs (fun j => .bd (P j) w) con m (φ * q) j 0 = a ++ (b ++ [B.r j]) := by
          rw [← h14, EndBlock.tgtC, hc]
          exact first_scale B hf (Nat.succ_le_of_lt hn') (hk 0 h0)
        refine ⟨(a ++ (b ++ [B.r j])) :: L, ⟨key (fun t => Nat.rec a (fun t _ => L.getD t []) t)
          fun t ht => ?_, fun t ht => ?_, ?_⟩, h12⟩
        · cases t with
          | zero => exact ⟨hquot (t := 0) h13, h13.2⟩
          | succ t =>
            have := h11 t (by omega)
            exact ⟨hquot (t := t + 1) this, this.2⟩
        · cases t with
          | zero => exact h16
          | succ t =>
            have h17 := hquot (t := t + 1) (h11 t (by omega))
            rw [EndBlock.tgtC, hc, htgt (t + 1) ht, ← h17]
            rfl
        · rw [EndBlock.conVal, hc, Bool.cond_true, h16, diff_scale B hn' (hk 0 h0), EndBlock.diff,
            show Nat.blt (B.conNum m) (m + B.E j) = false from
              Bool.eq_false_iff.2 fun h' => by have := Nat.blt_eq.to_iff.1 h'; omega,
                  Bool.cond_false]
          have e4 : (a ++ (b ++ [B.r j])).getD (B.conNum m - (m + B.E j)) 0 = B.r j := by
            have a1' : a.length = ν - (m + B.E j) := a1
            have b1' : b.length = B.conNum m - ν := b1
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              List.getElem?_append_right (by omega),
              show B.conNum m - (m + B.E j) - a.length - b.length = 0 by omega]
            rfl
          rw [e4, ← h9, List.getD_cons_zero, ← e3]
          have e5 : Int.sub (Int.mul (Int.ofNat (Nat.mul (Nat.mul B.den (B.nu j)) q)) (B.r j))
              (Int.mul (Int.ofNat (B.de j)) y) = (B.den * B.nu j * q : ℤ) * B.r j - B.de j * y := by
            change ((B.den * B.nu j * q : ℕ) : ℤ) * B.r j - (B.de j : ℤ) * y = _
            push_cast
            rfl
          rw [e5]
          have e6 : (φ : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
          push_cast
          rw [show (B.den * 2 ^ B.P * B.de j * (φ * q) : ℚ) = φ *
              (B.den * 2 ^ B.P * B.de j * q) by ring,
            mul_div_mul_left _ _ e6]

private theorem Size.val_congr {σ : Size} {n : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : ∀ i < σ.cnt n, f 0 i = g 0 i) :
    σ.val n f = σ.val n g := by
  cases σ with
  | bd => rfl
  | lim => exact h n (Nat.lt_succ_self n)

/-- The tests of the weights of the further rows, the first with the number `e`. -/
def leadsK (B : EndBlock) (τ : ℕ → Size) (pre : List ℤ → List ℤ) (ps : List ℕ) (z : List ℤ)
    (m n : ℕ) (Xs : List Further) : List Weight → ℕ → Bool :=
  List.rec (motive := fun _ => List Weight → ℕ → Bool) (fun _ _ => true)
    (fun X _ ih w e => and (Nat.ble ((B.size τ e).cnt ((B.size τ e).num B.s B.a m)) n)
      (and (zipK ps (pre X.1) fun c => logsUpK [(w.headD (0, []), c)] z B.T 0 fun K =>
        (B.size τ e).test B.s B.a m B.T ((B.size τ e).num B.s B.a m)
          ((B.size τ e).val ((B.size τ e).num B.s B.a m) fun t i => (K.getD t []).getD i 0)
          fun t i => (K.getD t []).getD i 0) (ih w.tail (Nat.succ e)))) Xs

private theorem leadsK_sound (hT : 0 < B.T) (hc : ConvK cv pre ps D n) :
    ∀ {Xs : List Further} {w : List Weight} {e₀ : ℕ}, furtherDeg Xs D = true →
      leadsK B τ pre ps (List.replicate n 0) m n Xs w e₀ = true → ∀ e < Xs.length,
        (B.size τ (e₀ + e)).test B.s B.a m B.T ((B.size τ (e₀ + e)).num B.s B.a m)
          ((B.size τ (e₀ + e)).val ((B.size τ (e₀ + e)).num B.s B.a m) fun t i =>
            (rowPart cv (Xs.getD e ([], [])) (w.getD e (0, [])) t).getD i 0)
          (fun t i => (rowPart cv (Xs.getD e ([], [])) (w.getD e (0, [])) t).getD i 0) = true
  | [], _, _, _, _, e, he => absurd he (Nat.not_lt_zero e)
  | X :: Xs, w, e₀, hD, h, e, he => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).to_iff.1 hD
    obtain ⟨h4, -⟩ := (Bool.and_eq_true _ _).to_iff.1 h4
    have h1 := Nat.le_of_ble_eq_true h1
    cases e with
    | succ e =>
      have := leadsK_sound hT hc h5 h3 e (Nat.lt_of_succ_lt_succ he)
      rw [show e₀ + 1 + e = e₀ + (e + 1) by omega] at this
      cases w <;> simpa using this
    | zero =>
      obtain ⟨c, h6, h7⟩ := zipK_eq ps (pre X.1)
      obtain ⟨K, h8, h9⟩ := logsUpK_eq [(w.headD (0, []), c)] n B.T 0
      rw [h6, h8] at h2
      have h10 : w.getD 0 (0, []) = w.headD (0, []) := by cases w <;> rfl
      have h11 : ∀ t < B.T, ∀ i < n, (K.getD t []).getD i 0 =
          (rowPart cv X (w.headD (0, [])) t).getD i 0 := by
        intro t ht i hi
        rw [(h9 t ht).2 i ((h9 t ht).1 ▸ hi), ← coeff_polL, rowPart, polL_shiftL, polL_mulL]
        change (Polynomial.X ^ (w.headD (0, [])).1 *
          (polL ((w.headD (0, [])).2.getD (0 + t) []) * polL c) + 0).coeff i = _
        rw [add_zero, zero_add, ← mul_assoc, ← mul_assoc]
        refine coeff_mul_congr (fun i hi => ?_) hi
        rw [coeff_polL, coeff_polL, h7 i (hc.len ▸ hi), hc.eq _ (Nat.le_of_ble_eq_true h4) i hi]
      rw [add_zero, h10, List.getD_cons_zero]
      have e3 : (B.size τ e₀).val ((B.size τ e₀).num B.s B.a m)
          (fun t i => (K.getD t []).getD i 0) = (B.size τ e₀).val ((B.size τ e₀).num B.s B.a m)
            fun t i => (rowPart cv X (w.headD (0, [])) t).getD i 0 :=
        Size.val_congr fun i hi => h11 0 hT i (hi.trans_le h1)
      rw [← e3]
      exact Size.test_congr h2 fun t ht i hi => h11 t ht i (hi.trans_le h1)

/-! ### The whole test of a block -/

/-- The number `n` of the computed coefficients is large enough for the function `j`. -/
def roomK (B : EndBlock) (P : ℕ → ℤ) (w : ℕ) (con : ℕ → Bool) (m n j : ℕ) : Bool :=
  and (Nat.blt 0 n) (and (Nat.ble (Size.num (.bd (P j) w) B.s B.a m) n)
    (or (not (con j && B.hasC m)) (Nat.blt (B.conNum m) n)))

/-- **The test of a block at an end**, without the functions. The numbers `ps₀` belong to the
variable, and `n` is the number of the coefficients that are computed. -/
def endHead (S : List Col) (B : EndBlock) (Xs : List Further) (τ : ℕ → Size) (m N n : ℕ)
    (pre : List ℤ → List ℤ) (ps₀ : List ℕ) : Bool :=
  and (and (Nat.blt 0 B.T) (and (Nat.blt 0 B.den) (and (allBelow (fun j => Nat.blt 0 (B.de j)) N)
    (Nat.ble N S.length)))) (and (rowsSorted Xs)
      (leadsK B τ pre ps₀ (List.replicate n 0) m n Xs B.w 0))

/-- **The test of a block at an end for the functions `a, …, a + k - 1`**, and of the first
coefficients of their stored polynomials. The numbers `m₁`, `y`, `g` are those of `lowTest`, and
`ps` are the numbers that belong to the variable, without a common factor. -/
def endPart (S : List Col) (L : LegData) (m₁ y : ℕ) (g : ℕ → ℕ) (B : EndBlock)
    (Xs : List Further) (P : ℕ → ℤ) (e : ℕ) (con : ℕ → Bool) (x : ℕ → ℤ) (m q n : ℕ)
    (pre : List ℤ → List ℤ) (ps : List ℕ) (a k : ℕ) : Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m' => bindN (Nat.pow 2 L.w) fun b =>
  and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m') b))
    (withPieces L.w L.σ 0 0 fun ps' low =>
      bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
      and (Nat.beq (Nat.land low lim) low) (withFun g (Nat.succ L.D) 0 fun Y =>
        withWideT ps' L.es.length L.U fun W => treeK [] lim W fun U =>
          skipK a (rowsOf Xs B.w) fun R =>
            colsK pre ps (List.replicate n 0) B.T (fun j K c =>
              and (roomK B P e con m n j) (funK B P e con x m q j K fun V =>
                lowColT b m' low L.D B.T Y U (fun _ t _ => V.getD t []) j c))
                    ((S.drop a).take k) a R))

/-- The tests `P` for the parts with the lengths `ks`, from the function `a` on. -/
def AllParts (P : ℕ → ℕ → Bool) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, k :: ks => P a k = true ∧ AllParts P (a + k) ks

/-- Every function belongs to one of the parts. -/
theorem AllParts.exists {P : ℕ → ℕ → Bool} : ∀ {ks : List ℕ} {a : ℕ}, AllParts P a ks → ∀ {j : ℕ},
    a ≤ j → j < a + ks.sum → ∃ a' k, a' ≤ j ∧ j < a' + k ∧ P a' k = true
  | [], a, _, j, h1, h2 => absurd h2 (not_lt.2 (by simpa using h1))
  | k :: ks, a, h, j, h1, h2 => by
    rcases lt_or_ge j (a + k) with h3 | h3
    · exact ⟨a, k, h1, h3, h.1⟩
    · exact h.2.exists h3 (by rw [List.sum_cons] at h2; omega)

private theorem slopesK_of {ms : List ℕ} {lim : ℕ} : ∀ {us : List ℕ} {c c' : List ℕ → Bool},
    slopesK ms lim us c = true → c' (us.map fun x => slopeL x ms x) = true →
      slopesK ms lim us c' = true
  | [], _, _, _, h => h
  | u :: us, c, c', h, h' => by
    replace h : and (Nat.beq (Nat.land u lim) u) (slopeK u ms u fun s =>
      slopesK ms lim us fun l => c (s :: l)) = true := h
    change and (Nat.beq (Nat.land u lim) u) (slopeK u ms u fun s =>
      slopesK ms lim us fun l => c' (s :: l)) = true
    rw [Bool.and_eq_true, slopeK_eq] at h ⊢
    exact ⟨h.1, slopesK_of h.2 h'⟩

private theorem logsK_of {ms : List ℕ} {lim : ℕ} : ∀ {L : List (List ℕ)}
    {c c' : List (List ℕ × List ℕ) → Bool}, logsK ms lim L c = true → c' (valsOf ms L) = true →
      logsK ms lim L c' = true
  | [], _, _, _, h => h
  | us :: L, c, c', h, h' => by
    replace h : slopesK ms lim us (fun ss => logsK ms lim L fun V => c ((us, ss) :: V)) = true := h
    exact slopesK_of h (logsK_of (slopesK_sound h).2 h')

/-- The tests of the tree do not depend on the condition `c` on its values. -/
theorem treeK_of {ms : List ℕ} {lim : ℕ} : ∀ {W : ITree (Fn (List (List ℕ)))}
    {c c' : ITree Vals → Bool}, treeK ms lim W c = true →
      c' (W.map (Fn.map (valsOf ms))) = true → treeK ms lim W c' = true
  | .leaf r, _, _, h, h' => logsK_of (L := r.u) h h'
  | .node m l r, c, c', h, h' => by
    replace h : treeK ms lim l (fun a => treeK ms lim r fun b => c (.node m a b)) = true := h
    change treeK ms lim l (fun a => treeK ms lim r fun b => c' (.node m a b)) = true
    exact treeK_of h (treeK_of (treeK_sound h).2 h')

private theorem allBelow_congr {f g : ℕ → Bool} : ∀ {n : ℕ}, (∀ b < n, f b = g b) →
    allBelow f n = allBelow g n
  | 0, _ => rfl
  | n + 1, h => by
    change and _ _ = and _ _
    exact congrArg₂ and (h n (Nat.lt_succ_self n))
      (allBelow_congr fun b hb => h b (Nat.lt_succ_of_lt hb))

/-- The test of a column depends only on the numbers for its function. -/
theorem lowCol_congr {b m' low D T : ℕ} {Y : List ℕ} {U : ITree Vals}
    {tgt tgt' : ℕ → ℕ → ℕ → List ℤ}
    {c : Col} (h : ∀ t < T, ∀ i, tgt j t i = tgt' j t i)
    (h1 : lowCol b m' low D T Y U tgt j c = true) : lowCol b m' low D T Y U tgt' j c = true := by
  rw [← h1]
  have e (E : List ℤ) (V : List (List ℕ × List ℕ)) (o : ℕ) : allBelow (fun t => allBelow (fun i =>
      lowComp b m' low (dropL i (logOf t V).1) E (tgt' j t i)) o) T = allBelow (fun t =>
        allBelow (fun i => lowComp b m' low (dropL i (logOf t V).1) E (tgt j t i)) o) T := by
    exact allBelow_congr fun t ht => by simp only [h t ht]
  unfold lowCol
  cases U.get j
  simp only [e]

private theorem lowCols_of {b m' low D T : ℕ} {Y : List ℕ} {U : ITree Vals}
    {tgt : ℕ → ℕ → ℕ → List ℤ} : ∀ {S : List Col} {j₀ : ℕ}, (∀ j < S.length, ∃ c, S[j]? = some c ∧
      lowCol b m' low D T Y U tgt (j₀ + j) c = true) → lowCols b m' low D T Y U tgt S j₀ = true
  | [], _, _ => rfl
  | c :: S, j₀, h => by
    obtain ⟨c', h1, h2⟩ := h 0 (Nat.succ_pos _)
    obtain rfl : c = c' := by simpa using h1
    refine (Bool.and_eq_true _ _).to_iff.2 ⟨h2, lowCols_of fun j hj => ?_⟩
    obtain ⟨c', h3, h4⟩ := h (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨c', by simpa using h3, ?_⟩
    rwa [show j₀ + 1 + j = j₀ + (j + 1) by omega]

/-- **The soundness of the test of a block** in parts. -/
theorem endParts_sound {S : List Col} {L : LegData} {m₁ y N M δ : ℕ} {g : ℕ → ℕ}
    {φ : ℕ} {ps₀ : List ℕ} {cv' : List ℤ → List ℤ} (hf : 0 < φ)
    (hs : ∀ l, ∀ i < n, (cv l).getD i 0 = φ * (cv' l).getD i 0) (hc : ConvK cv' pre ps D n)
    (hc₀ : ConvK cv pre ps₀ D n) (hp : pre [] = [] ∨ ∀ i, (pre []).getD i 0 = 0)
    (hD : furtherDeg Xs D = true) (hTL : B.T = L.es.length)
    (h : endHead S B Xs τ (M + δ) N n pre ps₀ = true) (hS : S ≠ [])
    (h' : ∀ j < S.length, ∃ a k, a ≤ j ∧ j < a + k ∧
      endPart S L m₁ y g B Xs P e con x (M + δ) q n pre ps a k = true) :
    B.test cv Xs (fun j => .bd (P j) e) τ N M δ (φ * q) = true ∧
      lowTest S L m₁ y g (fun j t _ => B.tgtC cv Xs (fun j => .bd (P j) e) con (M + δ)
          (φ * q) j t) =
        true ∧ ∀ j < N, B.conVal cv Xs (fun j => .bd (P j) e) con (M + δ) (φ * q) j =
          x j / (B.den * 2 ^ B.P * B.de j * q) := by
  unfold endHead at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  have hT := Nat.blt_eq.mp h1
  have hN := Nat.le_of_ble_eq_true h4
  set tgt : ℕ → ℕ → ℕ → List ℤ :=
    fun j t _ => B.tgtC cv Xs (fun j => .bd (P j) e) con (M + δ) (φ * q) j t with htgt
  have key {U : ITree Vals} {b m' low : ℕ} {Y : List ℕ} {a k : ℕ}
      (h : skipK a (rowsOf Xs B.w) (fun R => colsK pre ps (List.replicate n 0) B.T
        (fun j K c => and (roomK B P e con (M + δ) n j) (funK B P e con x (M + δ) q j K fun V =>
          lowCol b m' low L.D B.T Y U (fun _ t _ => V.getD t []) j c)) ((S.drop a).take k)
              a R) = true)
      (j : ℕ) (hj : j < S.length) (h1 : a ≤ j) (h2 : j < a + k) : ∃ c, S[j]? = some c ∧
      lowCol b m' low L.D L.es.length Y U tgt j c =
        true ∧ B.funTest cv Xs (fun j => .bd (P j) e) (M + δ) (φ * q) j = true ∧
          B.conVal cv Xs (fun j => .bd (P j) e) con (M + δ) (φ * q) j =
            x j / (B.den * 2 ^ B.P * B.de j * q) := by
    obtain ⟨R, k1, k2, k3⟩ := skipK_eq cv' a (rowsOk_rowsOf D B.w hD h5)
    rw [k1] at h
    obtain ⟨c, K, h11, h12, h13⟩ := colsK_sound hc hp k2 h (j - a) (by
      rw [List.length_take, List.length_drop]; omega)
    rw [Nat.add_sub_cancel' h1] at h12 h13
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1] at h11
    obtain ⟨h14, h15⟩ := (Bool.and_eq_true _ _).to_iff.1 h12
    obtain ⟨r1, r2⟩ := (Bool.and_eq_true _ _).to_iff.1 h14
    obtain ⟨r2, r3⟩ := (Bool.and_eq_true _ _).to_iff.1 r2
    have r1 := Nat.blt_eq.to_iff.1 r1
    have h13 : ∀ t < B.T, (K.getD t []).length = n ∧
        Starts (K.getD t []) (polL (comb cv' (fun X => X.get j) t Xs B.w)) := fun t ht => by
      rw [← total_rowsOf, ← k3 t j h1]; exact h13 t ht
    have h19 : B.T ≤ K.length := by
      by_contra h
      have h20 := (h13 K.length (not_le.1 h)).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl] at h20
      exact absurd h20 (Nat.ne_of_lt r1)
    obtain ⟨V, h16, h17⟩ := funK_sound hf hs hT h19 h13 h15 (Nat.le_of_ble_eq_true r2) fun hc => by
      rw [hc, Bool.not_true, Bool.false_or] at r3
      exact Nat.blt_eq.to_iff.1 r3
    refine ⟨c, h11, ?_, h16.test, h16.val⟩
    rw [← hTL]
    exact lowCol_congr (fun t ht _ => (h16.tgt t ht).symm) h17
  unfold endPart at h'
  simp only [withWideT_eq, lowColT_eq] at h'
  replace h' := fun j hj => (h' j hj).imp fun a h => h.imp fun k h => h.imp id fun h => h.imp id
    fun h => by
      rw [bindN_eq, bindN_eq, Bool.and_eq_true, Bool.and_eq_true, withPieces_eq, bindN_eq,
        Bool.and_eq_true, withFun_eq, withWide_eq] at h
      exact h
  have h11 : ∀ j < S.length, B.funTest cv Xs (fun j => .bd (P j) e) (M + δ) (φ * q) j = true ∧
      B.conVal cv Xs (fun j => .bd (P j) e) con (M + δ) (φ * q) j =
        x j / (B.den * 2 ^ B.P * B.de j * q) := fun j hj => by
    obtain ⟨a, k, h7, h8, h9, h10, h11⟩ := h' j hj
    exact (key (treeK_sound h11).2 j hj h7 h8).choose_spec.2.2
  refine ⟨?_, ?_, fun j hj => (h11 j (hj.trans_le hN)).2⟩
  · rw [EndBlock.test]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, allBelow_of fun j hj => (h11 j (hj.trans_le hN)).1⟩,
      allBelow_of fun e he => ?_⟩
    have := leadsK_sound hT hc₀ hD h6 e he
    rwa [zero_add] at this
  · unfold lowTest
    rw [bindN_eq, bindN_eq, Bool.and_eq_true, Bool.and_eq_true, withPieces_eq, bindN_eq,
      Bool.and_eq_true, withFun_eq, withWide_eq]
    obtain ⟨a, k, -, -, h8, h9, h10⟩ := h' 0 (List.length_pos_iff.2 hS)
    refine ⟨h8, h9, treeK_of h10 (lowCols_of fun j hj => ?_)⟩
    obtain ⟨a, k, h12, h13, -, -, h14⟩ := h' j hj
    obtain ⟨c, h15, h16, -⟩ := key (treeK_sound h14).2 j hj h12 h13
    rw [zero_add]
    exact ⟨c, h15, h16⟩

end

/-! ### The variable of the first and of the last leg -/

/-- The numbers `R ^ i * Q ^ (d - i)`. -/
def powsRQ (R Q d : ℕ) (i : ℕ) : ℕ := Nat.mul (Nat.pow R i) (Nat.pow Q (Nat.sub d i))

/-- The coefficients of a polynomial of degree at most `d`, the highest first. -/
def revD (d : ℕ) (l : List ℤ) : List ℤ := List.replicate (d + 1 - l.length) 0 ++ l.reverse

private theorem getD_pows (R Q d n : ℕ) {i : ℕ} (hi : i < n) :
    ((List.range' 0 n).map (powsRQ R Q d)).getD i 0 = R ^ i * Q ^ (d - i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hi]
  simp [powsRQ]

private theorem getD_cvFin (R Q d : ℕ) (l : List ℤ) (i : ℕ) :
    (cvFin 0 R Q l d).getD i 0 = l.getD i 0 * (R ^ i * Q ^ (d - i) : ℕ) := by
  rw [← coeff_polL]
  induction l generalizing d i with
  | nil => simp [cvFin]
  | cons c l ih =>
    change (polL (addL [c * ((Q ^ d : ℕ) : ℤ)]
      (mulL [((0 : ℕ) : ℤ), (R : ℤ)] (cvFin 0 R Q l (d - 1))))).coeff i = _
    rw [polL_addL, polL_mulL]
    have h1 : polL [((0 : ℕ) : ℤ), (R : ℤ)] = X * C (R : ℤ) := by simp
    have h2 : polL [c * ((Q ^ d : ℕ) : ℤ)] = C (c * (Q : ℤ) ^ d) := by simp
    rw [h1, h2, mul_assoc]
    cases i with
    | zero =>
      rw [coeff_add, coeff_X_mul_zero, coeff_C_zero]
      simp
    | succ i =>
      rw [coeff_add, coeff_X_mul, coeff_C_mul, ih, List.getD_cons_succ, coeff_C_succ,
        zero_add, Nat.sub_sub, Nat.add_comm 1 i]
      push_cast
      ring

private theorem convK_fin (R Q d n : ℕ) :
    ConvK (fun l => cvFin 0 R Q l d) id ((List.range' 0 n).map (powsRQ R Q d)) d n where
  len := by simp
  eq l _ i hi := by rw [getD_pows R Q d n hi, getD_cvFin, id]

/-- The coefficients up to the order `n`, times the numbers `ps`. -/
def cutK (n : ℕ) (ps : List ℕ) (l : List ℤ) : List ℤ :=
  (List.range n).map fun i => l.getD i 0 * ps.getD i 0

private theorem getD_cutK (n : ℕ) (ps : List ℕ) (l : List ℤ) {i : ℕ} (hi : i < n) :
    (cutK n ps l).getD i 0 = l.getD i 0 * ps.getD i 0 := by
  rw [cutK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem convK_cut (ps : List ℕ) (D n : ℕ) (h : ps.length = n) : ConvK (cutK n ps)
    id ps D n :=
  ⟨h, fun _ _ _ hi => getD_cutK n ps _ hi⟩

/-- The common factor of the numbers of the first leg. -/
theorem scale_fin (R Q d n : ℕ) (l : List ℤ) (i : ℕ) (hi : i < n) : (cvFin 0 R Q l d).getD i 0 =
    (Q ^ (d - min d (n - 1)) : ℕ) *
      (cutK n ((List.range' 0 n).map (powsRQ R Q (min d (n - 1)))) l).getD i 0 := by
  rw [getD_cutK _ _ _ hi, getD_pows _ _ _ _ hi, getD_cvFin]
  have h : Q ^ (d - i) = Q ^ (d - min d (n - 1)) * Q ^ (min d (n - 1) - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h]
  push_cast
  ring

private theorem getD_revD {d : ℕ} {l : List ℤ} (hl : l.length ≤ d + 1) (i : ℕ) :
    (revD d l).getD i 0 = if i ≤ d then l.getD (d - i) 0 else 0 := by
  rw [revD, List.getD_eq_getElem?_getD]
  by_cases h1 : i < d + 1 - l.length
  · rw [List.getElem?_append_left (by simpa using h1), List.getElem?_replicate, ite_eq_left h1,
      ite_eq_left (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl
  · rw [List.getElem?_append_right (by simpa using h1), List.length_replicate]
    by_cases h2 : i ≤ d
    · rw [List.getElem?_reverse (by omega), ite_eq_left h2, List.getD_eq_getElem?_getD,
        show l.length - 1 - (i - (d + 1 - l.length)) = d - i by omega]
    · rw [ite_eq_right h2, List.getElem?_eq_none (by simp; omega)]
      rfl

private theorem convK_far (R Q d n : ℕ) :
    ConvK (fun l => cvFar R Q l d) (revD d) ((List.range' 0 n).map (powsRQ R Q d)) d n where
  len := by simp
  eq l hl i hi := by
    rw [getD_pows R Q d n hi, ← coeff_polL, getD_revD hl]
    clear hi
    induction l generalizing d with
    | nil => simp [cvFar]
    | cons c l ih =>
      change (polL (addL (shiftL d [c * ((R ^ d : ℕ) : ℤ)])
        (smulL (Q : ℤ) (cvFar R Q l (d - 1))))).coeff i = _
      rw [polL_addL, polL_shiftL, polL_smulL, coeff_add, coeff_C_mul]
      have h1 : polL [c * ((R ^ d : ℕ) : ℤ)] = C (c * (R : ℤ) ^ d) := by simp
      rw [h1, coeff_X_pow_mul', coeff_C]
      cases d with
      | zero =>
        obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
        cases i <;> simp [cvFar]
      | succ d =>
        rw [Nat.add_sub_cancel, ih d (by simpa using hl)]
        rcases lt_trichotomy i (d + 1) with h2 | h2 | h2
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
            show d + 1 - i = (d - i) + 1 by omega, List.getD_cons_succ, pow_succ]
          push_cast
          ring
        · subst h2
          simp
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          simp

/-! ### The blocks of the first and of the last leg -/

/-- **The test of a block of the first leg**, whose centre is `0`, without the functions. -/
def finEndHead (B : Block) (S : List Col) (E : EndData) (Xs : List Further) (τ : ℕ → Size)
    (N M d n : ℕ) : Bool :=
  withFun (powsRQ B.L.R B.L.Q d) n 0 fun ps₀ =>
    endHead S (B.finEnd E.den E.w E.coef) Xs τ (M + 0) N n id ps₀

/-- **The test of a block of the first leg** for the functions `a, …, a + k - 1`. -/
def finEndPart (B : Block) (S : List Col) (m₁ : ℕ) (E : EndData) (Xs : List Further)
    (P : ℕ → ℤ) (e : ℕ) (con : ℕ → Bool) (x : ℕ → ℤ) (M d n a k : ℕ) : Bool :=
  bindN (Nat.min d (Nat.pred n)) fun d₀ => withFun (powsRQ B.L.R B.L.Q d₀) n 0 fun ps =>
  bindN (Nat.pow B.L.Q d₀) fun q => bindN (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) fun X =>
  endPart S B.L m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X k) (Nat.pow B.L.Q (Nat.sub B.L.D k)))
    (B.finEnd E.den E.w E.coef) Xs P e con x (M + 0) q n id ps a k

/-- **The test of a block of the last leg**, without the functions. -/
def farEndHead (B : Block) (S : List Col) (E : EndData) (Xs : List Further) (τ : ℕ → Size)
    (N M d n : ℕ) : Bool :=
  withFun (powsRQ B.L.R B.L.Q d) n 0 fun ps =>
    endHead S (B.farEnd E.den E.w E.coef) Xs τ (M + d) N n (revD d) ps

/-- **The test of a block of the last leg** for the functions `a, …, a + k - 1`. -/
def farEndPart (B : Block) (S : List Col) (m₁ : ℕ) (E : EndData) (Xs : List Further)
    (P : ℕ → ℤ) (e : ℕ) (con : ℕ → Bool) (x : ℕ → ℤ) (M d n a k : ℕ) : Bool :=
  withFun (powsRQ B.L.R B.L.Q d) n 0 fun ps => bindN (Nat.pow B.L.R d) fun q =>
  bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X =>
  endPart S B.L m₁ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k))
    (B.farEnd E.den E.w E.coef) Xs P e con x (M + d) q n (revD d) ps a k

variable {S : List Col} {m₁ m₂ N R Q M d : ℕ} {Xs : List Further} {τ : ℕ → Size}
  {P : ℕ → ℤ} {e : ℕ} {con : ℕ → Bool}

/-- All tests of a block of the first leg, the functions in parts of the lengths `ks`. -/
structure FinEndOk (B : Block) (S : List Col) (m₁ : ℕ) (E : EndData) (Xs : List Further)
    (P : ℕ → ℤ) (e : ℕ) (τ : ℕ → Size) (con : ℕ → Bool) (x : ℕ → ℤ) (N M d n : ℕ) (ks : List ℕ) :
    Prop where
  /-- the test without the functions -/
  head : finEndHead B S E Xs τ N M d n = true
  /-- the parts contain all functions -/
  len : Nat.ble S.length ks.sum = true
  /-- there is a function -/
  ne : S ≠ []
  /-- the tests of the parts -/
  parts : AllParts (finEndPart B S m₁ E Xs P e con x M d n) 0 ks

/-- All tests of a block of the last leg, the functions in parts of the lengths `ks`. -/
structure FarEndOk (B : Block) (S : List Col) (m₁ : ℕ) (E : EndData) (Xs : List Further)
    (P : ℕ → ℤ) (e : ℕ) (τ : ℕ → Size) (con : ℕ → Bool) (x : ℕ → ℤ) (N M d n : ℕ) (ks : List ℕ) :
    Prop where
  /-- the test without the functions -/
  head : farEndHead B S E Xs τ N M d n = true
  /-- the parts contain all functions -/
  len : Nat.ble S.length ks.sum = true
  /-- there is a function -/
  ne : S ≠ []
  /-- the tests of the parts -/
  parts : AllParts (farEndPart B S m₁ E Xs P e con x M d n) 0 ks

/-- **The soundness of the test of a block on the first leg**: the test of the end, the test of
the first coefficients of the stored row, and the constant terms. -/
theorem finEndTest_sound {B : Block} {E : EndData} {x : ℕ → ℤ} {ks : List ℕ} (hR : B.L.R = R)
    (hQ : B.L.Q = Q) (hQ0 : 0 < B.L.Q) (hD : furtherDeg Xs d = true)
    (h : FinEndOk B S m₁ E Xs P e τ con x N M d n ks) :
    (B.finEnd E.den E.w E.coef).test (fun l => cvFin 0 R Q l d) Xs (fun j => .bd (P j) e) τ N M 0
        (Q ^ d) = true ∧
      B.finFirst S m₁ ((B.finEnd E.den E.w E.coef).tgtC (fun l => cvFin 0 R Q l d) Xs
        (fun j => .bd (P j) e) con (M + 0) (Q ^ d)) = true ∧
      ∀ j < N, (B.finEnd E.den E.w E.coef).conVal (fun l => cvFin 0 R Q l d) Xs
        (fun j => .bd (P j) e) con (M + 0) (Q ^ d) j =
          x j / (E.den * 2 ^ B.P * Q ^ B.L.D * Q ^ min d (n - 1)) := by
  subst hR hQ
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [finEndHead, withFun_eq] at h1
  have h4 := endParts_sound (Nat.pow_pos hQ0) (scale_fin B.L.R B.L.Q d n)
    (convK_cut _ d n (by simp)) (convK_fin B.L.R B.L.Q d n) (.inl rfl) hD rfl h1 h3 fun j hj => by
      obtain ⟨a, k, h5, h6, h7⟩ := h4.exists (Nat.zero_le j)
        (by rw [zero_add]; exact hj.trans_le (Nat.le_of_ble_eq_true h2))
      rw [finEndPart, bindN_eq, withFun_eq, bindN_eq, bindN_eq] at h7
      exact ⟨a, k, h5, h6, h7⟩
  rw [show B.L.Q ^ (d - min d (n - 1)) * Nat.pow B.L.Q (Nat.min d (Nat.pred n)) = B.L.Q ^ d by
    change B.L.Q ^ _ * B.L.Q ^ (min d (n - 1)) = _
    rw [← pow_add, Nat.sub_add_cancel (min_le_left _ _)]] at h4
  obtain ⟨h1, h2, h3⟩ := h4
  refine ⟨h1, ?_, fun j hj => ?_⟩
  · rw [Block.finFirst, bindN_eq]
    exact h2
  · refine (h3 j hj).trans ?_
    simp [Block.finEnd]

/-- **The soundness of the test of a block on the last leg**: the test of the end, the test of
the first coefficients of the stored row, and the constant terms. -/
theorem farEndTest_sound {B : Block} {E : EndData} {x : ℕ → ℤ} {ks : List ℕ} (hR : B.L.R = R)
    (hQ : B.L.Q = Q) (hD : furtherDeg Xs d = true)
    (h : FarEndOk B S m₁ E Xs P e τ con x N M d n ks) :
    (B.farEnd E.den E.w E.coef).test (fun l => cvFar R Q l d) Xs (fun j => .bd (P j) e) τ N M d
        (R ^ d) = true ∧
      B.farFirst S m₁ ((B.farEnd E.den E.w E.coef).tgtC (fun l => cvFar R Q l d) Xs
        (fun j => .bd (P j) e) con (M + d) (R ^ d)) = true ∧
      ∀ j < N, (B.farEnd E.den E.w E.coef).conVal (fun l => cvFar R Q l d) Xs
        (fun j => .bd (P j) e) con (M + d) (R ^ d) j =
          x j / (E.den * 2 ^ B.P * Q ^ (B.L.D + (B.L.U.get j).a) * R ^ d) := by
  subst hR hQ
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [farEndHead, withFun_eq] at h1
  obtain ⟨h1, h2, h3⟩ := endParts_sound (φ := 1) one_pos (fun _ _ _ => by simp)
    (convK_far B.L.R B.L.Q d n) (convK_far B.L.R B.L.Q d n)
    (.inr fun i => by rw [getD_revD (Nat.zero_le _)]; simp) hD rfl h1 h3 fun j hj => by
      obtain ⟨a, k, h5, h6, h7⟩ := h4.exists (Nat.zero_le j)
        (by rw [zero_add]; exact hj.trans_le (Nat.le_of_ble_eq_true h2))
      rw [farEndPart, withFun_eq, bindN_eq, bindN_eq] at h7
      exact ⟨a, k, h5, h6, h7⟩
  rw [one_mul] at h1 h2
  simp only [one_mul] at h3
  refine ⟨h1, ?_, fun j hj => ?_⟩
  · rw [Block.farFirst, bindN_eq]
    exact h2
  · refine (h3 j hj).trans ?_
    simp [Block.farEnd]

/-- **The conditions of the first end** from the tests of its blocks. -/
theorem finCon_of {Bs : List (Block × EndData)}
    (ok : ∀ B ∈ Bs, B.1.FinOk S (fun _ : Fin N => 0) ∧ B.1.L.C = 0 ∧ B.1.L.R = R ∧ B.1.L.Q = Q)
    (hQ : 0 < Q) (hS : sumTest S m₁ m₂ = true) (deg : furtherDeg Xs d = true)
    (cons : ∀ B ∈ Bs, (B.1.finEnd B.2.den B.2.w B.2.coef).conTest (fun j => .bd (P j) e) con
        (M + 0) N = true)
    (h : ∀ B ∈ Bs, ∃ x n ks, FinEndOk B.1 S m₁ B.2 Xs P e τ con x N M d n ks) :
    FinCon Bs S N 0 R Q M d Xs (fun j => .bd (P j) e) τ con where
  ok := ok
  deg := deg
  cons := cons
  test B hB := by
    obtain ⟨-, -, h3, h4⟩ := ok B hB
    obtain ⟨x, n, ks, h5⟩ := h B hB
    exact (finEndTest_sound h3 h4 (h4 ▸ hQ) deg h5).1
  first := ⟨m₁, m₂, hS, fun B hB => by
    obtain ⟨-, -, h3, h4⟩ := ok B hB
    obtain ⟨x, n, ks, h5⟩ := h B hB
    exact (finEndTest_sound h3 h4 (h4 ▸ hQ) deg h5).2.1⟩

/-- **The conditions of the last end** from the tests of its blocks. -/
theorem farCon_of {Bs : List ((Block × ℕ) × EndData)}
    (ok : ∀ B ∈ Bs, B.1.1.FarOk S (fun _ : Fin N => 0) ∧ B.1.1.L.R = R ∧ B.1.1.L.Q = Q)
    (hS : sumTest S m₁ m₂ = true) (deg : furtherDeg Xs d = true)
    (cons : ∀ B ∈ Bs, (B.1.1.farEnd B.2.den B.2.w B.2.coef).conTest (fun j => .bd (P j) e) con
        (M + d) N = true)
    (h : ∀ B ∈ Bs, ∃ x n ks, FarEndOk B.1.1 S m₁ B.2 Xs P e τ con x N M d n ks) :
    FarCon Bs S N R Q M d Xs (fun j => .bd (P j) e) τ con where
  ok := ok
  deg := deg
  cons := cons
  test B hB := by
    obtain ⟨-, h3, h4⟩ := ok B hB
    obtain ⟨x, n, ks, h5⟩ := h B hB
    exact (farEndTest_sound h3 h4 deg h5).1
  first := ⟨m₁, m₂, hS, fun B hB => by
    obtain ⟨-, h3, h4⟩ := ok B hB
    obtain ⟨x, n, ks, h5⟩ := h B hB
    exact (farEndTest_sound h3 h4 deg h5).2.1⟩

end

end QED.FourLoop.GroupV.Rows
