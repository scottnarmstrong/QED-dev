/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplayBox
public import QED.Algebra.RatCert.Lanes
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Replay of linear relations on packed values: soundness

An accepted relation holds as an identity of polynomials in each lane of each group.
-/

@[expose] public section

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 co ev px py)

namespace QED.Algebra.RatCert

/-- The polynomial with the coefficients `a i j` in a box. -/
noncomputable def ofDigits (a : ℕ → ℕ → ℤ) (s t : ℕ) : Pol2 :=
  ∑ j ∈ range t, monomial j (∑ i ∈ range s, monomial i (a i j))

/-- The coefficients of `ofDigits`. -/
theorem co_ofDigits (a : ℕ → ℕ → ℤ) (s t i j : ℕ) :
    co (ofDigits a s t) i j = if i < s ∧ j < t then a i j else 0 := by
  rw [co, ofDigits, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hj : j < t
  · rw [sum_eq_single_of_mem j (mem_range.2 hj) fun b _ hb => by simp [hb]]
    simp only [ite_true, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range, hj, and_true]
  · rw [sum_eq_zero fun b hb => ?_]
    · simp [hj]
    · have : b ≠ j := fun h => hj (h ▸ mem_range.1 hb)
      simp [this]

/-- The bounds of `ofDigits`. -/
theorem Bd.ofDigits {a : ℕ → ℕ → ℤ} {B s t : ℕ} (h : ∀ i < s, ∀ j < t, |a i j| ≤ B) :
    Bd (ofDigits a s t) B s t := by
  refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩ <;> rw [co_ofDigits]
  · split_ifs with h1
    · exact h i h1.1 j h1.2
    · simp
  · simp [not_lt.2 hi]
  · simp [not_lt.2 hj]

/-- The value of `ofDigits` as a double sum. -/
theorem ev_ofDigits {K : Type*} [CommRing K] (x y : K) (a : ℕ → ℕ → ℤ) (s t : ℕ) :
    ev x y (ofDigits a s t) = ∑ j ∈ range t, ∑ i ∈ range s, (a i j : K) * x ^ i * y ^ j := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i < s, ∀ j < t, |a i j| ≤ B := by
    refine ⟨∑ i ∈ range s, ∑ j ∈ range t, (a i j).natAbs, fun i hi j hj => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (f := fun j => (a i j).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hj)).trans (single_le_sum (f := fun i => ∑ j ∈ range t, (a i j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_range.2 hi))
  rw [ev_eq_sum x y (Bd.ofDigits hB)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [co_ofDigits, ite_eq_left ⟨mem_range.1 hi, mem_range.1 hj⟩]

namespace Replay

/-- The polynomial in the lane `t` of the number `v` with `h` lanes. -/
noncomputable def lane (P : PackParams) (h v t : ℕ) : Pol2 :=
  if t < h then ofDigits (fun i j => (digit P (v + biasNumber { P with ts := h }) i j t : ℤ) - 2 ^
      P.ht) P.zm P.em
  else 0

/-- A number that passes the test is the sum of its lanes, and each lane is a small polynomial. -/
theorem smallNumber_sound {P : PackParams} (hP : ParamsFit P) {h v : ℕ} (hs : smallNumber P h v =
    true) :
    (v : ℤ) = ∑ t ∈ range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (lane P h v t) *
        2 ^ (P.w * P.nz * P.nh * t) ∧ ∀ t, Bd (lane P h v t) (2 ^ P.ht) P.zm P.em := by
  rw [smallNumber, lazyAnd_eq, Bool.and_eq_true] at hs
  obtain ⟨h1, h2⟩ := hs
  have h1 := Nat.le_of_ble_eq_true h1
  obtain ⟨e1, e2⟩ := cutLanes_mask hP h1
  rw [e1, e2] at h2
  set Q : PackParams := { P with ts := h } with hQ
  have hQ' : ParamsFit Q := hP
  obtain ⟨h3, h4⟩ := boxSpec Q hQ' (v + biasNumber Q) h2
  have h5 := boxBias Q hQ'
  constructor
  · have h6 : (v : ℤ) = ((v + biasNumber Q : ℕ) : ℤ) - (biasNumber Q : ℕ) := by push_cast; ring
    rw [h6]
    nth_rewrite 1 [h4]
    nth_rewrite 2 [h5]
    push_cast
    rw [← sum_sub_distrib]
    have h7 : ∑ t ∈ range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (lane P h v t) *
        2 ^ (P.w * P.nz * P.nh * t) = ∑ t ∈ range h, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))
            (lane P h v t) *
        2 ^ (P.w * P.nz * P.nh * t) := by
      refine (sum_subset (range_subset_range.2 h1) fun t _ ht => ?_).symm
      rw [lane, ite_eq_right (fun h => ht (mem_range.2 h)), map_zero, zero_mul]
    rw [h7]
    refine sum_congr rfl fun t ht => ?_
    rw [lane, ite_eq_left (mem_range.1 ht), ev_ofDigits, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have h8 : (2 : ℤ) ^ (P.w * (i + P.nz * (j + P.nh * t))) =
        ((2 : ℤ) ^ P.w) ^ i * (2 ^ (P.w * P.nz)) ^ j * 2 ^ (P.w * P.nz * P.nh * t) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    change (digit P (v + biasNumber Q) i j t : ℤ) * 2 ^ (P.w * (i + P.nz * (j + P.nh * t))) -
      2 ^ P.ht * 2 ^ (P.w * (i + P.nz * (j + P.nh * t))) = _
    rw [h8, Int.cast_id]
    ring
  · intro t
    rw [lane]
    split_ifs with ht
    · refine Bd.ofDigits fun i hi j hj => ?_
      have h6 : digit P (v + biasNumber Q) i j t < 2 ^ (P.ht + 1) := h3 t ht j hj i hi
      rw [pow_succ] at h6
      rw [abs_le]
      push_cast
      have h7 : (digit P (v + biasNumber Q) i j t : ℤ) < 2 ^ P.ht * 2 := by exact_mod_cast h6
      constructor <;> [skip; skip] <;> linarith [Int.natCast_nonneg (digit P (v + biasNumber Q) i j
          t)]
    · exact (Bd.zero _ _ _).mono (Nat.zero_le _) le_rfl le_rfl

/-! ### Labels -/

/-- The entry of the group `g`: the first one in the list. -/
def groupValue : GroupValues → ℕ → Option (ℕ × Bool × ℕ)
  | .z, _ => none
  | .c g' h s v l, g => if g' = g then some (h, s, v) else groupValue l g

/-- The value of a label in the group `g`, as an integer. -/
def labelNumber (L : Label) (g : ℕ) : ℤ :=
  match groupValue L.vs g with
  | none => 0
  | some (_, s, v) => if s then v else -v

/-- The value of a label in the lane `t` of the group `g`, as a polynomial. -/
noncomputable def labelPoly (P : PackParams) (L : Label) (g t : ℕ) : Pol2 :=
  match groupValue L.vs g with
  | none => 0
  | some (h, s, v) => ((if s then 1 else -1 : ℤ) : Pol2) * lane P h v t

/-- `withGroupValue` in terms of `groupValue`. -/
theorem withGroupValue_eq (L : Label) (g : ℕ) (b : Bool) (f : ℕ → ℕ) (r : ℕ) : withGroupValue L g b
    f r =
    match groupValue L.vs g with
    | none => r
    | some (_, s, v) => if s = b then f v else r := by
  obtain ⟨id, key, vs⟩ := L
  induction vs with
  | z => rfl
  | c g' h s v l ih =>
    have h1 : withGroupValue ⟨id, key, .c g' h s v l⟩ g b f r =
        Bool.rec (withGroupValue ⟨id, key, l⟩ g b f r) (Bool.rec r (f v) (sameSign s b)) (Nat.beq g'
            g) := rfl
    rw [h1]
    by_cases hg : g' = g
    · subst hg
      rw [Nat.beq_refl]
      simp only [groupValue, ite_true]
      cases s <;> cases b <;> rfl
    · have h2 : Nat.beq g' g = false := by
        rw [← Bool.not_eq_true]; exact fun h => hg (Nat.eq_of_beq_eq_true h)
      rw [h2]
      simp only [groupValue, hg, ite_false]
      exact ih

/-- The value of a group in a list of small values is small. -/
theorem smallValues_lookup {P : ℕ → PackParams} {vs : GroupValues} (h : smallValues P vs = true)
    {g h' v : ℕ} {s : Bool}
    (hl : groupValue vs g = some (h', s, v)) : smallNumber (P g) h' v = true := by
  induction vs with
  | z => simp [groupValue] at hl
  | c g' k s' v' l ih =>
    have h1 : lazyAnd (smallNumber (P g') k v') (smallValues P l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rw [groupValue] at hl
    split_ifs at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      rename_i hg
      exact hg ▸ h1.1
    · exact ih h1.2 hl

/-- The number of a small label is the sum of its lanes, and each lane is a small polynomial. -/
theorem labelNumber_sound {P : ℕ → PackParams} {L : Label} (h : smallLabel P L = true) {g : ℕ}
    {R : PackParams} (hR : P g = R) (hP : ParamsFit R) :
    labelNumber L g = ∑ t ∈ range R.ts, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (labelPoly R L g t) *
      2 ^ (R.w * R.nz * R.nh * t) ∧ ∀ t, Bd (labelPoly R L g t) (2 ^ R.ht) R.zm R.em := by
  subst hR
  unfold labelNumber labelPoly
  rcases h1 : groupValue L.vs g with _ | ⟨k, s, v⟩
  · exact ⟨by simp, fun t => (Bd.zero _ _ _).mono (Nat.zero_le _) le_rfl le_rfl⟩
  · obtain ⟨h2, h3⟩ := smallNumber_sound hP (smallValues_lookup (vs := L.vs) h h1)
    constructor
    · dsimp only
      simp only [map_mul, map_intCast, Int.cast_id]
      rw [sum_congr rfl fun t _ => mul_assoc _ _ _, ← mul_sum, ← h2]
      cases s <;> simp
    · intro t
      have := Fac.intCast (if s then 1 else -1) (h3 t)
      refine this.mono ?_ (by omega) (by omega)
      cases s <;> simp

/-- A bit of `valueGroups` says whether the group has a value. -/
theorem valueGroups_testBit (vs : GroupValues) (g : ℕ) : (valueGroups vs).testBit g = (groupValue vs
    g).isSome := by
  induction vs with
  | z => simp [valueGroups, groupValue]
  | c g' h s v l ih =>
    have h1 : valueGroups (.c g' h s v l) = 2 ^ g' ||| valueGroups l := rfl
    rw [h1, Nat.testBit_or, Nat.testBit_two_pow, ih, groupValue]
    by_cases hg : g' = g <;> simp [hg]

/-! ### Terms -/

/-- The terms of a list; a label alone has the coefficient `1`. -/
def ShortTerms.list : ShortTerms → List (ShortPoly × Label)
  | .z => []
  | .o L l => (.c 1 0 0 .z, L) :: l.list
  | .c k L l => (k, L) :: l.list

/-- The coefficient as a polynomial. -/
noncomputable def ShortPoly.pol : ShortPoly → Pol2
  | .z => 0
  | .c r i j l => (r : Pol2) * (px ^ i * py ^ j) + l.pol

/-- A polynomial with natural coefficients as a factor: its norm and its degrees. -/
theorem ShortPoly.fac {x y : ℕ} : ∀ {k : ShortPoly}, degreesLe k x y = true →
    Fac k.pol (shortPolyNorm k) x y
  | .z, _ => Fac.zero x y
  | .c r i j l, h => by
    have h1 : lazyAnd (lazyAnd (Nat.ble i x) (Nat.ble j y)) (degreesLe l x y) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h1
    have h2 : Fac (r : Pol2) r 0 0 := by simpa using Fac.intCast (r : ℤ)
    exact ((h2.mul ((Fac.px.pow i).mul (Fac.py.pow j))).mono (q' := r) (by simp) (by simpa using
        h1.1.1)
      (by simpa using h1.1.2)).add (ShortPoly.fac h1.2)

/-- The value of a polynomial with natural coefficients at the powers of two of a group. -/
theorem ShortPoly.ev (P : PackParams) : ∀ k : ShortPoly,
    RowCert.ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) k.pol = (shortPolyNumber P k : ℕ)
  | .z => by simp [ShortPoly.pol, shortPolyNumber]
  | .c r i j l => by
    have h : shortPolyNumber P (.c r i j l) = r <<< (P.w * (i + P.nz * j)) + shortPolyNumber P l :=
        rfl
    rw [h, Nat.shiftLeft_eq, ShortPoly.pol, map_add, ShortPoly.ev P l]
    simp only [map_mul, map_pow, map_natCast, RowCert.ev_px, RowCert.ev_py]
    push_cast
    ring

/-- `termSum` as the sum of a list. -/
theorem termSum_eq (P : PackParams) (g : ℕ) (b : Bool) : ∀ l : ShortTerms, (termSum P l g b : ℤ) =
    (l.list.map fun u => (shortPolyNumber P u.1 : ℤ) * match groupValue u.2.vs g with
      | none => 0
      | some (_, s, v) => if s = b then (v : ℤ) else 0).sum
  | .z => rfl
  | .o L l => by
    have h : termSum P (.o L l) g b = withGroupValue L g b (fun v => v + termSum P l g b)
        (termSum P l g b) := rfl
    have h1 : shortPolyNumber P (.c 1 0 0 .z) = 1 := by
      change 1 <<< (P.w * (0 + P.nz * 0)) + 0 = 1
      simp
    rw [h, withGroupValue_eq, ShortTerms.list, List.map_cons, List.sum_cons, ← termSum_eq P g b l,
        h1]
    dsimp only
    rcases groupValue L.vs g with _ | ⟨k, s, v⟩
    · simp
    · dsimp only
      split_ifs <;> simp
  | .c k L l => by
    have h : termSum P (.c k L l) g b = withGroupValue L g b (fun v => shortPolyNumber P k * v +
        termSum P l g b) (termSum P l g b) := rfl
    rw [h, withGroupValue_eq, ShortTerms.list, List.map_cons, List.sum_cons, ← termSum_eq P g b l]
    dsimp only
    rcases groupValue L.vs g with _ | ⟨k, s, v⟩
    · simp
    · dsimp only
      split_ifs <;> simp

/-- The sum of differences is the difference of the sums. -/
theorem sum_map_sub {A : Type*} (f g : A → ℤ) (l : List A) :
    (l.map f).sum - (l.map g).sum = (l.map fun u => f u - g u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- The terms with positive values minus those with negative values. -/
theorem termSum_sub (P : PackParams) (g : ℕ) (l : ShortTerms) : (termSum P l g true : ℤ) - termSum P
    l g false =
    (l.list.map fun u => (shortPolyNumber P u.1 : ℤ) * labelNumber u.2 g).sum := by
  rw [termSum_eq, termSum_eq, sum_map_sub]
  refine congrArg _ (List.map_congr_left fun u _ => ?_)
  unfold labelNumber
  rcases groupValue u.2.vs g with _ | ⟨k, s, v⟩
  · simp
  · cases s <;> simp

/-- What the test says for one term. -/
theorem termsAdmissible_mem {dz de : ℕ} (h0 : degreesLe (.c 1 0 0 .z) dz de = true) {P : ℕ →
    PackParams} : ∀ {l : ShortTerms},
    termsAdmissible dz de P l = true → ∀ u ∈ l.list, smallLabel P u.2 = true ∧ degreesLe u.1 dz de =
        true
  | .z, _, u, hu => by simp [ShortTerms.list] at hu
  | .o L l, h, u, hu => by
    have h1 : lazyAnd (smallLabel P L) (termsAdmissible dz de P l) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [⟨h1.1, h0⟩, termsAdmissible_mem h0 h1.2 u hu]
  | .c k L l, h, u, hu => by
    have h1 : lazyAnd (degreesLe k dz de) (lazyAnd (smallLabel P L) (termsAdmissible dz de P l)) =
        true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [⟨h1.2.1, h1.1⟩, termsAdmissible_mem h0 h1.2.2 u hu]

/-- `termNorm` as the sum of a list. -/
theorem termNorm_eq : ∀ l : ShortTerms, termNorm l = (l.list.map fun u => shortPolyNorm u.1).sum
  | .z => rfl
  | .o L l => by
    have h : termNorm (.o L l) = termNorm l + 1 := rfl
    rw [h, ShortTerms.list, List.map_cons, List.sum_cons, ← termNorm_eq l, Nat.add_comm]
    rfl
  | .c k L l => by
    have h : termNorm (.c k L l) = shortPolyNorm k + termNorm l := rfl
    rw [h, ShortTerms.list, List.map_cons, List.sum_cons, ← termNorm_eq l]

/-- A label has no value in a group that is not in `termGroups`. -/
theorem termGroups_mem {g : ℕ} : ∀ {l : ShortTerms}, (termGroups l).testBit g = false →
    ∀ u ∈ l.list, groupValue u.2.vs g = none
  | .z, _, u, hu => by simp [ShortTerms.list] at hu
  | .o L l, h, u, hu => by
    have h1 : (valueGroups L.vs ||| termGroups l).testBit g = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff, valueGroups_testBit] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [by simpa using h1.1, termGroups_mem h1.2 u hu]
  | .c k L l, h, u, hu => by
    have h1 : (valueGroups L.vs ||| termGroups l).testBit g = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff, valueGroups_testBit] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [by simpa using h1.1, termGroups_mem h1.2 u hu]

/-- A listed group is tested. -/
theorem holdsInGroups_mem {dz de : ℕ} {P : ℕ → PackParams} {N : ℕ} {p n : ShortTerms} {g : ℕ} :
    ∀ {l : GroupList}, holdsInGroups dz de P N p n l = true →
    (listedGroups l).testBit g = true → paramsAdmissible dz de (P g) = true ∧ N ≤ (P g).nr ∧
        relationSide (P g) p n g = relationSide (P g) n p g
  | .z, _, h => by simp [listedGroups] at h
  | .c g' l, h, hg => by
    have h1 : lazyAnd (lazyAnd (paramsAdmissible dz de (P g')) (lazyAnd (Nat.ble N (P g').nr)
      (Nat.beq (relationSide (P g') p n g') (relationSide (P g') n p g')))) (holdsInGroups dz de P N
          p n l) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    have h2 : (2 ^ g' ||| listedGroups l).testBit g = true := hg
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · obtain rfl : g' = g := by simpa using h2
      exact ⟨h1.1.1, Nat.le_of_ble_eq_true h1.1.2.1, Nat.eq_of_beq_eq_true h1.1.2.2⟩
    · exact holdsInGroups_mem h1.2 h2

/-- The terms of a relation with their signs. -/
def Relation.list (r : Relation) : List (ℤ × ShortPoly × Label) :=
  (r.p.list.map fun u => (1, u)) ++ r.n.list.map fun u => (-1, u)

/-- **An accepted relation holds in each lane of each group**, as an identity of polynomials. -/
theorem checkRelation_sound {dz de : ℕ} {P : ℕ → PackParams} {r : Relation} (h : checkRelation dz de
    P r = true) (g : ℕ) {t : ℕ} (ht : t < (P g).ts) :
    (r.list.map fun u => ((u.1 : ℤ) : Pol2) * u.2.1.pol * labelPoly (P g) u.2.2 g t).sum = 0 := by
  have h1 : lazyAnd (termsAdmissible dz de P r.p) (lazyAnd (termsAdmissible dz de P r.n)
      (lazyAnd (Nat.beq ((termGroups r.p ||| termGroups r.n) ||| listedGroups r.g)
    (listedGroups r.g)) (holdsInGroups dz de P (termNorm r.p + termNorm r.n) r.p r.n r.g))) =
        true := h
  simp only [lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨h2, h3, h4, h5⟩ := h1
  have h4 := Nat.eq_of_beq_eq_true h4
  have h0 : degreesLe (.c 1 0 0 .z) dz de = true := by
    have h : degreesLe (.c 1 0 0 .z) dz de = lazyAnd (lazyAnd (Nat.ble 0 dz) (Nat.ble 0 de)) true :=
        rfl
    simp [h, lazyAnd_eq]
  have hL (u) (hu : u ∈ r.list) : (smallLabel P u.2.2 = true ∧ degreesLe u.2.1 dz de = true) ∧
      u.1.natAbs = 1 := by
    rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exacts [⟨termsAdmissible_mem h0 h2 x hx, rfl⟩, ⟨termsAdmissible_mem h0 h3 x hx, rfl⟩]
  by_cases hg : (listedGroups r.g).testBit g = true
  swap
  · -- a group without values
    have h6 : (termGroups r.p).testBit g = false ∧ (termGroups r.n).testBit g = false := by
      have h7 := congrArg (fun a => a.testBit g) h4
      simp only [Nat.testBit_or, Bool.not_eq_true] at h7 hg
      rw [hg] at h7
      simpa using h7
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h7 : groupValue u.2.2.vs g = none := by
      rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      exacts [termGroups_mem h6.1 y hy, termGroups_mem h6.2 y hy]
    simp [labelPoly, h7]
  obtain ⟨hP, h1, h6⟩ := holdsInGroups_mem h5 hg
  have hV (u) (hu : u ∈ r.list) := labelNumber_sound (hL u hu).1.1 (g := g) rfl
      (paramsFit_of_admissible hP)
  generalize P g = P at *
  simp only [paramsAdmissible, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hP
  obtain ⟨p1, twoPow, p3, p4, p5⟩ := hP
  have h7 : (r.list.map fun u => u.1 * (shortPolyNumber P u.2.1 : ℤ) * labelNumber u.2.2 g).sum =
      0 := by
    have h8 : (r.list.map fun u => u.1 * (shortPolyNumber P u.2.1 : ℤ) * labelNumber u.2.2 g).sum =
        (r.p.list.map fun u => (shortPolyNumber P u.1 : ℤ) * labelNumber u.2 g).sum -
          (r.n.list.map fun u => (shortPolyNumber P u.1 : ℤ) * labelNumber u.2 g).sum := by
      have h9 := sum_map_sub (fun _ => 0) (fun u : ShortPoly × Label => (shortPolyNumber P u.1 : ℤ)
          * labelNumber u.2 g) r.n.list
      rw [Relation.list, List.map_append, List.sum_append, List.map_map, List.map_map,
          sub_eq_add_neg]
      congr 1
      · exact congrArg _ (List.map_congr_left fun u _ => by simp)
      · simp only [List.map_const', List.sum_replicate, smul_zero, zero_sub] at h9
        rw [h9]
        exact congrArg _ (List.map_congr_left fun u _ => by simp)
    rw [h8, ← termSum_sub, ← termSum_sub]
    have h9 : ((termSum P r.p g true + termSum P r.n g false : ℕ) : ℤ) =
        (termSum P r.n g true + termSum P r.p g false : ℕ) := congrArg _ h6
    push_cast at h9
    linarith
  have key := lanes_eq_zero (τ := Fin r.list.length) univ
    (c := fun l => ((r.list[l.1].1 : ℤ) : Pol2) * r.list[l.1].2.1.pol) (q := fun l =>
        shortPolyNorm r.list[l.1].2.1)
    (N := fun l t => labelPoly P r.list[l.1].2.2 g t) (H := 2 ^ P.ht) (w := P.w) (nz := P.nz) (nh :=
        P.nh)
    (zm := P.zm) (em := P.em) (ts := P.ts) (b := 2 ^ (P.w * P.nz * P.nh * P.ts)) (k := 0)
    (fun l _ => ?_) (fun l _ => (hV _ (List.getElem_mem _)).2) ?_ p3 p4 le_rfl ?_ t ht
  · rw [← key, ← Fin.sum_univ_fun_getElem r.list fun u => ((u.1 : ℤ) : Pol2) * u.2.1.pol * labelPoly
      P u.2.2 g t]
  · have h8 := (Fac.intCast r.list[l.1].1).mul (ShortPoly.fac (hL _ (List.getElem_mem l.2)).1.2)
    have h9 : r.list[l.1].1.natAbs = 1 := (hL _ (List.getElem_mem _)).2
    rw [h9, one_mul, zero_add, zero_add] at h8
    exact h8
  · have h8 : ∑ l : Fin r.list.length, shortPolyNorm r.list[l.1].2.1 = termNorm r.p +
      termNorm r.n := by
      rw [Fin.sum_univ_fun_getElem r.list fun u => shortPolyNorm u.2.1, termNorm_eq, termNorm_eq,
          Relation.list, List.map_append,
        List.sum_append, List.map_map, List.map_map]
      rfl
    rw [h8]
    have h9 : (termNorm r.p + termNorm r.n) * 2 ^ P.ht < 2 ^ (P.w - 1) :=
      (Nat.mul_le_mul_right _ h1).trans_lt twoPow
    have h10 : 2 ^ P.w = 2 ^ (P.w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega
  · rw [mul_zero, ← h7, ← Fin.sum_univ_fun_getElem r.list fun u => u.1 * (shortPolyNumber P u.2.1 :
      ℤ) * labelNumber u.2.2 g]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, map_intCast, Int.cast_id, ShortPoly.ev, ← (hV _ (List.getElem_mem _)).1]

end Replay

end QED.Algebra.RatCert

end
