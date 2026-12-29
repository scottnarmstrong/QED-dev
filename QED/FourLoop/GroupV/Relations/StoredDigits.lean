/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.LongMoveRows
public import QED.FourLoop.GroupV.Relations.TargetLimit
public import QED.FourLoop.GroupV.Relations.LaurentFrom

/-!
# Tables of relations with any first order and any storage of the digits

A table of relations has a multiplier for each row. A multiplier is a Laurent polynomial in
`e = d - 4` with integer coefficients, its digits. Two things depend on the format in which the
tables are stored:

* the first order `-N`; the last order is always `4`, so there are `N + 5` digits;
* how the digits are read from the stored number `v` of a multiplier: `digit v k` is the coefficient
  of the order `k - N`.

This file proves the limit for every `N` and every function `digit`. A format has to prove one fact,
`Cancels N digit T`: for each label, the coefficients times the digits add up to zero in each of the
`N + 5` orders. No size of the digits and no width of the storage occurs here. The other tests of a
file (`RecordOk`, `Same`) do not read the digits, so they are the same for every format.

The main theorem is `Joined.tendsto_laurentFrom`, and `Table.Good.limit` is the same for one table:
the rows that remain after the joining of all files give a combination of labels that tends to zero.
The reason is the same as for the fixed formats. The identity of the certificate holds up to the
order `4`, what is cut off has the factor `e ^ 5`, and every value has a pole of order at most four.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset Filter Topology QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)
open scoped Asymptotics

namespace QED.FourLoop.GroupV.Relations.Stored

/-! ### The format and its premise -/

/-- The digits of a multiplier (`shifted = false`), or of `-(d - 4)` times the multiplier
(`shifted = true`). -/
def shiftedDigit (digit : ℕ → ℕ → ℤ) (shifted : Bool) (v k : ℕ) : ℤ :=
  bif shifted then (if k = 0 then 0 else -digit v (k - 1)) else digit v k

/-- **The premise on a stored table.** For every label and each of the `N + 5` orders, the sum of
coefficient times digit over all terms of the table with this label is zero. -/
def Cancels (N : ℕ) (digit : ℕ → ℕ → ℤ) (T : Tr) : Prop :=
  ∀ L k : ℕ, k < N + 5 → ∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
    p.sc T * shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k = 0

/-- **What is checked for one file**: the premise `Cancels`, and the tests of the chunks, which are
the same for every format. -/
structure FileGood (N : ℕ) (digit : ℕ → ℕ → ℤ) (F : File) : Prop where
  cancels : Cancels N digit F.T
  fam_lt : ∀ k ∈ F.fam, k < 17
  chunk : ∀ c < NC, match F.info c with
    | some x => RecordOk F.fam c (dat F.T c) x
    | none => (dat F.T c).s = []

/-- **What is checked for the closing rows of all files together**, as `Relations.Joined`, for the
format `N`, `digit`. The tables `J x` have only closing rows. The chunk `c` of the file `i` with
`c < stop i` is repeated as the chunk `c'` of the table `J x`, where `φ i c = (x, c')`. The chunks
from `stop i` on have only labels of vanishing sectors and are not repeated. The other chunks of the
tables are the set `R`. -/
structure Joined (N : ℕ) (digit : ℕ → ℕ → ℤ) {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → File)
    (J : κ → File) (φ : ι → ℕ → κ × ℕ) (stop : ι → ℕ) (R : Finset (κ × ℕ)) : Prop where
  good : ∀ x, FileGood N digit (J x)
  only : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls
  same : ∀ i, ∀ c < NC, c < stop i → (F i).labs c ≠ [] → Same (F i) (J (φ i c).1) c (φ i c).2
  inj : ∀ i, ∀ c < NC, ∀ i', ∀ c' < NC, c < stop i → c' < stop i' → (F i).labs c ≠ [] →
    (F i').labs c' ≠ [] → φ i c = φ i' c' → i = i' ∧ c = c'
  rest : ∀ x, ∀ c' < NC, (x, c') ∈ R ↔
    ∀ i, ∀ c < NC, c < stop i → (F i).labs c ≠ [] → φ i c ≠ (x, c')
  small : ∀ x ∈ R, x.2 < NC
  vanish : ∀ i, ∀ c < NC, stop i ≤ c → ∀ L ∈ (F i).labs c, zeroLab (unp (F i).fam L) = true

/-- The order `j` in a list `g` of `N + 5` numbers with the common denominator `Den`: the first
number belongs to the order `-N`, the last one to the order `4`. -/
def storedOrder (N : ℕ) (Den : ℤ) (g : List ℤ) (j : ℤ) : ℚ :=
  if -(N : ℤ) ≤ j ∧ j ≤ 4 then (g.getD (j + N).toNat 0 : ℚ) / Den else 0

variable {N : ℕ} {digit : ℕ → ℕ → ℤ}

/-! ### The multipliers -/

/-- The multiplier with the stored number `v` as a Laurent polynomial in `e`, without the common
denominator of all multipliers. -/
private noncomputable def multiplier (N : ℕ) (digit : ℕ → ℕ → ℤ) (v : ℕ) (e : ℂ) : ℂ :=
  ∑ k ∈ range (N + 5), (digit v k : ℂ) * e ^ ((k : ℤ) - N)

/-- The multiplier of the row `(c, r)`. -/
private noncomputable def rowMultiplier (N : ℕ) (digit : ℕ → ℕ → ℤ) (T : Tr) (c r : ℕ) (e : ℂ) :
    ℂ :=
  multiplier N digit ((dat T c).v.sel r) e

/-- The factor `-e` moves the digits by one order. The last one is cut off. -/
private theorem neg_mul_multiplier (v : ℕ) {e : ℂ} (he : e ≠ 0) :
    -e * multiplier N digit v e =
      (∑ k ∈ range (N + 5), (shiftedDigit digit true v k : ℂ) * e ^ ((k : ℤ) - N)) -
        e ^ 5 * digit v (N + 4) := by
  have h0 : shiftedDigit digit true v 0 = 0 := rfl
  have hs (k : ℕ) : shiftedDigit digit true v (k + 1) = -digit v k := by simp [shiftedDigit]
  rw [show N + 5 = N + 4 + 1 from rfl, sum_range_succ', h0, Int.cast_zero, zero_mul, add_zero,
    multiplier, show N + 5 = N + 4 + 1 from rfl, sum_range_succ, mul_add, mul_sum]
  have h4 : (((N + 4 : ℕ) : ℤ) - N) = ((4 : ℕ) : ℤ) := by push_cast; ring
  have h1 : -e * ((digit v (N + 4) : ℂ) * e ^ (((N + 4 : ℕ) : ℤ) - N)) =
      -(e ^ 5 * digit v (N + 4)) := by
    rw [h4, zpow_natCast]
    ring
  rw [h1, sub_eq_add_neg]
  refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
  rw [hs, show ((k + 1 : ℕ) : ℤ) - N = 1 + ((k : ℤ) - N) by push_cast; ring, zpow_add₀ he, zpow_one]
  push_cast
  ring

/-- One term of a row times the multiplier of the row. -/
private theorem rowMultiplier_mul (T : Tr) (V : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) (p : Pl) :
    rowMultiplier N digit T p.c p.r e *
        ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V (p.lab T)) =
      (∑ k ∈ range (N + 5), ((p.sc T *
          shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k : ℤ) : ℂ) *
            e ^ ((k : ℤ) - N) * V (p.lab T)) -
        if segE T p.c p.g = true then
          e ^ 5 * ((p.sc T : ℂ) * digit ((dat T p.c).v.sel p.r) (N + 4) * V (p.lab T)) else 0 := by
  have h2 : ∑ k ∈ range (N + 5), ((p.sc T *
      shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k : ℤ) : ℂ) *
        e ^ ((k : ℤ) - N) * V (p.lab T) = (p.sc T : ℂ) * V (p.lab T) * ∑ k ∈ range (N + 5),
          (shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k : ℂ) *
            e ^ ((k : ℤ) - N) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [h2, rowMultiplier]
  by_cases h : segE T p.c p.g = true
  · rw [ite_eq_left h, ite_eq_left h, h]
    linear_combination (p.sc T : ℂ) * V (p.lab T) *
      neg_mul_multiplier (N := N) (digit := digit) ((dat T p.c).v.sel p.r) he
  · rw [ite_eq_right h, ite_eq_right h, Bool.eq_false_iff.mpr h, multiplier]
    simp only [shiftedDigit, Bool.cond_false]
    ring

/-- **The identity of a certificate.** For any values `V` whatever: the sum of all rows times their
multipliers is the part that was cut off above the order `4`. -/
theorem sum_multiplier_mul_rowSum {T : Tr} (hT : Cancels N digit T) (V : ℕ → ℂ) {e : ℂ}
    (he : e ≠ 0) : ∑ c ∈ range NC, ∑ r ∈ range 32,
      (∑ k ∈ range (N + 5), (digit ((dat T c).v.sel r) k : ℂ) * e ^ ((k : ℤ) - N)) *
        rowSum T V e c r =
      -e ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true),
        (p.sc T : ℂ) * digit ((dat T p.c).v.sel p.r) (N + 4) * V (p.lab T) := by
  change ∑ c ∈ range NC, ∑ r ∈ range 32, rowMultiplier N digit T c r e * rowSum T V e c r = _
  have h3 : ∑ c ∈ range NC, ∑ r ∈ range 32, rowMultiplier N digit T c r e * rowSum T V e c r =
      ∑ p ∈ allPl T, rowMultiplier N digit T p.c p.r e *
        ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V (p.lab T)) := by
    rw [← sum_product', ← sum_fiberwise_of_maps_to (s := allPl T) (t := range NC ×ˢ range 32)
      (g := fun p => (p.c, p.r))]
    · refine sum_congr rfl fun x _ => ?_
      rw [rowSum, mul_sum]
      have : (allPl T).filter (fun p => p.c = x.1 ∧ p.r = x.2) =
          (allPl T).filter (fun p => (p.c, p.r) = x) :=
        filter_congr fun p _ => by rw [Prod.ext_iff]
      rw [this]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨-, rfl⟩ := mem_filter.1 hp
      rfl
    · intro p hp
      have := mem_allPl.1 hp
      exact mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2.2.1⟩
  rw [h3, sum_congr rfl fun p _ => rowMultiplier_mul T V he p, sum_sub_distrib, ← sum_filter,
    neg_mul, ← mul_sum, sub_eq_neg_self, sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [← sum_fiberwise_of_maps_to (s := allPl T) (t := (allPl T).image (Pl.lab T)) (g := Pl.lab T)
    fun p hp => mem_image_of_mem _ hp]
  refine sum_eq_zero fun L _ => ?_
  have h5 : ∑ p ∈ (allPl T).filter (fun p => p.lab T = L), ((p.sc T *
      shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k : ℤ) : ℂ) *
        e ^ ((k : ℤ) - N) * V (p.lab T) = ((∑ p ∈ (allPl T).filter (fun p => p.lab T = L), p.sc T *
          shiftedDigit digit (segE T p.c p.g) ((dat T p.c).v.sel p.r) k : ℤ) : ℂ) *
            (e ^ ((k : ℤ) - N) * V L) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2]
    ring
  rw [h5, hT L k (mem_range.1 hk), Int.cast_zero, zero_mul]

/-! ### The limit for one file -/

/-- The error of the order five times a pole of order four is `d - 4`. -/
private theorem pow_five_mul_eventuallyEq {l : Filter ℝ} (hne : ∀ᶠ d in l, d ≠ (4 : ℝ)) :
    (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ)) =ᶠ[l] fun d => (d : ℂ) - 4 := by
  filter_upwards [hne] with d hd
  have he : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  rw [← zpow_natCast, ← zpow_add₀ he]
  norm_num

/-- `d - 4` tends to zero. -/
private theorem tendsto_sub_four_of_le {l : Filter ℝ} (hl : l ≤ 𝓝 4) :
    Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 4).comp
    (show Tendsto (fun d : ℝ => d) l (𝓝 4) from hl)
  simpa using h.sub_const (4 : ℂ)

/-- **The limit of a certificate.** If every value with a coefficient different from zero is
`O((d - 4) ^ (-4))`, and all rows outside the finite set `C` have the value zero, then the sum of
the rows in `C` times their multipliers tends to zero. -/
private theorem tendsto_sum_rows {T : Tr} (hT : Cancels N digit T) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hne : ∀ᶠ d in l, d ≠ (4 : ℝ)) (V : ℝ → ℕ → ℂ)
    (hV : ∀ p ∈ allPl T, p.co T ≠ 0 →
      (fun d => V d (p.lab T)) =O[l] fun d => ((d : ℂ) - 4) ^ (-4 : ℤ))
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < NC ∧ x.2 < 32)
    (h0 : ∀ c < NC, ∀ r < 32, (c, r) ∉ C → ∀ᶠ d in l, rowSum T (V d) ((d : ℂ) - 4) c r = 0) :
    Tendsto (fun d : ℝ => ∑ x ∈ C, rowMultiplier N digit T x.1 x.2 ((d : ℂ) - 4) *
      rowSum T (V d) ((d : ℂ) - 4) x.1 x.2) l (𝓝 0) := by
  have hall : ∀ᶠ d in l, ∀ x ∈ range NC ×ˢ range 32, x ∉ C →
      rowSum T (V d) ((d : ℂ) - 4) x.1 x.2 = 0 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    by_cases hxC : x ∈ C
    · exact Eventually.of_forall fun d h => absurd hxC h
    · exact (h0 x.1 (mem_range.1 h1) x.2 (mem_range.1 h2) hxC).mono fun d hd _ => hd
  have heq : (fun d : ℝ => ∑ x ∈ C, rowMultiplier N digit T x.1 x.2 ((d : ℂ) - 4) *
      rowSum T (V d) ((d : ℂ) - 4) x.1 x.2) =ᶠ[l] fun d => -((d : ℂ) - 4) ^ 5 *
        ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true),
          (p.sc T : ℂ) * digit ((dat T p.c).v.sel p.r) (N + 4) * V d (p.lab T) := by
    filter_upwards [hne, hall] with d hd hd2
    have he : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
    rw [← sum_multiplier_mul_rowSum hT (V d) he, ← sum_product']
    refine sum_subset
      (fun x hx => mem_product.2 ⟨mem_range.2 (hC x hx).1, mem_range.2 (hC x hx).2⟩)
      fun x hx hxC => ?_
    rw [hd2 x hx hxC, mul_zero]
  refine Tendsto.congr' heq.symm ?_
  have hO : (fun d : ℝ => -((d : ℂ) - 4) ^ 5 *
      ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true),
        (p.sc T : ℂ) * digit ((dat T p.c).v.sel p.r) (N + 4) * V d (p.lab T)) =O[l]
      fun d => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ) := by
    refine ((Asymptotics.isBigO_refl _ _).neg_left).mul (Asymptotics.IsBigO.fun_sum fun p hp => ?_)
    by_cases h : p.co T = 0
    · have hsc : p.sc T = 0 := by simp [Pl.sc, h]
      simpa only [hsc, Int.cast_zero, zero_mul] using Asymptotics.isBigO_zero _ _
    · exact (hV p (mem_filter.1 hp).1 h).const_mul_left _
  exact (hO.congr' (EventuallyEq.refl _ _) (pow_five_mul_eventuallyEq hne)).trans_tendsto
    (tendsto_sub_four_of_le hl)

/-- The contribution of the closing rows of the chunk `c`; `v` gives the values of the labels of the
hosts. -/
private noncomputable def closeChunk (N : ℕ) (digit : ℕ → ℕ → ℤ) (F : File) (c : ℕ) (v : ℕ → ℂ)
    (e : ℂ) : ℂ :=
  ∑ r ∈ range 32, rowMultiplier N digit F.T c r e *
    ((F.labs c)[r]?).elim 0 fun L => v (unp F.fam L)

/-- A chunk whose labels all have the value zero contributes nothing. -/
private theorem closeChunk_of_values_eq_zero {F : File} {c : ℕ} {v : ℕ → ℂ}
    (h : ∀ L ∈ F.labs c, v (unp F.fam L) = 0) (e : ℂ) : closeChunk N digit F c v e = 0 := by
  refine sum_eq_zero fun r _ => ?_
  cases hr : (F.labs c)[r]? with
  | none => simp
  | some L => simp [h L (List.mem_of_getElem? hr)]

/-- The labels that occur in a good file are labels of the hosts with a known bound of the pole. -/
private theorem labOk_of_fileGood {F : File} (h : FileGood N digit F) {p : Pl} (hp : p ∈ allPl F.T)
    (hp0 : p.co F.T ≠ 0) : LabOk (unp F.fam (p.lab F.T)) := by
  obtain ⟨hc, hg, _, _⟩ := mem_allPl.mp hp
  have hk := h.chunk p.c hc
  cases he : F.info p.c with
  | none =>
    rw [he] at hk
    rw [hk] at hg
    exact (Nat.not_lt_zero _ hg).elim
  | some info =>
    rw [he] at hk
    cases info with
    | rel k i j A B s cE f gs =>
      obtain ⟨⟨_, _, hf⟩, h1, h3, h2⟩ | hk := hk
      · exact rel_labOk hc hf h1 h3 h2 p hp rfl hp0
      · exact hk.labOk hc p hp rfl hp0
    | move m w A B f1 f0 gb grp gs =>
      obtain ⟨⟨hmk, hmk', hm, hf, hf'⟩, him, h1, h2⟩ | hk := hk
      · exact move_labOk hc hm hmk hmk' hf hf' him h1 h2 p hp rfl hp0
      · exact hk.labOk hc p hp rfl hp0
    | close Ls => exact close_labOk hc h.fam_lt hk p hp rfl hp0

/-- A row that is not a closing row has the value zero. -/
private theorem eventually_rowSum_eq_zero {F : File} (h : FileGood N digit F) {l : Filter ℝ}
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {c r : ℕ} (hc : c < NC) (hr : r < 32)
    (hls : F.labs c = []) :
    ∀ᶠ d in l, rowSum F.T (labVal prob F.fam d) ((d : ℂ) - 4) c r = 0 := by
  have hk := h.chunk c hc
  filter_upwards [hi, TermLimit.eventually_pos hl] with d hd hdpos
  cases he : F.info c with
  | none =>
    rw [he] at hk
    exact none_row hk _ _ _
  | some info =>
    rw [he] at hk
    cases info with
    | rel k i j A B s cE f gs =>
      obtain ⟨⟨hki, hkj, hf⟩, h1, _, h2⟩ | hk := hk
      · exact rel_row hc hr (scalOk k) (TermLimit.fine k hd) (sec_K k) hki hkj hf h1 h2
      · exact hk.rowSum_eq_zero hc hr hdpos fun k => TermLimit.fine k hd
    | move m w A B f1 f0 gb grp gs =>
      obtain ⟨⟨hmk, hmk', hm, hf, hf'⟩, him, h1, h2⟩ | hk := hk
      · exact move_row hc hr hdpos hm (TermLimit.fine ⟨m.k, hmk⟩ hd)
          (TermLimit.fine ⟨m.k', hmk'⟩ hd) (sec_K ⟨m.k, hmk⟩) (sec_K ⟨m.k', hmk'⟩) hf hf' him h1 h2
      · exact hk.rowSum_eq_zero hc hr hdpos fun k => TermLimit.fine k hd
    | close Ls =>
      have hLs : Ls = [] := by
        simpa only [File.labs, he, Option.map_some, Info.labs, Option.getD_some] using hls
      rw [close_row hc hr hk, hLs]
      rfl

/-- A closing row has the value of its label. -/
private theorem rowSum_of_labs_ne_nil {F : File} (h : FileGood N digit F) (v : ℕ → ℂ) (e : ℂ)
    {c r : ℕ} (hc : c < NC) (hr : r < 32) (hn : F.labs c ≠ []) :
    rowSum F.T (fun L => v (unp F.fam L)) e c r =
      ((F.labs c)[r]?).elim 0 fun L => v (unp F.fam L) := by
  have hk := h.chunk c hc
  cases he : F.info c with
  | none => exact (hn (by simp [File.labs, he])).elim
  | some info =>
    rw [he] at hk
    cases info with
    | rel => exact (hn (by simp [File.labs, he, Info.labs])).elim
    | move => exact (hn (by simp [File.labs, he, Info.labs])).elim
    | close Ls =>
      simpa only [File.labs, he, Option.map_some, Info.labs, Option.getD_some] using
        close_row hc hr hk (fun L => v (unp F.fam L)) e

/-- The sum of the closing rows of a good file tends to zero. -/
private theorem tendsto_closeChunk {F : File} (h : FileGood N digit F) {l : Filter ℝ}
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => ∑ c ∈ range NC, closeChunk N digit F c (val d) ((d : ℂ) - 4)) l
      (𝓝 0) := by
  classical
  let C := (range NC ×ˢ range 32).filter fun x => F.labs x.1 ≠ []
  have hC (x) (hx : x ∈ C) : x.1 < NC ∧ x.2 < 32 := by
    obtain ⟨hc, hr⟩ := mem_product.mp (mem_filter.mp hx).1
    exact ⟨mem_range.mp hc, mem_range.mp hr⟩
  have ht := tendsto_sum_rows h.cancels hl (TermLimit.eventually_ne_four hi) (labVal prob F.fam)
    (fun p hp hp0 => TermLimit.pole (labOk_of_fileGood h hp hp0) hl hi) C hC
    fun c hc r hr hx => eventually_rowSum_eq_zero h hl hi hc hr (by
      by_contra hn
      exact hx (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hc, mem_range.mpr hr⟩, hn⟩))
  refine ht.congr fun d => ?_
  simp only [closeChunk]
  rw [← sum_product' (range NC) (range 32) fun c r => rowMultiplier N digit F.T c r ((d : ℂ) - 4) *
    ((F.labs c)[r]?).elim 0 fun L => val d (unp F.fam L)]
  refine (sum_congr rfl fun x hx => congrArg
    (rowMultiplier N digit F.T x.1 x.2 ((d : ℂ) - 4) * ·) ?_).trans (sum_subset (filter_subset _ _)
      fun x hx hxC => ?_)
  · exact rowSum_of_labs_ne_nil h (val d) _ (hC x hx).1 (hC x hx).2 (mem_filter.mp hx).2
  · have hn : F.labs x.1 = [] := by
      by_contra hn
      exact hxC (mem_filter.mpr ⟨hx, hn⟩)
    simp [hn]

/-! ### The files joined -/

/-- Two chunks with the same labels and the same stored multipliers contribute the same. -/
private theorem closeChunk_same {F J : File} {c c' : ℕ} (h : Same F J c c') (v : ℕ → ℂ) (e : ℂ) :
    closeChunk N digit F c v e = closeChunk N digit J c' v e := by
  have key (F : File) (c : ℕ) : closeChunk N digit F c v e = ∑ r ∈ range 32,
      multiplier N digit ((dat F.T c).v.sel r) e * ((F.labs c).map (unp F.fam))[r]?.elim 0 v := by
    refine sum_congr rfl fun r _ => ?_
    rw [List.getElem?_map, Option.elim_map]
    rfl
  rw [key F c, key J c', h.2.1, h.2.2]

/-- In a table with closing rows only, nothing is cut off, and the sum of all rows is zero. -/
private theorem sum_closeChunk_eq_zero {J : File} (h : FileGood N digit J)
    (ho : ∀ c < NC, ∀ y, J.info c = some y → ∃ Ls, y = .close Ls) (v : ℕ → ℂ) {e : ℂ}
    (he : e ≠ 0) : ∑ c ∈ range NC, closeChunk N digit J c v e = 0 := by
  have hrows (c : ℕ) (hc : c < NC) (r : ℕ) (hr : r < 32) :
      rowSum J.T (fun L => v (unp J.fam L)) e c r =
        ((J.labs c)[r]?).elim 0 fun L => v (unp J.fam L) := by
    have hh := h.chunk c hc
    cases hi : J.info c with
    | none =>
      rw [hi] at hh
      rw [none_row hh]
      simp [File.labs, hi]
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho c hc y hi
      rw [hi] at hh
      simpa only [File.labs, hi, Option.map_some, Info.labs, Option.getD_some] using
        close_row hc hr hh (fun L => v (unp J.fam L)) e
  have hplaces : (allPl J.T).filter (fun p => segE J.T p.c p.g = true) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hE⟩ := mem_filter.mp hp
    obtain ⟨hc, hg, _, _⟩ := mem_allPl.mp hm
    have hh := h.chunk p.c hc
    cases hi : J.info p.c with
    | none =>
      rw [hi] at hh
      rw [hh] at hg
      exact Nat.not_lt_zero _ hg
    | some y =>
      obtain ⟨Ls, rfl⟩ := ho p.c hc y hi
      rw [hi] at hh
      change closeOk 11 J.fam p.c (dat J.T p.c) Ls = true at hh
      simp only [closeOk, Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨⟨⟨⟨⟨⟨hseg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hh
      rw [hseg] at hg
      have hg0 : p.g = 0 := Nat.lt_one_iff.mp hg
      rw [segE, hseg, hg0] at hE
      exact Bool.false_ne_true hE
  refine (sum_congr rfl fun c hc => sum_congr rfl fun r hr =>
    congrArg (_ * ·) (hrows c (mem_range.mp hc) r (mem_range.mp hr)).symm).trans
    ((sum_multiplier_mul_rowSum h.cancels _ he).trans ?_)
  rw [hplaces, sum_empty, mul_zero]

/-- The closing rows of all files and the remaining rows add up to zero, if the labels of vanishing
sectors have the value zero. -/
private theorem Joined.sum_eq_zero {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File}
    {J : κ → File} {φ : ι → ℕ → κ × ℕ} {stop : ι → ℕ} {R : Finset (κ × ℕ)}
    (h : Joined N digit F J φ stop R)
    {v : ℕ → ℂ} (hv : ∀ y, zeroLab y = true → v y = 0) {e : ℂ} (he : e ≠ 0) :
    (∑ i, ∑ c ∈ range NC, closeChunk N digit (F i) c v e) +
      ∑ y ∈ R, closeChunk N digit (J y.1) y.2 v e = 0 := by
  classical
  let D : Finset (ι × ℕ) := (univ ×ˢ range NC).filter fun x =>
    x.2 < stop x.1 ∧ (F x.1).labs x.2 ≠ []
  let U : Finset (κ × ℕ) := univ ×ˢ range NC
  let f : ι × ℕ → κ × ℕ := fun x => φ x.1 x.2
  have hD (x : ι × ℕ) : x ∈ D ↔ x.2 < NC ∧ x.2 < stop x.1 ∧ (F x.1).labs x.2 ≠ [] := by
    simp only [D, mem_filter, mem_product, mem_univ, true_and, mem_range]
  have him : D.image f ⊆ U := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hc, hs, hl⟩ := (hD x).mp hx
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.same x.1 x.2 hc hs hl).1⟩
  have hR : R ⊆ U := fun y hy => mem_product.mpr ⟨mem_univ _, mem_range.mpr (h.small y hy)⟩
  have hrest (y : κ × ℕ) (hy : y ∈ U) : y ∈ R ↔ y ∉ D.image f := by
    rw [h.rest y.1 y.2 (mem_range.mp (mem_product.mp hy).2)]
    constructor
    · intro hne hmem
      obtain ⟨x, hx, heq⟩ := mem_image.mp hmem
      obtain ⟨hc, hs, hl⟩ := (hD x).mp hx
      exact hne x.1 x.2 hc hs hl heq
    · intro hne i c hc hs hl heq
      exact hne (mem_image.mpr ⟨(i, c), (hD (i, c)).mpr ⟨hc, hs, hl⟩, heq⟩)
  have hd : Disjoint (D.image f) R :=
    disjoint_left.mpr fun y hy hr => (hrest y (him hy)).mp hr hy
  have hu : D.image f ∪ R = U := by
    apply Subset.antisymm (union_subset him hR)
    intro y hy
    by_cases hh : y ∈ D.image f
    · exact mem_union_left _ hh
    · exact mem_union_right _ ((hrest y hy).mpr hh)
  have hsum : ∑ i, ∑ c ∈ range NC, closeChunk N digit (F i) c v e =
      ∑ y ∈ D.image f, closeChunk N digit (J y.1) y.2 v e := by
    have hinj : Set.InjOn f D := by
      intro x hx y hy heq
      obtain ⟨hxc, hxs, hxl⟩ := (hD x).mp hx
      obtain ⟨hyc, hys, hyl⟩ := (hD y).mp hy
      obtain ⟨h1, h2⟩ := h.inj x.1 x.2 hxc y.1 y.2 hyc hxs hys hxl hyl heq
      exact Prod.ext h1 h2
    rw [sum_image hinj, ← sum_product' univ (range NC) fun i c => closeChunk N digit (F i) c v e]
    refine (sum_subset (filter_subset _ _) fun x hx hnx => ?_).symm.trans (sum_congr rfl fun x hx =>
      closeChunk_same (h.same x.1 x.2 ((hD x).mp hx).1 ((hD x).mp hx).2.1 ((hD x).mp hx).2.2) v e)
    refine closeChunk_of_values_eq_zero (fun L hL => hv _ ?_) e
    refine h.vanish x.1 x.2 (mem_range.mp (mem_product.mp hx).2) ?_ L hL
    by_contra hs
    exact hnx (mem_filter.mpr ⟨hx, Nat.lt_of_not_le hs, List.ne_nil_of_mem hL⟩)
  rw [hsum, ← sum_union hd, hu,
    sum_product' univ (range NC) fun x c => closeChunk N digit (J x) c v e]
  exact Finset.sum_eq_zero fun x _ => sum_closeChunk_eq_zero (h.good x) (h.only x) v he

/-- The sum of the remaining rows tends to zero. -/
private theorem Joined.tendsto_rest {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File}
    {J : κ → File} {φ : ι → ℕ → κ × ℕ} {stop : ι → ℕ} {R : Finset (κ × ℕ)}
    (h : Joined N digit F J φ stop R)
    (hF : ∀ i, FileGood N digit (F i)) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    Tendsto (fun d : ℝ => ∑ y ∈ R, closeChunk N digit (J y.1) y.2 (val d) ((d : ℂ) - 4)) l
      (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => ∑ i, ∑ c ∈ range NC,
      closeChunk N digit (F i) c (val d) ((d : ℂ) - 4)) l (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => tendsto_closeChunk (hF i) hl hi
  have h2 := h1.neg
  rw [neg_zero] at h2
  refine h2.congr' ?_
  filter_upwards [TermLimit.eventually_ne_four hi, hi, TermLimit.eventually_pos hl] with
    d hd hirr hpos
  have he : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  linear_combination -(h.sum_eq_zero (fun y hy => zero_val' hy hirr hpos) he)

/-! ### The remaining rows, label by label -/

/-- The label of the hosts in the row `r` of a chunk `x`, if there is one. -/
private def restKey {κ : Type} (J : κ → File) (x : (κ × ℕ) × ℕ) : Option ℕ :=
  (((J x.1.1).labs x.1.2)[x.2]?).map (unp (J x.1.1).fam)

/-- The sum of the multipliers of the remaining rows with the label `y`. -/
private noncomputable def restWeight (N : ℕ) (digit : ℕ → ℕ → ℤ) {κ : Type} (J : κ → File)
    (R : Finset (κ × ℕ)) (y : ℕ) (e : ℂ) : ℂ :=
  ∑ x ∈ R ×ˢ range 32,
    if restKey J x = some y then rowMultiplier N digit (J x.1.1).T x.1.2 x.2 e else 0

/-- The value of one row, written as a sum over all labels in `K`. -/
private theorem elim_eq_sum (K : Finset ℕ) (o : Option ℕ) (f : ℕ → ℕ) (v : ℕ → ℂ) (m : ℂ)
    (h : ∀ L, o = some L → f L ∈ K) : m * o.elim 0 (fun L => v (f L)) =
      ∑ y ∈ K, (if o.map f = some y then m else 0) * v y := by
  cases o with
  | none => simp
  | some L =>
    symm
    rw [sum_eq_single (f L)]
    · simp
    · intro y _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn (h L rfl)).elim

/-- The remaining rows, sorted by their labels. -/
private theorem sum_rest_by_label {κ : Type} (J : κ → File) (R : Finset (κ × ℕ)) (K : Finset ℕ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K) (v : ℕ → ℂ) (e : ℂ) :
    ∑ y ∈ R, closeChunk N digit (J y.1) y.2 v e = ∑ y ∈ K, restWeight N digit J R y e * v y := by
  simp only [closeChunk]
  rw [← sum_product' R (range 32) fun x r => rowMultiplier N digit (J x.1).T x.2 r e *
    ((J x.1).labs x.2)[r]?.elim 0 fun L => v (unp (J x.1).fam L)]
  simp only [restWeight, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => elim_eq_sum K _ _ v _ fun L he =>
    hR x.1 (mem_product.mp hx).1 L (List.mem_of_getElem? he)

/-- The weight of a label is given by the stored numbers `g`. -/
private theorem restWeight_eq {κ : Type} (J : κ → File) (R : Finset (κ × ℕ)) (y : ℕ) (g : List ℤ)
    (e : ℂ) (hg : ∀ k < N + 5, ∑ x ∈ R, ∑ r ∈ range 32, (if restKey J (x, r) = some y then
      digit ((dat (J x.1).T x.2).v.sel r) k else 0) = -g.getD k 0) :
    restWeight N digit J R y e =
      -∑ k ∈ range (N + 5), (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - N) := by
  have hf (x : (κ × ℕ) × ℕ) :
      (if restKey J x = some y then rowMultiplier N digit (J x.1.1).T x.1.2 x.2 e else 0) =
      ∑ k ∈ range (N + 5), ((if restKey J x = some y then
        digit ((dat (J x.1.1).T x.1.2).v.sel x.2) k else 0 : ℤ) : ℂ) * e ^ ((k : ℤ) - N) := by
    by_cases hx : restKey J x = some y <;> simp [hx, rowMultiplier, multiplier]
  rw [restWeight, sum_congr rfl fun x _ => hf x, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_product R (range 32),
    hg k (mem_range.mp hk), Int.cast_neg, neg_mul]

/-- The stored numbers as a Laurent polynomial. -/
private theorem laurentFrom_storedOrder (N : ℕ) (Den : ℤ) (g : List ℤ) (e : ℂ) :
    laurentFrom N (storedOrder N Den g) e =
      (∑ k ∈ range (N + 5), (g.getD k 0 : ℂ) * e ^ ((k : ℤ) - N)) / Den := by
  rw [laurentFrom, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.1 hk
  have h1 : -(N : ℤ) ≤ (k : ℤ) - N ∧ (k : ℤ) - N ≤ 4 := by omega
  have h2 : ((k : ℤ) - N + N).toNat = k := by omega
  rw [storedOrder, ite_eq_left h1, h2]
  push_cast
  ring

/-- **The limit of the joined tables, for every first order and every storage of the digits.** Every
file is good (`hF`), and the closing rows are joined (`h`). The remaining rows have labels in `K`
(`hR`), and for each label that is not a zero sector their digits add up to the stored numbers
`g y`, up to the sign (`hg`). Then the combination of labels with the coefficients `g y / Den`, in
the orders `-N` to `4`, tends to zero in four dimensions. -/
theorem Joined.tendsto_laurentFrom {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → File}
    {J : κ → File} {φ : ι → ℕ → κ × ℕ} {stop : ι → ℕ} {R : Finset (κ × ℕ)}
    (h : Joined N digit F J φ stop R)
    (hF : ∀ i, FileGood N digit (F i)) (K : Finset ℕ) (Den : ℤ) (g : ℕ → List ℤ)
    (hR : ∀ x ∈ R, ∀ L ∈ (J x.1).labs x.2, unp (J x.1).fam L ∈ K)
    (hg : ∀ y ∈ K, zeroLab y = false → ∀ k < N + 5, ∑ x ∈ R, ∑ r ∈ range 32,
      (if (((J x.1).labs x.2)[r]?).map (unp (J x.1).fam) = some y then
        digit ((dat (J x.1).T x.2).v.sel r) k else 0) = -(g y).getD k 0) :
    Tendsto (fun d : ℝ => ∑ y ∈ K, laurentFrom N (storedOrder N Den (g y)) ((d : ℂ) - 4) * val d y)
      toFour (𝓝 0) := by
  have ht := ((h.tendsto_rest hF toFour_nhds toFour_irr_real).const_mul (-(Den : ℂ)⁻¹))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [toFour_irr_real, TermLimit.eventually_pos toFour_nhds] with d hd hdpos
  rw [sum_rest_by_label J R K hR, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  cases hz : zeroLab y with
  | true => rw [zero_val' hz hd hdpos, mul_zero, mul_zero, mul_zero]
  | false =>
    rw [restWeight_eq J R y (g y) _ (hg y hy hz), laurentFrom_storedOrder]
    ring

/-! ### A table -/

/-- One table of relations: files `F`, whose chunks before `stop` are repeated in the closing rows
`J`, the remaining chunks `R`, and the numbers `g` of the remaining rows at each label, all with the
denominator `Den`. -/
structure Table where
  {ι κ : Type}
  [fι : Fintype ι]
  [fκ : Fintype κ]
  F : ι → File
  J : κ → File
  φ : ι → ℕ → κ × ℕ
  stop : ι → ℕ
  R : Finset (κ × ℕ)
  Den : ℤ
  g : ℕ → List ℤ

attribute [instance] Table.fι Table.fκ

/-- What the kernel tests of a table in the format `N`, `digit` give: the files are good and joined,
the remaining rows have labels in `K`, and at each label that is not a zero sector their digits add
up to the numbers `g`, up to the sign. -/
structure Table.Good (N : ℕ) (digit : ℕ → ℕ → ℤ) (A : Table) (K : Finset ℕ) : Prop where
  joined : Joined N digit A.F A.J A.φ A.stop A.R
  files : ∀ i, FileGood N digit (A.F i)
  labs : ∀ x ∈ A.R, ∀ L ∈ (A.J x.1).labs x.2, unp (A.J x.1).fam L ∈ K
  rest : ∀ y ∈ K, zeroLab y = false → ∀ k < N + 5, ∑ x ∈ A.R, ∑ r ∈ range 32,
    (if (((A.J x.1).labs x.2)[r]?).map (unp (A.J x.1).fam) = some y then
      digit ((dat (A.J x.1).T x.2).v.sel r) k else 0) = -(A.g y).getD k 0

/-- **The combination of labels of a good table tends to zero**, for every first order and every
storage of the digits. -/
theorem Table.Good.limit {A : Table} {K : Finset ℕ} (h : A.Good N digit K) :
    Tendsto (fun d : ℝ => ∑ y ∈ K,
      laurentFrom N (storedOrder N A.Den (A.g y)) ((d : ℂ) - 4) * val d y) toFour (𝓝 0) :=
  h.joined.tendsto_laurentFrom h.files K A.Den A.g h.labs h.rest

end QED.FourLoop.GroupV.Relations.Stored
