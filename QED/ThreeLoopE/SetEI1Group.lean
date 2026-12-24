/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Term

/-!
# Fibration of a sum of words with a pair outside the table

The logarithmic derivative of the difference of the letters `d` and `l` may have a kernel that is
not linear in `u`. For words `[d, x, l]` it is not needed: only adjacent letters enter the
derivative rule, and there `[d, l]` has the coefficient `gap d x - gap x l`. If these coefficients
cancel in the sum over `x`, the sum of the words is a sum of words in `u` with the kernels of the
other pairs (`RatSys.group`). `RatSys.term_value` is `term_value` with such words.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordFamily
open QED.Polylog.MwordSum QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- The hypotheses of `rat_roots` on the table and the letters. -/
structure RatSys (T : MwordTable) (r : ℕ → RatLetter) (R Λ : ℕ → ℝ) (d : ℕ) (b κ : ℝ)
    (Z : Finset ℝ) : Prop where
  hZ : ∀ z ∈ Z, 0 < z
  hbZ : b ∈ Z
  hR0 : R 0 = 0
  hR : ∀ k, 0 < k → 0 < R k ∨ -R k ∈ Z
  hT : T.ok = true
  hd0 : 0 < d
  hdT : d < T.lead.length
  h0 : (r 0).P = []
  hκ : 0 < κ
  hden : ∀ y, (r d).den y = κ * (b - y)
  hnum : ∀ y > 0, 0 < (r d).num y
  hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y > 0, 0 < (r i).num y ∧ 0 < (r i).den y
  hq : (r 0).Q = [1] ∧ (r 0).n = 0
  gap : ∀ y > 0, y ∉ Z → ∀ p ∈ T.gaps, SlGap (fun k y => (y + R k)⁻¹) r y p
  lim_zero : Λ 0 = 0
  lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2
  lead : ∀ i < T.lead.length, 0 < i → (r i).Q.headD 0 ≠ 0 ∧ (T.leadOf i).1 = (r i).m - (r i).n ∧
    (r i).P.headD 0 / (r i).Q.headD 0 = Λ (T.leadOf i).2
  atom : T.atoms = []

/-- Two functions with the same derivative outside `Z`, the same regularized value at `0` and
matching at the points of `Z` are equal. -/
theorem eq_of_match {Z : Finset ℝ} {F G D : ℝ → ℝ} {A : ℝ} (hZ : ∀ z ∈ Z, 0 < z)
    (hF : ∀ y > 0, y ∉ Z → HasDerivAt F (D y) y) (hG : ∀ y > 0, y ∉ Z → HasDerivAt G (D y) y)
    (mF : ∀ z ∈ Z, MwordMatch z F) (mG : ∀ z ∈ Z, MwordMatch z G) (rF : MwordReg (𝓝[>] 0) F A)
    (rG : MwordReg (𝓝[>] 0) G A) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) : F y = G y := by
  obtain ⟨N, hN⟩ : ∃ N, (Z.filter (· < y)).card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing y with
  | _ N ih =>
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hyZ)
    have hB (z) (hz : z ∈ Z) (h : y ≤ z) : y + ε ≤ z := by
      by_contra h'
      exact hb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg] <;> linarith) hz
    by_cases hne : (Z.filter (· < y)).Nonempty
    · set b := (Z.filter (· < y)).max' hne
      obtain ⟨hbZ, hby⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      have hfree (t) (ht : t ∈ Ioo b (y + ε)) : 0 < t ∧ t ∉ Z := by
        refine ⟨(hZ b hbZ).trans ht.1, fun h => ?_⟩
        rcases lt_or_ge t y with h1 | h1
        · exact ht.1.not_ge (Finset.le_max' _ t (Finset.mem_filter.2 ⟨h, h1⟩))
        · exact ht.2.not_ge (hB t h h1)
      refine (mF b hbZ).eq_right (mG b hbZ) (fun t ht => hF t (hfree t ht).1 (hfree t ht).2)
        (fun t ht => hG t (hfree t ht).1 (hfree t ht).2) ?_ ⟨hby, by linarith⟩
      have h1 : ∀ᶠ t in 𝓝 b, t ∉ (Z.erase b : Set ℝ) :=
        (Z.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds (hZ b hbZ))] with t h1 (h2 : t < b) h3
      refine ih _ (hN ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans
          (h2.trans hby)⟩).2 ⟨b, Finset.mem_filter.2 ⟨hbZ, hby⟩, by simp [h2.le]⟩)) h3
        (fun h => h1 (Finset.mem_erase.2 ⟨h2.ne, h⟩)) rfl
    · have hfree (t) (ht : t ∈ Ioo 0 (y + ε)) : t ∉ Z := fun h => by
        rcases lt_or_ge t y with h1 | h1
        · exact hne ⟨t, Finset.mem_filter.2 ⟨h, h1⟩⟩
        · exact ht.2.not_ge (hB t h h1)
      exact mword_eq_of_deriv (fun t ht => hF t ht.1 (hfree t ht)) (fun t ht => hG t ht.1
        (hfree t ht)) rF rG ⟨hy, by linarith⟩

theorem list_hasDerivAt {β : Type*} (L : List β) {f : β → ℝ → ℝ} {f' : β → ℝ} {t : ℝ}
    (h : ∀ q ∈ L, HasDerivAt (f q) (f' q) t) :
    HasDerivAt (fun t => (L.map fun q => f q t).sum) (L.map f').sum t := by
  induction L with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q (by simp)).add (ih fun q hq => h q (by simp [hq]))

/-- `fib` for a word of length three, without the deletion that gives the word `[d, l]`. -/
def fibSkip (T : MwordTable) (d l : ℕ) (w : List ℕ) : MwordSum :=
  collect (limit T T.scales w ++
    deletions T (fun u => if u = [d, l] then [] else fib T 2 u) none [] w)

/-- The kernels that multiply the word `[d, l]` in the derivative of a sum of words
`[d, x, l]`. -/
def skipKer (T : MwordTable) (d l : ℕ) (X : List (ℤ × ℕ)) : MwordSum :=
  X.flatMap fun p => gapTerms p.1 one (T.gap d p.2) ++ gapTerms (-p.1) one (T.gap p.2 l)

theorem skipKer_value {T : MwordTable} {K : ℕ → ℝ → ℝ} {d l : ℕ} {X : List (ℤ × ℕ)}
    (h : MwordSum.equal (skipKer T d l X) [] = true) (y : ℝ) :
    (X.map fun p => (p.1 : ℝ) * (gapValue T K d p.2 y - gapValue T K p.2 l y)).sum = 0 := by
  have h1 (m : ℤ) (L : List (ℕ × ℤ)) : (gapTerms m one L).value 0 0 (fun w => K (w.headD 0) y) =
      m * (L.map fun k => (k.2 : ℝ) * K k.1 y).sum := by
    induction L with
    | nil => simp [gapTerms]
    | cons k L ih =>
      rw [gapTerms, value_append, ih]
      simp [MwordSum.push, one, keyValue]; ring
  have h2 := value_eq_of_equal (s := 0) (Λ := 0) (Y := fun w => K (w.headD 0) y) h
  rw [value_nil] at h2
  rw [← h2]
  clear h h2
  induction X with
  | nil => simp [skipKer]
  | cons p X ih =>
    rw [skipKer, List.flatMap_cons, value_append, value_append, h1, h1, List.map_cons,
      List.sum_cons, ih, skipKer, gapValue, gapValue]
    push_cast; ring

namespace RatSys

variable {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d l : ℕ} {b κ : ℝ} {Z : Finset ℝ}

theorem fib (S : RatSys T r R Λ d b κ Z) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) {w : List ℕ}
    (hw : PvOk T d w) : pvWords (fun i => (r i).val) d w y =
      (T.fib w.length w).value 0 Λ fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y :=
  rat_roots S.hZ S.hbZ S.hR0 S.hR S.hT S.hd0 S.hdT S.h0 S.hκ S.hden S.hnum S.hpos S.hq S.gap
    S.lim_zero S.lim_pos S.lead S.atom hy hyZ hw

theorem val_pos (S : RatSys T r R Λ d b κ Z) {i : ℕ} (h : 0 < i) (hi : i < T.lead.length)
    (e : i ≠ d) {y : ℝ} (hy : 0 < y) : 0 < (r i).val y := (S.hpos i h hi e y hy).elim div_pos

theorem val_zero (S : RatSys T r R Λ d b κ Z) (y : ℝ) : (r 0).val y = 0 := by
  simp [RatLetter.val, RatLetter.num, S.h0, listPoly]

theorem val_zero' (S : RatSys T r R Λ d b κ Z) (y : ℝ) : (r 0).val' y = 0 := by
  simp [RatLetter.val', RatLetter.num, RatLetter.num', S.h0, listPoly, listPoly']

theorem den_ne (S : RatSys T r R Λ d b κ Z) {i : ℕ} (hi : i < T.lead.length) {y : ℝ} (hy : 0 < y)
    (hyb : i = d → y ≠ b) : (r i).den y ≠ 0 := by
  rcases i.eq_zero_or_pos with rfl | h
  · simp [RatLetter.den, S.hq, listPoly]
  by_cases e : i = d
  · rw [e, S.hden]; exact mul_ne_zero S.hκ.ne' (sub_ne_zero.2 (hyb e).symm)
  · exact (S.hpos i h hi e y hy).2.ne'

theorem hasDerivAt (S : RatSys T r R Λ d b κ Z) {i : ℕ} (hi : i < T.lead.length) {y : ℝ}
    (hy : 0 < y) (hyb : i = d → y ≠ b) : HasDerivAt (r i).val ((r i).val' y) y :=
  RatLetter.val_hasDerivAt (S.den_ne hi hy hyb)

theorem d_pos (S : RatSys T r R Λ d b κ Z) {y : ℝ} (hy : y ∈ Ioo 0 b) : 0 < (r d).val y :=
  div_pos (S.hnum y hy.1) (S.hden y ▸ mul_pos S.hκ (sub_pos.2 hy.2))

theorem d_neg (S : RatSys T r R Λ d b κ Z) {y : ℝ} (hy : b < y) : (r d).val y < 0 :=
  div_neg_of_pos_of_neg (S.hnum y ((S.hZ b S.hbZ).trans hy))
    (S.hden y ▸ mul_neg_of_pos_of_neg S.hκ (sub_neg.2 hy))

/-- In front of the first root the letters are a family in the sense of `MwordFamily`. -/
theorem family (S : RatSys T r R Λ d b κ Z) {B : ℝ} (hB : B ∈ Z) (hm : ∀ z ∈ Z, B ≤ z) :
    MwordFamily T B 0 (fun i => (r i).val) (fun i => (r i).val') (fun k y => (y + R k)⁻¹) Λ where
  zero := S.val_zero
  zero' := S.val_zero'
  pos i hi hl y hy := by
    by_cases e : i = d
    · exact e ▸ S.d_pos ⟨hy.1, hy.2.trans_le (hm b S.hbZ)⟩
    · exact S.val_pos hi hl e hy.1
  deriv i _ hl y hy := S.hasDerivAt hl hy.1 fun _ => (hy.2.trans_le (hm b S.hbZ)).ne
  cont i _ hl := RatLetter.val'_continuousOn fun y hy =>
    S.den_ne hl hy.1 fun _ => (hy.2.trans_le (hm b S.hbZ)).ne
  good k := by
    have hR' (h : 0 < k) : 0 < R k ∨ R k ≤ -B := (S.hR k h).imp_right fun h => by
      linarith [hm _ h]
    have hG := mwordGood_real (B := B) (r := R k)
      (k.eq_zero_or_pos.elim (fun h => .inl (h ▸ S.hR0.ge)) fun h => (hR' h).imp_left le_of_lt)
    exact ⟨fun hk t => by simp [hk, S.hR0], hG.cont, fun hk x hx => hG.bdd ((hR'
      (Nat.pos_of_ne_zero hk)).elim ne_of_gt fun h => by linarith [S.hZ B hB]) x hx⟩
  gap p hp y hy := S.gap y hy.1 (fun h => (hm y h).not_gt hy.2) p hp
  lim_zero := S.lim_zero
  lim_pos i hi hl := S.lim_pos i hl hi
  lead i hi hl := RatLetter.lead (S.lead i hl hi).1 (S.lead i hl hi).2.1 (S.lead i hl hi).2.2
  atom := by simp [S.atom]

/-- The derivative of the word `[d, x, l]`; the pair `(d, l)` need not be in the table. -/
theorem trip_hasDerivAt (S : RatSys T r R Λ d b κ Z) {x : ℕ} (h1 : PvOk T d [d, x])
    (h2 : PvOk T d [x, l]) (hxl : x ≠ l) (hl0 : l ≠ 0) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) :
    HasDerivAt (pvWords (fun i => (r i).val) d [d, x, l])
      (-gapValue T (fun k y => (y + R k)⁻¹) d x y * pvWords (fun i => (r i).val) d [x, l] y +
        (gapValue T (fun k y => (y + R k)⁻¹) d x y - gapValue T (fun k y => (y + R k)⁻¹) x l y) *
          pvWords (fun i => (r i).val) d [d, l] y +
        (gapValue T (fun k y => (y + R k)⁻¹) x l y - gapValue T (fun k y => (y + R k)⁻¹) l 0 y) *
          pvWords (fun i => (r i).val) d [d, x] y) y := by
  set K : ℕ → ℝ → ℝ := fun k y => (y + R k)⁻¹ with hK
  have hxd : x ≠ d := fun e => h1.2.2.1 (by simp [e])
  have hld : l ≠ d := fun e => h2.2.2.1 (by simp [e])
  have hx : x < T.lead.length := h1.1 x (by simp)
  have hl : l < T.lead.length := h2.1 l (by simp)
  have hT0 : 0 < T.lead.length := S.hd0.trans S.hdT
  have p1 := okWord_iff.1 h1.2.1
  have p2 := okWord_iff.1 h2.2.1
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at p1 p2
  have hopen := Z.finite_toSet.isClosed.isOpen_compl
  have hgap {i j : ℕ} (hij : i = j ∨ (findGap i j T.gaps).isSome = true) {t : ℝ} (ht : 0 < t)
      (htZ : t ∉ Z) : gapValue T K i j t * ((r i).val t - (r j).val t) =
        (r i).val' t - (r j).val' t :=
    gapValue_mul_of (K := K) (y := t) (c := fun i => (r i).val) (c' := fun i => (r i).val')
      (fun p hp => S.gap t ht htZ p hp) hij
  have hKc (U : Set ℝ) (hU : ∀ t ∈ U, 0 < t ∧ t ∉ Z) (k : ℕ) : ContinuousOn (K k) U := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht h => ?_
    obtain ⟨h1, h2⟩ := hU t ht
    rcases k.eq_zero_or_pos with rfl | hk
    · linarith [S.hR0]
    · exact (S.hR k hk).elim (fun _ => by linarith) fun _ =>
        h2 (by rwa [eq_neg_of_add_eq_zero_left h])
  have hgc (U : Set ℝ) (hU : ∀ t ∈ U, 0 < t ∧ t ∉ Z) (i j : ℕ) :
      ContinuousOn (gapValue T K i j) U :=
    continuousOn_list_sum _ fun k _ => continuousOn_const.mul (hKc U hU k.1)
  rcases lt_or_gt_of_ne fun e : y = b => hyZ (e ▸ S.hbZ) with hyb | hyb
  · set U := Ioo 0 b ∩ (Z : Set ℝ)ᶜ
    have hU (t) (ht : t ∈ U) : 0 < t ∧ t ∉ Z := ⟨ht.1.1, ht.2⟩
    have hyU : y ∈ U := ⟨⟨hy, hyb⟩, hyZ⟩
    have hUo : IsOpen U := isOpen_Ioo.inter hopen
    have e (w : List ℕ) (t : ℝ) (ht : t ∈ U) : pvWords (fun i => (r i).val) d w t =
        mwordInf (w.map fun i => (r i).val t) := ite_eq_right fun h => h.2.not_gt (S.d_pos ht.1)
    have hm : ∀ i ∈ 0 :: [d, x, l], i < T.lead.length := by simp [hx, hl, S.hdT, hT0]
    have H := mwordInf_hasDerivAt (o := 0) (w := [d, x, l]) (c := fun i => (r i).val)
      (c' := fun i => (r i).val') (g := gapValue T K) hUo (fun t _ => S.val_zero t)
      (fun i hi h0 t ht => if e : i = d then e ▸ S.d_pos ht.1 else S.val_pos
        (Nat.pos_of_ne_zero h0) (hm i (List.mem_cons_of_mem _ hi)) e ht.1.1)
      (fun i hi t ht => S.hasDerivAt (hm i hi) ht.1.1 fun _ => ht.1.2.ne)
      (fun i hi => RatLetter.val'_continuousOn fun t ht => S.den_ne (hm i hi) ht.1.1 fun _ =>
        ht.1.2.ne) (fun i _ j _ => hgc U hU i j) gapValue_symm (gapValue_self 0)
      (fun t ht => by simpa using ⟨hgap p1.1.1 (hU t ht).1 ht.2, hgap p2.1.1 (hU t ht).1 ht.2,
        by simpa using hgap p2.2.1 (hU t ht).1 ht.2⟩) hyU
    refine (H.congr_of_eventuallyEq (mem_of_superset (hUo.mem_nhds hyU) (e _))).congr_deriv ?_
    simp only [e _ y hyU, mwordVar, mwordGapSum, List.headD_cons, List.headD_nil]; ring
  · set U := Ioi b ∩ (Z : Set ℝ)ᶜ
    have hb := S.hZ b S.hbZ
    have hU (t) (ht : t ∈ U) : 0 < t ∧ t ∉ Z := ⟨hb.trans ht.1, ht.2⟩
    have hyU : y ∈ U := ⟨hyb, hyZ⟩
    set g : ℕ → ℕ → ℝ → ℝ := fun i j t => if (i = d ∧ j = l) ∨ (i = l ∧ j = d) then
      ((r i).val' t - (r j).val' t) / ((r i).val t - (r j).val t) else gapValue T K i j t with hg
    have g0 {i j : ℕ} (hi : i ≠ d) (hj : j ≠ d) : g i j = gapValue T K i j := by
      funext t; simp [hg, hi, hj]
    have hd0 := S.hd0.ne
    have hS : ∀ i ∈ [0, x, l], i ≠ d ∧ i < T.lead.length := by simp [hxd, hld, hd0, hx, hl, hT0]
    have hsym {i j : ℕ} (h : i = j ∨ (findGap i j T.gaps).isSome = true) {t : ℝ} (ht : t ∈ U) :
        gapValue T K j i t * ((r j).val t - (r i).val t) = (r j).val' t - (r i).val' t := by
      have := hgap h (hU t ht).1 ht.2
      rw [gapValue_symm]; linarith
    have hv {i : ℕ} (hi : i ∈ [0, x, l]) {t : ℝ} (ht : t ∈ U) : 0 ≤ (r i).val t := by
      rcases i.eq_zero_or_pos with rfl | h0
      · exact (S.val_zero t).ge
      · exact (S.val_pos h0 (hS i hi).2 (hS i hi).1 (hU t ht).1).le
    have hgd {i : ℕ} (hi : i ∈ [0, x, l]) {t : ℝ} (ht : t ∈ U)
        (h : g d i t * ((r d).val t - (r i).val t) = (r d).val' t - (r i).val' t) :
        g d i t = pvGap (fun i => (r i).val) (fun i => (r i).val') (fun y => -(r d).val y)
          (fun y => -(r d).val' y) i t := by
      have h3 := S.d_neg ht.1
      have h4 := hv hi ht
      rw [pvGap, eq_div_iff (by linarith)]; linarith
    have H := PvLetters.pvWords_hasDerivAt (c := fun i => (r i).val) (c' := fun i => (r i).val')
      (d := d) (S := [0, x, l]) (w := [d, x, l]) (g := g) (U := U)
      ⟨isOpen_Ioi.inter hopen, fun t ht => neg_pos.2 (S.d_neg ht.1), fun t ht =>
        (S.hasDerivAt S.hdT (hU t ht).1 fun _ => ne_of_gt ht.1).neg,
        (RatLetter.val'_continuousOn fun t ht => S.den_ne S.hdT (hU t ht).1 fun _ =>
          ne_of_gt ht.1).neg, S.val_zero, S.val_zero',
        fun i hi h0 t ht => S.val_pos (Nat.pos_of_ne_zero h0) (hS i hi).2 (hS i hi).1 (hU t ht).1,
        fun i hi t ht => S.hasDerivAt (hS i hi).2 (hU t ht).1 fun e => absurd e (hS i hi).1,
        fun i hi => RatLetter.val'_continuousOn fun t ht => S.den_ne (hS i hi).2 (hU t ht).1
          fun e => absurd e (hS i hi).1,
        fun i j t => ?_, fun i t => ?_,
        fun i hi j hj => g0 (hS i hi).1 (hS j hj).1 ▸ hgc U hU i j,
        fun i hi j hj t ht => ?_⟩
      (by simp) (by simp [hxd.symm, hld.symm, S.hd0.ne'])
      (.inr ⟨[x, l], rfl, le_rfl, by simp⟩) (fun _ i hi t ht => hgd hi ht ?_) hyU
    · refine H.congr_deriv ?_
      have e1 : g d x y = gapValue T K d x y := by simp [hg, hxl, hxd]
      simp only [mwordVar, mwordGapSum, List.headD_cons, List.headD_nil, e1, g0 hxd hld,
        g0 hld hd0]
      ring
    · simp only [hg]
      by_cases h : (i = d ∧ j = l) ∨ (i = l ∧ j = d)
      · rw [ite_eq_left h, ite_eq_left (h.symm.imp And.symm And.symm), ← neg_sub ((r j).val' t),
          ← neg_sub ((r j).val t), neg_div_neg_eq]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.symm.imp And.symm And.symm),
          gapValue_symm]
    · simp only [hg]
      rw [ite_eq_right (by rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact hld (by omega)), gapValue_self]
    · simp only [g0 (hS i hi).1 (hS j hj).1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      have t0 := (hU t ht).1
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · simp
      · exact hsym p1.2.1 ht
      · exact hsym p2.2.1 ht
      · exact hgap p1.2.1 t0 ht.2
      · simp
      · exact hgap p2.1.1 t0 ht.2
      · exact hgap p2.2.1 t0 ht.2
      · exact hsym p2.1.1 ht
      · simp
    · have t0 := (hU t ht).1
      have h4 := hv hi ht
      have h5 := S.d_neg ht.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [show g d 0 t = gapValue T K d 0 t by simp [hg, hd0, hl0.symm]]
        exact hgap p1.1.2 t0 ht.2
      · rw [show g d i t = gapValue T K d i t by simp [hg, hxl, hxd]]
        exact hgap p1.1.1 t0 ht.2
      · rw [show g d i t = ((r d).val' t - (r i).val' t) / ((r d).val t - (r i).val t) by
          simp [hg]]
        exact div_mul_cancel₀ _ (by linarith)

/-- The word `[d, x, l]` matches at the points of `Z`. -/
theorem trip_match (S : RatSys T r R Λ d b κ Z) {x : ℕ} (h1 : PvOk T d [d, x])
    (h2 : PvOk T d [x, l]) {z : ℝ} (hz : z ∈ Z) :
    MwordMatch z (pvWords (fun i => (r i).val) d [d, x, l]) := by
  have hxd : x ≠ d := fun e => h1.2.2.1 (by simp [e])
  have hld : l ≠ d := fun e => h2.2.2.1 (by simp [e])
  have hS : ∀ i ∈ [0, x, l], i ≠ d ∧ i < T.lead.length := by
    simp [hxd, hld, S.hd0.ne, h1.1 x (by simp), h2.1 l (by simp), S.hd0.trans S.hdT]
  have hz0 := S.hZ z hz
  have hp (i) (h : i ∈ [0, x, l]) (h0 : i ≠ 0) :=
    S.val_pos (Nat.pos_of_ne_zero h0) (hS i h).2 (hS i h).1 hz0
  have hD (i) (h : i ∈ [0, x, l]) := (S.hasDerivAt (hS i h).2 hz0 fun e =>
    absurd e (hS i h).1).differentiableAt
  have hdS : d ∉ [0, x, l] := fun h => (hS d h).1 rfl
  have hw : PvShape d [0, x, l] [d, x, l] := .inr ⟨[x, l], rfl, le_rfl, by simp⟩
  rcases lt_trichotomy z b with h | rfl | h
  · refine (mwordInf_match_of (o := 0) (e := fun i => (r i).val) (w := [d, x, l]) S.val_zero
      fun i hi h0 => ?_).congr (mem_of_superset (Ioo_mem_nhds hz0 h) fun y hy =>
        (ite_eq_right fun h => h.2.not_gt (S.d_pos hy)).symm)
    by_cases e : i = d
    · exact e ▸ ⟨S.d_pos ⟨hz0, h⟩, (S.hasDerivAt S.hdT hz0 fun _ => h.ne).differentiableAt⟩
    · have hi' : i ∈ [0, x, l] := List.mem_cons_of_mem _ ((List.mem_cons.1 hi).resolve_left e)
      exact ⟨hp i hi' h0, hD i hi'⟩
  · exact PvPole.pvWords_match ⟨S.val_zero, fun y => by rw [RatLetter.val, S.hden, ← div_div],
      (RatLetter.num_hasDerivAt z).differentiableAt.div_const κ, div_pos (S.hnum z hz0) S.hκ, hp,
      hD, hdS⟩ (by simp) hw
  · exact pvWords_match_of S.val_zero (S.d_neg h) (S.hasDerivAt S.hdT hz0 fun _ =>
      h.ne').differentiableAt hdS hp hD hw

/-- The words glued at the roots `Z`: value at `[]`, derivative, matching, value at `0`. -/
theorem glue (S : RatSys T r R Λ d b κ Z) (w : List ℕ) :
    (∀ y, mwordGlues 0 (Z.sort (· ≤ ·)) (([] : List ℕ).map R) y = 1) ∧
    (∀ k, ∀ y > 0, y ∉ Z → HasDerivAt (mwordGlues 0 (Z.sort (· ≤ ·)) ((k :: w).map R))
      ((y + R k)⁻¹ * mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R) y) y) ∧
    (∀ z ∈ Z, MwordMatch z (mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R))) ∧
    ∃ B ∈ Z, (∀ z ∈ Z, B ≤ z) ∧ ∀ y ∈ Ioo 0 B, mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R) y =
      mwordK (fun k y => (y + R k)⁻¹) 0 w y := by
  set L := Z.sort (· ≤ ·)
  have hmem (z : ℝ) : z ∈ L ↔ z ∈ Z := Finset.mem_sort _
  have hpw : (0 :: L).Pairwise (· < ·) := List.pairwise_cons.2 ⟨fun z hz =>
    S.hZ z ((hmem z).1 hz), ((Finset.pairwise_sort Z _).and
      (Finset.sort_nodup Z _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩
  have hlet (v : List ℕ) : ∀ c ∈ v.map R, GluesP 0 L c := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k _
    refine gluesP_of hpw ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · exact .inl S.hR0.ge
    · exact (S.hR k hk).imp le_of_lt fun h => ⟨_, (hmem _).2 h, by ring⟩
  have hC := gluesCont hpw
  obtain ⟨B, hB, hm⟩ : ∃ B ∈ Z, ∀ z ∈ Z, B ≤ z := Z.exists_min_image id ⟨b, S.hbZ⟩
  refine ⟨fun y => hC.nil y, fun k y hy hyZ => hC.deriv _ _ (hlet (k :: w)) y hy fun e =>
    hyZ ((hmem _).1 (by simpa using gluesE_sub e)), fun z hz => by
      simpa using gluesMatch hpw z ((hmem z).2 hz) _ (hlet w), B, hB, hm, fun y hy => ?_⟩
  obtain ⟨a, L', e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hmem B).2 hB))
  have ha : B ≤ a := hm a ((hmem a).1 (by rw [e]; exact List.mem_cons_self))
  rw [e, mwordGlues, mwordGlue,
    ite_eq_left_of_eq_true _ _ (eq_true (by linarith [hy.2] : y < a - 0))]
  refine (mwordK_eq_mword (c := R) (fun k _ => ⟨fun h => h ▸ S.hR0, fun h => ?_⟩)
    (fun _ _ _ => rfl) y).symm
  by_contra h0
  rcases S.hR k (Nat.pos_of_ne_zero h0) with h1 | h1
  · linarith
  · linarith [S.hZ _ h1]

/-- Products of glued words are sums over shuffles. -/
theorem glue_mul (S : RatSys T r R Λ d b κ Z) : ∀ u v : List ℕ, ∀ y > 0, y ∉ Z →
    mwordGlues 0 (Z.sort (· ≤ ·)) (u.map R) y * mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y =
      ((shuffle u v).map fun w => mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R) y).sum
  | [], v, y, _, _ => by simp [show mwordGlues 0 (Z.sort (· ≤ ·)) [] y = 1 from
      (S.glue []).1 y]
  | a :: u, [], y, _, _ => by simp [show mwordGlues 0 (Z.sort (· ≤ ·)) [] y = 1 from
      (S.glue []).1 y]
  | a :: u, k :: v, y, hy, hyZ => by
    obtain ⟨B, hB, hm, -⟩ := (S.glue []).2.2.2
    have h₀ := S.family hB hm
    have hB0 := S.hZ B hB
    have reg (w : List ℕ) : MwordReg (𝓝[>] 0) (mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R))
        (if w = [] then 1 else 0) := by
      obtain ⟨B', hB', hm', e⟩ := (S.glue w).2.2.2
      exact (mwordK_reg_zero hB0 fun a _ => h₀.good a).congr (by
        filter_upwards [Ioo_mem_nhdsGT (S.hZ B' hB')] with t ht using (e t ht).symm)
    have sum (a : ℕ) (L : List (List ℕ)) (t : ℝ) (ht : 0 < t) (htZ : t ∉ Z) :
        HasDerivAt (fun t => (L.map fun w => mwordGlues 0 (Z.sort (· ≤ ·)) ((a :: w).map R) t).sum)
          ((t + R a)⁻¹ * (L.map fun w => mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R) t).sum) t := by
      induction L with
      | nil => simpa using hasDerivAt_const t (0 : ℝ)
      | cons w L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (((S.glue w).2.1 a t ht htZ).add ih).congr_deriv (by ring)
    refine eq_of_match (A := 0) (D := fun y => (y + R a)⁻¹ * mwordGlues 0 (Z.sort (· ≤ ·))
      (u.map R) y * mwordGlues 0 (Z.sort (· ≤ ·)) ((k :: v).map R) y + mwordGlues 0
        (Z.sort (· ≤ ·)) ((a :: u).map R) y * ((y + R k)⁻¹ * mwordGlues 0 (Z.sort (· ≤ ·))
          (v.map R) y)) (F := fun y => mwordGlues 0 (Z.sort (· ≤ ·)) ((a :: u).map R) y *
            mwordGlues 0 (Z.sort (· ≤ ·)) ((k :: v).map R) y) (G := fun y =>
      ((shuffle (a :: u) (k :: v)).map fun w => mwordGlues 0 (Z.sort (· ≤ ·)) (w.map R) y).sum)
      S.hZ (fun t ht htZ => ((S.glue u).2.1 a t ht htZ).mul ((S.glue v).2.1 k t ht htZ))
      (fun t ht htZ => ?_) (fun z hz => ((S.glue _).2.2.1 z hz).mul ((S.glue _).2.2.1 z hz))
      (fun z hz => mwordMatch_sum _ fun w _ => (S.glue w).2.2.1 z hz)
      (by simpa using (reg (a :: u)).mul (reg (k :: v))) ?_ hy hyZ
    · have h1 := sum a (shuffle u (k :: v)) t ht htZ
      have h2 := sum k (shuffle (a :: u) v) t ht htZ
      rw [← glue_mul S u (k :: v) t ht htZ] at h1
      rw [← glue_mul S (a :: u) v t ht htZ] at h2
      refine ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp only [shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, Pi.add_apply]
    · have h := mwordReg_sum (shuffle (a :: u) (k :: v)) fun w _ => reg w
      rwa [List.sum_eq_zero fun x hx => ?_] at h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right fun h1 => ?_
      have := length_of_mem_shuffle hw
      simp [h1] at this
termination_by u v => u.length + v.length

/-- **Fibration of a sum of words `[d, x, l]`** without the pair `(d, l)` in the table. The
condition `hX` says that the word `[d, l]` cancels in the derivative of the sum. -/
theorem group (S : RatSys T r R Λ d b κ Z) (hl0 : l ≠ 0) {X : List (ℤ × ℕ)}
    (hX : MwordSum.equal (skipKer T d l X) [] = true)
    (hW : ∀ p ∈ X, PvOk T d [d, p.2] ∧ PvOk T d [p.2, l] ∧ p.2 ≠ l) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ Z) : (X.map fun p => (p.1 : ℝ) * pvWords (fun i => (r i).val) d [d, p.2, l] y).sum =
      (X.map fun p => (p.1 : ℝ) * (fibSkip T d l [d, p.2, l]).value 0 Λ fun v =>
        mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y).sum := by
  obtain ⟨B, hB, hm, -⟩ := (S.glue []).2.2.2
  have h₀ := S.family hB hm
  have hB0 := S.hZ B hB
  set K : ℕ → ℝ → ℝ := fun k y => (y + R k)⁻¹
  set G : List ℕ → ℝ → ℝ := fun v y => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y with hG
  set F : List ℕ → MwordSum := fun u => if u = [d, l] then [] else T.fib 2 u with hF
  set A : List ℕ → ℝ := fun w => (limit T T.scales w).value 0 Λ fun w => if w = [] then 1 else 0
  have hTs := S.hT
  simp only [ok, Bool.and_eq_true] at hTs
  have hscale {w : List ℕ} (hw : ∀ i ∈ w, i < T.lead.length) (i : ℕ) (hi : i ∈ w) :
      i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ T.scales := by
    rcases i with - | i
    · exact Or.inl rfl
    · have h2 := hw _ hi
      refine Or.inr ⟨⟨i.succ_pos, h2⟩, ?_⟩
      have h3 : T.leadOf (i + 1) = T.lead.tail[i]'(by simp; omega) := by
        simp [leadOf, List.getElem?_eq_getElem h2]
      simpa using List.all_eq_true.1 hTs.1.1.2 _ (h3 ▸ List.getElem_mem _)
  have hlen (p) (hp : p ∈ X) : ∀ i ∈ [d, p.2, l], i < T.lead.length := by
    obtain ⟨h1, h2, -⟩ := hW p hp
    simpa using ⟨S.hdT, h2.1 _ (by simp), h2.1 _ (by simp)⟩
  have hlim {Y : List ℕ → ℝ} (hY : Mult Y) {w : List ℕ} (hw : ∀ i ∈ w, i < T.lead.length) :=
    h₀.limit_reg hB0 S.hT hY (of_decide_eq_true hTs.1.2) (hscale hw)
  -- the value of the right side
  have hval (p) (hp : p ∈ X) {t : ℝ} (ht : 0 < t) (htZ : t ∉ Z) :
      (fibSkip T d l [d, p.2, l]).value 0 Λ (G · t) = A [d, p.2, l] +
        (deletions T F none [] [d, p.2, l]).value 0 Λ (G · t) := by
    rw [fibSkip, collect_value, value_append]
    exact congrArg (· + _) ((hlim ⟨(S.glue []).1 t, fun u v => S.glue_mul u v t ht htZ⟩
      (hlen p hp)).unique_zero (hlim mword_mult_zero (hlen p hp)))
  refine Eq.trans ?_ (congrArg List.sum (List.map_congr_left fun p hp =>
    congrArg ((p.1 : ℝ) * ·) (hval p hp hy hyZ))).symm
  have near {t : ℝ} (ht : 0 < t) (htZ : t ∉ Z) :
      ∃ b' B', MwordBehind T b' B' (fun i => (r i).val) (fun i => (r i).val') K G ∧
        t ∈ Ioo b' B' := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (((Z.finite_toSet.isClosed.isOpen_compl).inter
      isOpen_Ioi).mem_nhds (show t ∈ (Z : Set ℝ)ᶜ ∩ Ioi 0 from ⟨htZ, ht⟩))
    have hU (x) (h1 : t - ε / 2 ≤ x) (h2 : x < t + ε / 2) : 0 < x ∧ x ∉ Z := by
      have := hb (show x ∈ Metric.ball t ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨this.2, this.1⟩
    refine ⟨t - ε / 2, t + ε / 2, ⟨fun k => ?_, fun p hp x hx => S.gap x (hU x hx.1.le hx.2).1
      (hU x hx.1.le hx.2).2 p hp, (S.glue []).1, fun k w x hx => (S.glue w).2.1 k x
        (hU x hx.1.le hx.2).1 (hU x hx.1.le hx.2).2, fun w => ?_⟩, by constructor <;> linarith⟩
    · refine ContinuousOn.inv₀ (by fun_prop) fun x hx h => ?_
      obtain ⟨h1, h2⟩ := hU x hx.1.le hx.2
      rcases k.eq_zero_or_pos with rfl | hk
      · linarith [S.hR0]
      · exact (S.hR k hk).elim (fun _ => by linarith) fun _ =>
          h2 (by rwa [eq_neg_of_add_eq_zero_left h])
    · obtain ⟨h1, h2⟩ := hU _ le_rfl (by linarith)
      refine mwordMatch_diff ?_
      cases w with
      | nil =>
        exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq (.of_forall (S.glue []).1)
      | cons k w => exact ((S.glue w).2.1 k _ h1 h2).differentiableAt
  have hsub {p} (hp : p ∈ X) {t : ℝ} (ht : 0 < t) (htZ : t ∉ Z) :
      (F [p.2, l]).value 0 Λ (G · t) = pvWords (fun i => (r i).val) d [p.2, l] t ∧
      (F [d, p.2]).value 0 Λ (G · t) = pvWords (fun i => (r i).val) d [d, p.2] t ∧
      (F [d, l]).value 0 Λ (G · t) = 0 := by
    obtain ⟨h1, h2, h3⟩ := hW p hp
    have h4 : p.2 ≠ d := fun e => h1.2.2.1 (by simp [e])
    refine ⟨?_, ?_, by simp [hF]⟩
    · rw [S.fib ht htZ h2]; simp [hF, h4]; rfl
    · rw [S.fib ht htZ h1]; simp [hF, h3]; rfl
  refine eq_of_match (Z := Z) (F := fun y => (X.map fun p => (p.1 : ℝ) *
      pvWords (fun i => (r i).val) d [d, p.2, l] y).sum)
    (G := fun y => (X.map fun p => (p.1 : ℝ) * (A [d, p.2, l] +
      (deletions T F none [] [d, p.2, l]).value 0 Λ (G · y))).sum)
    (D := fun y => (X.map fun p => (p.1 : ℝ) *
      mwordVar (fun i j => gapValue T K i j y) 0 (fun u => (F u).value 0 Λ (G · y))
        [d, p.2, l]).sum) (A := (X.map fun p => (p.1 : ℝ) * A [d, p.2, l]).sum) S.hZ
    (fun t ht htZ => ?_) (fun t ht htZ => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_ hy hyZ
  · refine (list_hasDerivAt X fun p hp => ((S.trip_hasDerivAt (hW p hp).1 (hW p hp).2.1
      (hW p hp).2.2 hl0 ht htZ).const_mul (p.1 : ℝ))).congr_deriv ?_
    have h0 := congrArg (· * pvWords (fun i => (r i).val) d [d, l] t) (skipKer_value (K := K) hX t)
    simp only [zero_mul, ← List.sum_map_mul_right] at h0
    refine Eq.trans ?_ ((List.sum_map_add ..).trans ((congrArg (_ + ·) h0).trans (add_zero _)))
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨h1, h2, h3⟩ := hsub hp ht htZ
    simp only [mwordVar, mwordGapSum, List.headD_cons, List.headD_nil, h1, h2, h3, K]
    ring
  · obtain ⟨b', B', h, h'⟩ := near ht htZ
    refine list_hasDerivAt X fun p hp => (((h.value_hasDerivAt (s := 0) (Λ := Λ) h'
      (deletions T F none [] [d, p.2, l])).const_add (A [d, p.2, l])).congr_deriv ?_).const_mul _
    exact MwordBehind.deletions_value _ _ _
  · exact mwordMatch_sum _ fun p hp => (mwordMatch_const _ _).mul
      (S.trip_match (hW p hp).1 (hW p hp).2.1 hz)
  · exact mwordMatch_sum _ fun p hp => (mwordMatch_const _ _).mul ((mwordMatch_const _ _).add
      (mwordMatch_sum _ fun q _ => (mwordMatch_const _ _).mul (((S.glue _).2.2.1 z hz).mul
        (mwordMatch_const _ _))))
  · refine mwordReg_sum _ fun p hp => ((hlim mword_mult_zero (hlen p hp)).congr ?_).const_mul _
    filter_upwards [Ioo_mem_nhdsGT (S.hZ b S.hbZ)] with t ht
    exact (ite_eq_right fun h => h.2.not_gt (S.d_pos ht)).symm
  · refine mwordReg_sum _ fun p hp => MwordReg.const_mul ?_ _
    have h := h₀.value_reg hB0 (deletions T F none [] [d, p.2, l])
    rw [deletions_zero] at h
    have h2 := (mwordReg_const (𝓝[>] 0) (A [d, p.2, l])).add h
    rw [add_zero] at h2
    refine h2.congr ?_
    filter_upwards [Ioo_mem_nhdsGT hB0] with t ht
    refine congrArg (A [d, p.2, l] + ·) (congrArg List.sum (List.map_congr_left fun q _ => ?_))
    obtain ⟨B', hB', hm', e⟩ := (S.glue (q.1.headD [])).2.2.2
    rw [keyValue, keyValue]
    simp only [hG]
    rw [e t ⟨ht.1, ht.2.trans_le (hm B' hB')⟩]

end RatSys


/-- A word at infinity with the letters of `T`, as a sum of words glued at the roots `Z`; for a word
`[d, x, l]` with a pair outside the table the deletion that gives `[d, l]` is left out. -/
noncomputable def groupV (T : MwordTable) (R Λ : ℕ → ℝ) (Z : Finset ℝ) (d l : ℕ) (w : List ℕ)
    (y : ℝ) : ℝ :=
  (if okWord T w then T.fib w.length w else fibSkip T d l w).value 0 Λ fun v =>
    mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y

namespace RatSys

variable {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d l : ℕ} {b κ : ℝ} {Z : Finset ℝ}

theorem groupV_eq (S : RatSys T r R Λ d b κ Z) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) {w : List ℕ}
    (hw : PvOk T d w) : pvWords (fun i => (r i).val) d w y = groupV T R Λ Z d l w y := by
  rw [S.fib hy hyZ hw, groupV, ite_eq_left (okWord_iff.2 ((okWord_iff.1 hw.2.1).sublist
    (List.sublist_append_left w [0])))]

/-- **The integral over `t` of a term** with a pair `(d, l)` outside the table, as `term_value`.
The words are `W` and `[x, l]` with the coefficients `k` for `(k, x)` in `X`; here `T'` is any table
that has all pairs, its entries are not used. -/
theorem term_value (S : RatSys T r R Λ d b κ Z) (hl0 : l ≠ 0) {T' : MwordTable}
    (hT' : T'.lead.length = T.lead.length) {X : List (ℤ × ℕ)}
    (hX : MwordSum.equal (skipKer T d l X) [] = true) {W L : List (List ℕ)}
    (hL : L = W ++ X.map fun p => [p.2, l]) {e m : ℕ}
    (hLT : ∀ w ∈ L, PvOk T' d (e :: w) ∧ PvOk T' d (d :: w) ∧ PvOk T' d (m :: w))
    (hWT : ∀ w ∈ W, PvOk T d (e :: w) ∧ PvOk T d (d :: w) ∧ PvOk T d (m :: w))
    (hXT : ∀ p ∈ X, PvOk T d [e, p.2, l] ∧ PvOk T d [m, p.2, l] ∧ PvOk T d [d, p.2] ∧ p.2 ≠ l ∧
      okWord T [d, p.2, l] = false) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) (A₁ A₂ B₁ B₂ : ℝ)
    (k : List ℕ → ℝ) (hk : ∀ p ∈ X, k [p.2, l] = p.1) (he : (r e).val y = 1) (hed : e ≠ d)
    (hm : 0 < (r m).val y) (hmd : m ≠ d)
    (hmW : ∀ w ∈ L, ∀ x ∈ w.head?, (r x).val y ≠ (r m).val y)
    (hA : (r d).val y < 0 → (L.map fun w => k w * pvCorr (-(r d).val y)
      (w.map fun i => (r i).val y)).sum = 0) :
    HasPVFP (fun t => t * (A₁ * (t + 1)⁻¹ + A₂ * (t + (r d).val y)⁻¹ + B₁ * (t + (r m).val y)⁻¹ +
      B₂ * ((t + (r m).val y) ^ 2)⁻¹) * (L.map fun w => k w *
        mword (w.map fun i => (r i).val y) t).sum) |(r d).val y|
      (L.map fun w => k w * (A₁ * groupV T R Λ Z d l (e :: w) y +
        A₂ * groupV T R Λ Z d l (d :: w) y + B₁ * groupV T R Λ Z d l (m :: w) y +
          B₂ * if w = [] then ((r m).val y)⁻¹ else
            (groupV T R Λ Z d l w y - groupV T R Λ Z d l (m :: w.tail) y) /
              ((r m).val y - (r (w.headD 0)).val y))).sum := by
  have hdy : (r d).val y ≠ 0 := by
    rcases lt_or_gt_of_ne fun e : y = b => hyZ (e ▸ S.hbZ) with h | h
    exacts [(S.d_pos ⟨hy, h⟩).ne', (S.d_neg h).ne]
  have H := QED.ThreeLoopE.term_value (T := T') (c := fun i => (r i).val) (d := d) (e := e)
    (m := m) (y := y) (V := fun w => pvWords (fun i => (r i).val) d w y) (fun _ _ => rfl)
    A₁ A₂ B₁ B₂ k L hLT (fun i hi h => ?_) hdy he hed hm hmd hmW hA
  · refine Eq.mp (congrArg _ ?_) H
    have ok {w : List ℕ} (h : PvOk T d w) := S.groupV_eq (l := l) hy hyZ h
    have rest {w : List ℕ} (h1 : PvOk T d (m :: w)) :
        (if w = [] then ((r m).val y)⁻¹ else (pvWords (fun i => (r i).val) d w y -
          pvWords (fun i => (r i).val) d (m :: w.tail) y) / ((r m).val y - (r (w.headD 0)).val y)) =
        if w = [] then ((r m).val y)⁻¹ else (groupV T R Λ Z d l w y -
          groupV T R Λ Z d l (m :: w.tail) y) / ((r m).val y - (r (w.headD 0)).val y) := by
      rw [ok (h1.sublist (List.sublist_cons_self m w)),
        ok (h1.sublist ((List.tail_sublist w).cons_cons m))]
    subst hL
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun w hw => ?_)) ?_
    · obtain ⟨h1, h2, h3⟩ := hWT w hw
      simp only [rest h3, ok h1, ok h2, ok h3]
    · have hG := congrArg (A₂ * ·) (S.group hl0 hX (fun p hp => ⟨(hXT p hp).2.2.1,
        (hXT p hp).1.sublist (List.sublist_cons_self _ _), (hXT p hp).2.2.2.1⟩) hy hyZ)
      simp only [← List.sum_map_mul_left] at hG
      rw [List.map_map, List.map_map]
      have split (f g h : ℤ × ℕ → ℝ) (hf : ∀ p ∈ X, f p = g p + h p) :
          (X.map f).sum = (X.map g).sum + (X.map h).sum := by
        rw [← List.sum_map_add, List.map_congr_left hf]
      rw [split _ (fun p => (p.1 : ℝ) * (A₁ * groupV T R Λ Z d l [e, p.2, l] y +
          B₁ * groupV T R Λ Z d l [m, p.2, l] y + B₂ * ((groupV T R Λ Z d l [p.2, l] y -
            groupV T R Λ Z d l [m, l] y) / ((r m).val y - (r p.2).val y)))) _ (fun p hp => ?_), hG,
        ← split _ _ _ fun p hp => ?_]
      · simp only [Function.comp_apply, hk p hp, List.cons_ne_nil, ite_false,
          List.tail_cons, List.headD_cons]
        rw [show groupV T R Λ Z d l [d, p.2, l] y = _ from by
          rw [groupV, ite_eq_right (by simp [(hXT p hp).2.2.2.2])]]
        ring
      · obtain ⟨h1, h2, -⟩ := hXT p hp
        have h3 := rest h2
        simp only [List.cons_ne_nil, ite_false, List.tail_cons, List.headD_cons] at h3
        simp only [Function.comp_apply, hk p hp, ok h1, ok h2, List.cons_ne_nil, ite_false,
          List.tail_cons, List.headD_cons, h3]
        ring
  · rcases i.eq_zero_or_pos with rfl | h0
    · exact (S.val_zero y).ge
    · exact (S.val_pos h0 (hT' ▸ hi) h hy).le

end RatSys

end QED.ThreeLoopE
