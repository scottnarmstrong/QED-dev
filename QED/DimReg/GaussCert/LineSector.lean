/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Check
public import QED.DimReg.GaussLineZero
public import QED.DimReg.LineCheck
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Families of lines on the mass shell

A sector `P.sec k` of a problem with the external square `-1` is a family: its first `N` variables
are lines, the others are numerators. The parameter `t` is the constant of the massive lines.

* `Prob.shell_of_check`, `Prob.Shell.fine`: **every label of the family has a value**, from one
  check with integers. It holds for all `t` above the number `c / D` of the check;
* `Prob.val_zero`: **the labels with the value `0`**. A pair `(p, s)` of bit masks says that the
  lines outside `p` have powers at most `0`; `s` is a set of photons that splits off from the
  other lines of `p`, or `0` if the lines `p` do not span the loop momenta. The check needs only
  the list of the bases of the family.
-/

@[expose] public section

open Matrix Finset QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-- The line of a table that belongs to a variable: the constant at `t = c / D`, times `D`. The
mark is for lines without the external momentum whose constant is positive and does not depend on
`t`. -/
def Var.row (L : ℕ) (c D : ℤ) (w : Var) : Row where
  a := w.a * D + w.b * c
  p := w.u.getD L 0
  k := (List.range L).map fun j => w.u.getD j 0
  s := decide (w.b = 0) && (decide (w.u.getD L 0 = 0) && !decide (w.a = 0))

/-- The lines of a sector as a table. -/
def Sec.tab (S : Sec) (L : ℕ) (c D : ℤ) (i : Fin S.N) : Row := (S.var i).row L c D

/-- A line on the mass shell, or a line without the external momentum. -/
def Var.onShell (w : Var) (L : ℕ) : Bool :=
  w.isLine L && (decide (w.u.getD L 0 = 0) ||
    (decide (w.b = 0) && decide (w.a = w.u.getD L 0 * w.u.getD L 0)))

/-- **The check of a family**: the kinds of the lines, the base `b`, and the signs. -/
def Prob.shellOk (P : Prob) (k : ℕ) (c D : ℤ) (b : List ℕ) : Bool :=
  decide (P.s₀ = -1) && (decide (P.s₁ = 0) && (decide (0 < D) && (decide (0 ≤ c) &&
    (((List.range (P.sec k).N).all fun i => ((P.sec k).var i).onShell P.L) &&
      (decide (b.length = P.L) && (b.all (fun i => decide (i < (P.sec k).N)) &&
        (!isZ (detL P.L (b.map fun i => (((P.sec k).var i).row P.L c D).k)) &&
          checkAll P.L D [] (P.L + 1) (List.ofFn ((P.sec k).tab P.L c D)))))))))

variable {S : Sec} {P : Prob} {L k : ℕ} {c D : ℤ} {d t : ℝ}

theorem length_tab (S : Sec) (L : ℕ) (c D : ℤ) (i : Fin S.N) : (S.tab L c D i).k.length = L := by
  simp [Sec.tab, Var.row]

theorem rowU_tab (i : Fin S.N) : rowU L (S.tab L c D) i = (S.var i).vec L := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [rowU, Fin.snoc_last]
    rfl
  · rw [rowU, Fin.snoc_castSucc]
    simp [Sec.tab, Var.row, Var.vec, List.getD_eq_getElem?_getD]

/-- What the check says about the lines. -/
structure Sec.Shell (S : Sec) (L : ℕ) : Prop where
  line : ∀ i : Fin S.N, (S.var i).isLine L = true
  kind : ∀ i : Fin S.N, (S.var i).u.getD L 0 = 0 ∨
    (S.var i).b = 0 ∧ (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0

theorem Sec.Shell.onShell (h : S.Shell L) (ht : 0 ≤ t) :
    OnShell (fun i : Fin S.N => (S.var i).vec L) fun i => (S.form L t).m (S.lines i) := by
  refine ⟨fun i h0 => ?_, fun i => ?_⟩
  · have h1 := h.line i
    simp only [Var.isLine, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at h1
    obtain ⟨-, -, -, j, hj, h1⟩ := h1
    have h2 := congrFun h0 ⟨j, hj⟩
    simp only [loopPart, Var.vec, Pi.zero_apply, Fin.val_castSucc, Int.cast_eq_zero] at h2
    exact h1 h2
  · have h1 := h.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2 : (S.form L t).m (S.lines i) = (S.var i).a + (S.var i).b * t := rfl
    rw [h2]
    simp only [Var.vec, Fin.val_last]
    rcases h.kind i with h3 | ⟨h3, h4⟩
    · refine .inl ⟨by rw [h3, Int.cast_zero], ?_⟩
      have h5 : (0 : ℝ) ≤ (S.var i).a := by exact_mod_cast h1.2.1
      have h6 : (0 : ℝ) ≤ (S.var i).b := by exact_mod_cast h1.2.2.1
      positivity
    · refine .inr ?_
      rw [h3, h4]
      push_cast
      ring

theorem Sec.Shell.form_eq (h : S.Shell L) (i : Fin S.N) :
    (S.form L t).B (S.lines i) = vecMulVec ((S.var i).vec L) ((S.var i).vec L) :=
  Sec.form_line (h := S.lines i) (h.line i)

/-- The parts of the check. -/
structure Prob.Shell (P : Prob) (k : ℕ) (c D : ℤ) : Prop where
  sq : ∀ t, P.sq t = -1
  den : 0 < D
  num : 0 ≤ c
  shell : (P.sec k).Shell P.L
  base : ∃ b, IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b
  signs : checkAll P.L D [] (P.L + 1) (List.ofFn ((P.sec k).tab P.L c D)) = true

theorem Prob.shell_of_check {b : List ℕ} (h : P.shellOk k c D b = true) : P.Shell k c D := by
  simp only [Prob.shellOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', isZ_eq, decide_eq_false_iff_not] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hs : (P.sec k).Shell P.L := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals
      have h := h5 i i.2
      simp only [Var.onShell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    · exact h.1
    · exact h.2
  refine ⟨fun t => by simp [Prob.sq, h1, h2], h3, h4, hs, ?_, h9⟩
  let b' : Fin P.L → Fin (P.sec k).N := fun j =>
    ⟨b[(j : ℕ)]'(by rw [h6]; exact j.2), h7 _ (List.getElem_mem _)⟩
  have hb : minorZ P.L ((P.sec k).tab P.L c D) b' ≠ 0 := by
    have h10 : (List.ofFn fun j => ((P.sec k).tab P.L c D (b' j)).k) =
        b.map fun i => (((P.sec k).var i).row P.L c D).k := by
      refine List.ext_getElem (by simp [h6]) fun j _ _ => ?_
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
    rw [minorZ, h10]
    exact h8
  have h11 := isBase_rowU (length_tab (P.sec k) P.L c D) hb
  rw [funext rowU_tab] at h11
  exact ⟨b', h11⟩

/-- The value `c / D` is not negative. -/
theorem Prob.Shell.nonneg (h : P.Shell k c D) (ht : (c : ℝ) / D < t) : 0 ≤ t :=
  (div_nonneg (by exact_mod_cast h.num) (by exact_mod_cast h.den.le)).trans ht.le

/-- The condition on the signs for all `t` above `c / D`. -/
theorem Prob.Shell.signs_of (h : P.Shell k c D) (ht : (c : ℝ) / D < t) :
    Signs (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L)
      fun i => ((P.sec k).form P.L t).m ((P.sec k).lines i) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast h.den
  have hval (i : Fin (P.sec k).N) : ((((P.sec k).tab P.L c D i).a : ℤ) : ℝ) / D =
      ((P.sec k).var i).a + ((P.sec k).var i).b * (c / D) := by
    simp only [Sec.tab, Var.row]
    push_cast
    field_simp
  have hm (i : Fin (P.sec k).N) : ((P.sec k).form P.L t).m ((P.sec k).lines i) =
      ((P.sec k).var i).a + ((P.sec k).var i).b * t := rfl
  have hb (i : Fin (P.sec k).N) : (0 : ℝ) ≤ ((P.sec k).var i).b := by
    have h1 := h.shell.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact_mod_cast h1.2.2.1
  have h1 := signs_of_check h.den (length_tab (P.sec k) P.L c D) h.signs
    (m := fun i => ((P.sec k).form P.L t).m ((P.sec k).lines i))
    (fun i => by
      rw [hval, hm]
      have := mul_le_mul_of_nonneg_left ht.le (hb i)
      linarith)
    fun i hp hpos => by
      rw [hval, hm]
      rw [hm] at hpos
      rcases (hb i).eq_or_lt with h2 | h2
      · refine .inl ?_
        rw [← h2, zero_mul, add_zero] at hpos
        simp only [Sec.tab, Var.row, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨by exact_mod_cast h2.symm, hp, by exact_mod_cast hpos.ne'⟩
      · refine .inr ?_
        have := mul_lt_mul_of_pos_left ht h2
        linarith
  rwa [funext rowU_tab] at h1

/-- **Every label of the family has a value**, for irrational `d` and all `t` above `c / D`. -/
theorem Prob.Shell.fine (h : P.Shell k c D) (hd : Irr d) (ht : (c : ℝ) / D < t) :
    P.Fine d t k := by
  have ho := h.shell.onShell (h.nonneg ht)
  have hE := (P.sec k).form_symm P.L t
  have hB := h.shell.form_eq (t := t)
  refine ⟨ho.lines hE hB h.base _, ?_⟩
  rw [h.sq t]
  exact ho.valued hd (h.signs_of ht) hE hB h.base

/-! ### Labels with the value zero -/

/-- The bases of a table: `pre` are the loop parts and `is` the numbers of the chosen lines. -/
def basesL (L : ℕ) : List (List ℤ) → List ℕ → ℕ → List (ℕ × List ℤ) → List (List ℕ)
  | pre, is, 0, _ => bif isZ (detL L pre) then [] else [is]
  | _, _, _ + 1, [] => []
  | pre, is, n + 1, r :: l =>
    basesL L (pre ++ [r.2]) (is ++ [r.1]) n l ++ basesL L pre is (n + 1) l

theorem mem_basesL {l : List (ℕ × List ℤ)} : ∀ {pre : List (List ℤ)} {is : List ℕ} {n : ℕ}
    (l' : List (ℕ × List ℤ)), l'.Sublist l → l'.length = n →
      detL L (pre ++ l'.map Prod.snd) ≠ 0 →
        is ++ l'.map Prod.fst ∈ basesL L pre is n l := by
  have h0 (pre : List (List ℤ)) (is : List ℕ) (l : List (ℕ × List ℤ)) (h : detL L pre ≠ 0) :
      is ∈ basesL L pre is 0 l := by
    have h1 : isZ (detL L pre) = false := by rw [isZ_eq, decide_eq_false h]
    cases l <;> simp [basesL, h1]
  induction l with
  | nil =>
    intro pre is n l' hl hn hd
    rw [List.sublist_nil] at hl
    subst hl
    subst hn
    simp only [List.map_nil, List.append_nil] at hd ⊢
    exact h0 _ _ _ hd
  | cons r l ih =>
    intro pre is n l' hl hn hd
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff] at hn
      subst hn
      simp only [List.map_nil, List.append_nil] at hd ⊢
      exact h0 _ _ _ hd
    | succ n =>
      rw [basesL, List.mem_append]
      cases hl with
      | cons _ hl => exact .inr (ih l' hl hn hd)
      | cons_cons _ hl =>
        rename_i l'
        refine .inl ?_
        have h1 := ih (pre := pre ++ [r.2]) (is := is ++ [r.1]) l' hl (by simpa using hn)
          (by simpa using hd)
        simpa using h1

/-- The bases of a family. -/
def Prob.bases (P : Prob) (k : ℕ) : List (List ℕ) :=
  basesL P.L [] [] P.L ((List.range (P.sec k).N).map fun i =>
    (i, (List.range P.L).map fun j => ((P.sec k).var i).u.getD j 0))

/-- The number of the lines of a mask in a list. -/
def cntM (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => bif Nat.testBit s i then Nat.succ (cntM s l) else cntM s l

/-- **The check of one pair of masks**: the lines `s` are photons, and each base in `p` contains
the same number `r ≠ 0` of them; for `s = 0` there is no base in `p`. -/
def zeroPair (bs : List (List ℕ)) (ph : ℕ) (z : ℕ × ℕ) : Bool :=
  let l := bs.filter fun b => b.all (Nat.testBit z.1)
  match l with
  | [] => true
  | b :: l => Nat.beq (Nat.land z.2 ph) z.2 && (!Nat.beq (cntM z.2 b) 0 &&
      l.all fun b' => Nat.beq (cntM z.2 b') (cntM z.2 b))

/-- The mask of the photons. -/
def Sec.phot (S : Sec) (L : ℕ) : ℕ :=
  ((List.range S.N).map fun i =>
    bif decide ((S.var i).u.getD L 0 = 0) && (decide ((S.var i).a = 0) && decide ((S.var i).b = 0))
      then 2 ^ i else 0).foldr Nat.lor 0

/-- **The check of the labels with the value zero.** -/
def Prob.zerosOk (P : Prob) (k : ℕ) (zs : List (ℕ × ℕ)) : Bool :=
  let bs := P.bases k
  let ph := (P.sec k).phot P.L
  zs.all (zeroPair bs ph)

theorem phot_spec {i : ℕ} (h : ((S.phot L).testBit i) = true) :
    (S.var i).u.getD L 0 = 0 ∧ (S.var i).a = 0 ∧ (S.var i).b = 0 := by
  rw [Sec.phot] at h
  generalize List.range S.N = l at h
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.map_cons, List.foldr_cons] at h
    change ((_ ||| _ : ℕ).testBit i) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    refine h.elim (fun h => ?_) ih
    cases hc : decide ((S.var j).u.getD L 0 = 0) &&
        (decide ((S.var j).a = 0) && decide ((S.var j).b = 0)) with
    | false =>
      rw [hc] at h
      exact absurd h (by rw [Bool.cond_false, Nat.zero_testBit]; exact Bool.false_ne_true)
    | true =>
      rw [hc] at h
      have h1 : j = i := by
        have h2 : (2 ^ j).testBit i = true := h
        rwa [Nat.testBit_two_pow, decide_eq_true_eq] at h2
      subst h1
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc

theorem cntM_ofFn {M N : ℕ} (s : ℕ) (q : Fin M → Fin N) :
    cntM s (List.ofFn fun k => (q k : ℕ)) =
      cnt q (univ.filter fun i : Fin N => s.testBit i = true) := by
  rw [cnt_eq_sum]
  induction M with
  | zero => simp [cntM]
  | succ M ih =>
    rw [List.ofFn_succ, cntM, ih, Fin.sum_univ_succ]
    cases h : s.testBit (q 0) <;> simp [h, add_comm]

/-- Each base is a permutation of a list of the bases of the family. -/
theorem exists_mem_bases {b : Fin P.L → Fin (P.sec k).N}
    (hb : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b) :
    ∃ σ : Equiv.Perm (Fin P.L), (List.ofFn fun j => ((b (σ j) : Fin _) : ℕ)) ∈ P.bases k := by
  have hinj : Function.Injective b := fun i j h => by
    by_contra hij
    exact hb (det_zero_of_row_eq hij (by funext c; simp [h]))
  refine ⟨Tuple.sort b, ?_⟩
  have hσ : StrictMono (b ∘ Tuple.sort b) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hinj.comp (Tuple.sort b).injective)
  let e (i : Fin (P.sec k).N) : ℕ × List ℤ := ((i : ℕ),
    (List.range P.L).map fun j => ((P.sec k).var i).u.getD j 0)
  have h1 : (List.ofFn (b ∘ Tuple.sort b)).Sublist (List.finRange (P.sec k).N) := by
    refine List.sublist_of_subperm_of_pairwise (r := (· < ·)) ?_ ?_ ?_
    · exact List.subperm_of_subset (List.nodup_ofFn.2 hσ.injective) fun i _ => List.mem_finRange i
    · exact List.pairwise_ofFn.2 fun i j hij => hσ hij
    · exact List.pairwise_lt_finRange _
  have h2 := h1.map e
  have h3 : (List.finRange (P.sec k).N).map e = (List.range (P.sec k).N).map fun i =>
      (i, (List.range P.L).map fun j => ((P.sec k).var i).u.getD j 0) := by
    refine List.ext_getElem (by simp) fun i h4 h5 => ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl
  rw [h3, List.map_ofFn] at h2
  have h4 := mem_basesL (L := P.L) (pre := []) (is := []) (n := P.L) _ h2 (by simp) ?_
  · rw [List.nil_append, List.map_ofFn] at h4
    exact h4
  · have h5 : minorZ P.L ((P.sec k).tab P.L 0 1) (b ∘ Tuple.sort b) ≠ 0 := fun h0 => by
      have h6 := minor_rowU ((P.sec k).tab P.L 0 1) (length_tab _ _ _ _) (b ∘ Tuple.sort b)
      rw [h0, Int.cast_zero, funext rowU_tab] at h6
      have h7 : (of fun k' => loopPart (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L)
          ((b ∘ Tuple.sort b) k')) = (of fun k' => loopPart
            (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) (b k')).submatrix
              (Tuple.sort b) id := rfl
      rw [minor, h7, det_permute, mul_eq_zero] at h6
      refine h6.elim (fun h8 => ?_) hb
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort b)) with h | h <;> simp [h] at h8
    rw [List.nil_append, List.map_ofFn]
    exact h5

/-- **The labels with the value zero**: if the powers of all lines outside the first mask are at
most `0`, and the pair passed the check, then the value is `0`. -/
theorem Prob.val_zero (hs : (P.sec k).Shell P.L)
    (hb : ∃ b, IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b)
    {zs : List (ℕ × ℕ)} (h : P.zerosOk k zs = true) (hd : Irr d) (hd0 : 0 < d) (ht : 0 ≤ t)
    {z : ℕ × ℕ} (hz : z ∈ zs) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n)
    (hp : ∀ i : Fin (P.sec k).N, z.1.testBit i = false → n ((P.sec k).lines i) ≤ 0) :
    P.val d t k n = 0 := by
  have h1 := List.all_eq_true.1 h z hz
  have ho := hs.onShell ht
  let p : Finset (Fin (P.sec k).N) := univ.filter fun i => z.1.testBit i = true
  let q : Finset (Fin (P.sec k).N) := univ.filter fun i => z.2.testBit i = true
  -- the bases in the first mask
  have hin (b : Fin P.L → Fin (P.sec k).N)
      (hb : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b)
      (hp : ∀ j, b j ∈ p) : ∃ l ∈ (P.bases k).filter fun b => b.all (Nat.testBit z.1),
        cntM z.2 l = cnt b q := by
    obtain ⟨σ, hσ⟩ := exists_mem_bases hb
    refine ⟨_, List.mem_filter.2 ⟨hσ, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hi
      exact (mem_filter.1 (hp (σ j))).2
    · rw [cntM_ofFn z.2 fun j => b (σ j), cnt_eq_sum, cnt_eq_sum]
      exact Equiv.sum_comp σ fun j => if b j ∈ q then 1 else 0
  have hoff : ∀ i ∉ p, n ((P.sec k).lines i) ≤ 0 := fun i hi => hp i (by
    simpa [p] using hi)
  refine val_zero_of_mask hd hd0 ho ((P.sec k).form_symm P.L t) hs.form_eq hb p hn hoff (S := q)
    fun ⟨b₀, hb₀, hp₀⟩ => ?_
  obtain ⟨l₀, hl₀, h2⟩ := hin b₀ hb₀ hp₀
  rw [zeroPair] at h1
  generalize ((P.bases k).filter fun b => b.all (Nat.testBit z.1)) = l at h1 hin hl₀
  cases l with
  | nil => simp at hl₀
  | cons l₁ l =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', List.all_eq_true] at h1
    obtain ⟨h3, h4, h5⟩ := h1
    refine ⟨cntM z.2 l₁, fun h0 => by simp [h0] at h4, fun i hi => ?_, fun b hb hpb => ?_⟩
    · have h6 := (mem_filter.1 hi).2
      rw [← h3] at h6
      change ((z.2 &&& (P.sec k).phot P.L : ℕ).testBit i) = true at h6
      rw [Nat.testBit_and, Bool.and_eq_true] at h6
      obtain ⟨h7, h8, h9⟩ := phot_spec h6.2
      refine ⟨by rw [Var.vec, Fin.val_last, h7, Int.cast_zero], ?_⟩
      change ((((P.sec k).var i).a : ℤ) : ℝ) + ((P.sec k).var i).b * t = 0
      rw [h8, h9]
      simp
    · obtain ⟨l', hl', h6⟩ := hin b hb hpb
      rw [← h6]
      rcases List.mem_cons.1 hl' with rfl | hl'
      · rfl
      · exact h5 l' hl'

end QED.DimReg.GaussCert

end
