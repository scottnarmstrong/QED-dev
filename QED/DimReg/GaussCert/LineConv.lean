/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineHol
public import QED.DimReg.GaussCert.NumMon

/-!
# A check for labels without a pole at `d = 4`

`Prob.packConv` checks a packed label with at most two numerators, counted with their powers. The
insertion of numerators gives a sum over monomials of the two polynomials. The numerators are
distributed over the factors of such a term (`groups`), each factor belongs to the first or the
second polynomial (`typesL`), and `Prob.mons` lists the monomials for each factor. For each choice
`Prob.choiceOk` checks the strict inequalities `Prob.Conv` by going through all sets of lines with
positive powers. A set is a bit mask; the smallest or the largest weight of the monomials of each
factor is added to the weight of the set, and one base is searched that satisfies the inequality.
Without numerators there is only one choice, without factors.

`Prob.Shell.ext_pack_of_conv` says that a label that passes the check has a holomorphic extension
near `(4, t₀)`.
-/

@[expose] public section

open Filter Topology Asymptotics Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.LineCont.JetBound
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

/-- Whether `f` holds for all subsets of a list of lines with weights. The first argument of `f`
is the mask of the subset, the second the sum of its weights. -/
def subsOk (f : ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, w => f s w
  | i :: l, s, w => subsOk f l s w && subsOk f l (Nat.lor s (2 ^ i.1)) (w + i.2)

/-- The largest value of a function on a list. -/
def maxL (f : List ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | b :: l => Nat.max (f b) (maxL f l)

/-- The smallest value of a function on a list; `m` is the value for the empty list. -/
def minL (f : List ℕ → ℕ) (m : ℕ) : List (List ℕ) → ℕ
  | [] => m
  | b :: l => minL f (Nat.min m (f b)) l

/-- The smallest value of a function on a list, `0` for the empty list. -/
def leastL (f : List ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | b :: l => minL f (f b) l

/-- The sum of a function on a list. -/
def sumL (f : List (List ℕ) → ℕ) : List (List (List ℕ)) → ℕ
  | [] => 0
  | M :: l => f M + sumL f l

/-- **The check of a lower inequality**: `s` is the mask of a set of lines and `w` the sum of their
powers, `bs` are the bases, `Ms` the monomials of each factor, and `4 + 2 j` is the dimension. -/
def lowOk (bs : List (List ℕ)) (Ms : List (List (List ℕ))) (j s w : ℕ) : Bool :=
  Nat.beq s 0 || ((bs.any fun b => Nat.blt ((2 + j) * cntM s b) w) ||
    (let e := w + sumL (leastL (cntM s)) Ms
     bs.any fun b => Nat.blt ((2 + j) * cntM s b) e))

/-- **The check of an upper inequality.** The photons in the mask `ph` count twice. The number `c`
is the excess of the sum of all powers. -/
def upOk (bs : List (List ℕ)) (Ms : List (List (List ℕ))) (ph j c s w : ℕ) : Bool :=
  Nat.beq s 0 ||
    (let e := w + sumL (maxL fun b => cntM s b + cntM (Nat.land s ph) b) Ms
     (bs.any fun b => Nat.blt e (2 * (2 + j) * cntM s b)) ||
      (Nat.blt 0 c && Nat.blt e (2 * (2 + j) * maxL (cntM s) bs + c * (2 * maxL (cntM s) bs -
        maxL (fun b => cntM s b + cntM (Nat.land s ph) b) bs))))

/-- The weight of a line for the upper inequalities: an electron counts once, a photon twice, and
the massive lines do not occur. -/
def Sec.weight (S : Sec) (L : ℕ) (n : ℕ → ℕ) (i : ℕ) : Option (ℕ × ℕ) :=
  bif decide ((S.var i).u.getD L 0 = 0) then
    (bif decide ((S.var i).a = 0) && decide ((S.var i).b = 0) then some (i, 2 * n i) else none)
  else some (i, n i)

/-- The ways to distribute at most two numerators over the factors of a term. -/
def groups : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | [a] => [[[a]]]
  | [a, b] => [[[a, b]], [[a], [b]]]
  | _ => []

/-- All choices of the first or the second polynomial for each factor. -/
def typesL : List (List ℕ) → List (List (List ℕ × Bool))
  | [] => [[]]
  | g :: l => (typesL l).flatMap fun c => [(g, false) :: c, (g, true) :: c]

/-- **The check of the strict inequalities** for the powers `n` of the lines `ls`, their bases `cs`,
and all terms with the factors `ch`. -/
def Prob.choiceOk (P : Prob) (k : ℕ) (cs : List (List ℕ)) (ls : List ℕ) (n : ℕ → ℕ)
    (ch : List (List ℕ × Bool)) : Bool :=
  let Ms := ch.map fun g => P.mons k ls g.1 g.2
  (Ms.any fun M => M.isEmpty) ||
    (let j := ch.length
     let c := Nat.succ ((ls.map n).sum + (ch.map fun g => degT P.L g.2 - g.1.length).sum) -
       (2 + j) * (P.L + 1)
     subsOk (lowOk cs Ms j) (ls.map fun i => (i, n i)) 0 0 &&
      subsOk (upOk cs Ms ((P.sec k).phot P.L) j c) (ls.filterMap ((P.sec k).weight P.L n)) 0 0)

/-- The numerators of a packed label with `N` digits, with repetitions: a digit below `6`. -/
def numsL (N κ : ℕ) : List ℕ :=
  (List.range N).flatMap fun a => List.replicate (6 - dgt κ a) a

/-- **The check of a packed label** with `N` digits: at most two numerators, counted with their
powers, and the strict inequalities for all terms. The list `bs k` are all bases of the family. A
line with a negative power is a numerator. -/
def Prob.packConv (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (κ : ℕ) : Bool :=
  let k := κ / 16 ^ N
  let n := fun i => dgt κ i - 6
  let z := numsL N κ
  let ls := (List.range (P.sec k).N).filter fun i => Nat.blt 0 (n i)
  let cs := (bs k).filter fun b => b.all fun i => Nat.blt 0 (n i)
  ((List.range N).all fun a => Nat.blt a (P.sec k).N || Nat.ble (dgt κ a) 6) &&
    (Nat.ble z.length 2 && ((groups z).flatMap typesL).all (P.choiceOk k cs ls n))

/-! ### Soundness -/

/-- The mask of a list of lines, added to `s`. -/
def maskL (l : List (ℕ × ℕ)) (s : ℕ) : ℕ := l.foldl (fun s i => Nat.lor s (2 ^ i.1)) s

theorem subsOk_spec {f : ℕ → ℕ → Bool} {l : List (ℕ × ℕ)} : ∀ {s w : ℕ},
    subsOk f l s w = true → ∀ l', l'.Sublist l →
      f (maskL l' s) (w + (l'.map Prod.snd).sum) = true := by
  induction l with
  | nil =>
    intro s w h l' hl
    rw [List.sublist_nil] at hl
    subst hl
    rw [subsOk] at h
    simpa [maskL] using h
  | cons i l ih =>
    intro s w h l' hl
    rw [subsOk, Bool.and_eq_true] at h
    cases hl with
    | cons _ hl => exact ih h.1 l' hl
    | cons_cons _ hl =>
      rename_i l'
      have := ih h.2 l' hl
      simpa only [maskL, List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using this

theorem testBit_maskL (l : List (ℕ × ℕ)) (s j : ℕ) :
    (maskL l s).testBit j = true ↔ s.testBit j = true ∨ ∃ i ∈ l, i.1 = j := by
  induction l generalizing s with
  | nil => simp [maskL]
  | cons i l ih =>
    have h1 : maskL (i :: l) s = maskL l (Nat.lor s (2 ^ i.1)) := rfl
    have h2 : (Nat.lor s (2 ^ i.1)).testBit j = (s.testBit j || (2 ^ i.1).testBit j) :=
      Nat.testBit_or ..
    rw [h1, ih, h2, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, or_assoc]
    simp only [List.mem_cons, exists_eq_or_imp]

variable {P : Prob} {k : ℕ} {c D : ℤ}

theorem of_mem_basesL {L : ℕ} {l : List (ℕ × List ℤ)} : ∀ {pre : List (List ℤ)} {is : List ℕ}
    {n : ℕ} {b : List ℕ}, b ∈ basesL L pre is n l → ∃ l' : List (ℕ × List ℤ), l'.Sublist l ∧
      l'.length = n ∧ detL L (pre ++ l'.map Prod.snd) ≠ 0 ∧ b = is ++ l'.map Prod.fst := by
  have h0 {pre : List (List ℤ)} {is : List ℕ} {l : List (ℕ × List ℤ)} {b : List ℕ}
      (h : b ∈ basesL L pre is 0 l) : detL L pre ≠ 0 ∧ b = is := by
    have h1 : basesL L pre is 0 l = bif isZ (detL L pre) then [] else [is] := by
      cases l <;> rfl
    rw [h1, isZ_eq] at h
    by_cases h2 : detL L pre = 0
    · simp [h2] at h
    · rw [decide_eq_false h2, Bool.cond_false, List.mem_singleton] at h
      exact ⟨h2, h⟩
  induction l with
  | nil =>
    intro pre is n b h
    cases n with
    | zero => exact ⟨[], List.Sublist.refl _, rfl, by simpa using (h0 h).1, by simpa using (h0 h).2⟩
    | succ n => simp [basesL] at h
  | cons r l ih =>
    intro pre is n b h
    cases n with
    | zero =>
      exact ⟨[], List.nil_sublist _, rfl, by simpa using (h0 h).1, by simpa using (h0 h).2⟩
    | succ n =>
      rw [basesL, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨l', h1, h2, h3, h4⟩ := ih h
        exact ⟨r :: l', h1.cons_cons r, by simp [h2], by simpa using h3, by simpa using h4⟩
      · obtain ⟨l', h1, h2, h3, h4⟩ := ih h
        exact ⟨l', h1.cons r, h2, h3, h4⟩

/-- **The lists of the bases are bases.** -/
theorem exists_base_of_mem {b : List ℕ} (h : b ∈ P.bases k) :
    ∃ b' : Fin P.L → Fin (P.sec k).N,
      IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b' ∧
        b = List.ofFn fun j => (b' j : ℕ) := by
  obtain ⟨l', h1, h2, h3, h4⟩ := of_mem_basesL h
  have h5 (j : Fin P.L) : ∃ i : Fin (P.sec k).N, l'[(j : ℕ)]'(by rw [h2]; exact j.2) =
      ((i : ℕ), (List.range P.L).map fun j => ((P.sec k).var i).u.getD j 0) := by
    obtain ⟨i, hi, h6⟩ := List.mem_map.1 (h1.subset (List.getElem_mem (l := l') (n := j)
      (by rw [h2]; exact j.2)))
    exact ⟨⟨i, List.mem_range.1 hi⟩, h6.symm⟩
  choose b' hb' using h5
  refine ⟨b', ?_, ?_⟩
  · have h6 : minorZ P.L ((P.sec k).tab P.L 0 1) b' ≠ 0 := by
      have h7 : (List.ofFn fun j => ((P.sec k).tab P.L 0 1 (b' j)).k) = l'.map Prod.snd := by
        refine List.ext_getElem (by simp [h2]) fun j h8 h9 => ?_
        rw [List.getElem_ofFn, List.getElem_map, hb' ⟨j, by simpa using h8⟩]
        rfl
      rw [minorZ, h7]
      simpa using h3
    have h7 := isBase_rowU (length_tab (P.sec k) P.L 0 1) h6
    rwa [funext rowU_tab] at h7
  · rw [h4, List.nil_append]
    refine List.ext_getElem (by simp [h2]) fun j h8 h9 => ?_
    rw [List.getElem_ofFn, List.getElem_map, hb' ⟨j, by simpa using h9⟩]

/-- The value of a check at one set of lines. -/
theorem subsOk_finset {N : ℕ} {f : ℕ → ℕ → Bool} {q : Fin N → Bool} {w : Fin N → ℕ}
    (h : subsOk f (((List.finRange N).filter q).map fun i : Fin N => ((i : ℕ), w i)) 0 0 = true)
    {S : Finset (Fin N)} (hS : ∀ i ∈ S, q i = true) :
    ∃ s : ℕ, (∀ i : Fin N, s.testBit i = true ↔ i ∈ S) ∧ f s (∑ i ∈ S, w i) = true := by
  classical
  let l := (List.finRange N).filter fun i => decide (i ∈ S)
  have h1 : l.Sublist ((List.finRange N).filter q) := by
    have h2 : l = ((List.finRange N).filter q).filter fun i => decide (i ∈ S) := by
      rw [List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases h3 : i ∈ S
      · simp [h3, hS i h3]
      · simp [h3]
    rw [h2]
    exact List.filter_sublist
  have h2 := subsOk_spec h _ (h1.map fun i : Fin N => ((i : ℕ), w i))
  refine ⟨maskL (l.map fun i : Fin N => ((i : ℕ), w i)) 0, fun i => ?_, ?_⟩
  · rw [testBit_maskL]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_map,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨j, hj, hij⟩
      rw [← Fin.ext hij]
      simpa [l] using hj
    · exact fun hi => ⟨i, by simpa [l] using hi, rfl⟩
  · have h3 : ((l.map fun i : Fin N => ((i : ℕ), w i)).map Prod.snd).sum = ∑ i ∈ S, w i := by
      rw [List.map_map, show S = l.toFinset by ext i; simp [l],
        List.sum_toFinset _ ((List.nodup_finRange N).filter _)]
      rfl
    rwa [h3, zero_add] at h2

theorem range_filter_map {α : Type*} (N : ℕ) (q : ℕ → Bool) (g : ℕ → α) :
    ((List.range N).filter q).map g =
      ((List.finRange N).filter fun i : Fin N => q i).map fun i : Fin N => g i := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  rfl

theorem le_maxL {f : List ℕ → ℕ} {l : List (List ℕ)} {b : List ℕ} (hb : b ∈ l) :
    f b ≤ maxL f l := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_max_left _ _
    · exact (ih hb).trans (Nat.le_max_right _ _)

theorem exists_maxL {f : List ℕ → ℕ} {l : List (List ℕ)} (h : 0 < maxL f l) :
    ∃ b ∈ l, f b = maxL f l := by
  induction l with
  | nil => simp [maxL] at h
  | cons a l ih =>
    rcases Nat.le_total (maxL f l) (f a) with h1 | h1
    · exact ⟨a, List.mem_cons_self, (Nat.max_eq_left h1).symm⟩
    · have h2 : maxL f (a :: l) = maxL f l := Nat.max_eq_right h1
      rw [h2] at h ⊢
      obtain ⟨b, hb, h3⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩

theorem minL_le {f : List ℕ → ℕ} {l : List (List ℕ)} : ∀ {m : ℕ},
    minL f m l ≤ m ∧ ∀ b ∈ l, minL f m l ≤ f b := by
  induction l with
  | nil => exact fun {m} => ⟨le_rfl, by simp⟩
  | cons a l ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m := Nat.min m (f a))
    refine ⟨h1.trans (Nat.min_le_left _ _), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.trans (Nat.min_le_right _ _)
    · exact h2 b hb

theorem leastL_le {f : List ℕ → ℕ} {l : List (List ℕ)} {b : List ℕ} (hb : b ∈ l) :
    leastL f l ≤ f b := by
  cases l with
  | nil => simp at hb
  | cons a l =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact minL_le.1
    · exact minL_le.2 b hb

/-- The bounds for the weights of the monomials `ms`, one for each factor. -/
theorem sumL_bounds {f : List ℕ → ℕ} {ms : List (List ℕ)} {Ms : List (List (List ℕ))}
    (h : List.Forall₂ (fun m M => m ∈ M) ms Ms) :
    sumL (leastL f) Ms ≤ (ms.map f).sum ∧ (ms.map f).sum ≤ sumL (maxL f) Ms := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h _ ih =>
    rw [sumL, sumL, List.map_cons, List.sum_cons]
    exact ⟨Nat.add_le_add (leastL_le h) ih.1, Nat.add_le_add (le_maxL h) ih.2⟩

/-- The number of the elements of a mask in a list, by multiplicities. -/
theorem sum_count {N s : ℕ} {S : Finset (Fin N)} (hS : ∀ i : Fin N, s.testBit i = true ↔ i ∈ S)
    {m : List ℕ} (hm : ∀ i ∈ m, i < N) : ∑ i ∈ S, m.count (i : ℕ) = cntM s m := by
  classical
  induction m with
  | nil => simp [cntM]
  | cons a m ih =>
    have h1 : ∑ i ∈ S, (if a = (i : ℕ) then 1 else 0) = bif s.testBit a then 1 else 0 := by
      let a' : Fin N := ⟨a, hm a List.mem_cons_self⟩
      have h2 : ∀ i ∈ S, (if a = (i : ℕ) then 1 else 0) = if a' = i then 1 else 0 := fun i _ => by
        simp only [a', Fin.ext_iff]
      rw [sum_congr rfl h2, sum_ite_eq]
      have h3 := hS a'
      cases h4 : s.testBit a with
      | true => simp [h3.1 h4]
      | false => simp [show a' ∉ S from fun h => by simp [a', h4] at h3; exact h3 h]
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, h1,
      ih fun i hi => hm i (List.mem_cons_of_mem _ hi)]
    rw [cntM]
    cases s.testBit a <;> simp

/-- The multiplicities of all monomials together. -/
theorem sum_counts {N s : ℕ} {S : Finset (Fin N)} (hS : ∀ i : Fin N, s.testBit i = true ↔ i ∈ S)
    {ms : List (List ℕ)} (hm : ∀ m ∈ ms, ∀ i ∈ m, i < N) :
    ∑ i ∈ S, (ms.map (List.count (i : ℕ))).sum = (ms.map (cntM s)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [sum_count hS (hm m List.mem_cons_self), ih fun m h => hm m (List.mem_cons_of_mem _ h)]

/-- The lines and the length of a monomial in the lists. -/
theorem of_mem_mons {ls z m : List ℕ} {ty : Bool} (h : m ∈ P.mons k ls z ty) :
    (∀ i ∈ m, i ∈ ls) ∧ m.length = degT P.L ty - z.length := by
  have key : ∀ (ls : List ℕ) (n : ℕ) (m : List ℕ), m ∈ multis ls n →
      (∀ i ∈ m, i ∈ ls) ∧ m.length = n := by
    intro ls
    induction ls with
    | nil =>
      intro n m hm
      cases n with
      | zero => simp [multis] at hm; simp [hm]
      | succ n => simp [multis] at hm
    | cons a ls ih =>
      intro n m hm
      rw [multis, List.mem_flatMap] at hm
      obtain ⟨j, hj, hm⟩ := hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
      obtain ⟨h1, h2⟩ := ih _ _ hm'
      rw [List.mem_range] at hj
      refine ⟨fun i hi => ?_, by rw [List.length_append, List.length_replicate, h2]; omega⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact List.mem_cons.2 (.inl (List.eq_of_mem_replicate hi))
      · exact List.mem_cons_of_mem _ (h1 i hi)
  rw [Prob.mons] at h
  cases h1 : Nat.blt (degT P.L ty) z.length with
  | true => simp [h1] at h
  | false =>
    rw [h1, Bool.cond_false, List.mem_filter] at h
    exact key _ _ _ h.1

/-- **The mask of the photons.** -/
theorem testBit_phot {S : Sec} {L i : ℕ} (hi : i < S.N) (h1 : (S.var i).u.getD L 0 = 0)
    (h2 : (S.var i).a = 0) (h3 : (S.var i).b = 0) : (S.phot L).testBit i = true := by
  have key : ∀ l : List ℕ, i ∈ l → ((l.map fun i =>
      bif decide ((S.var i).u.getD L 0 = 0) && (decide ((S.var i).a = 0) &&
        decide ((S.var i).b = 0)) then 2 ^ i else 0).foldr Nat.lor 0).testBit i = true := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons j l ih =>
      rw [List.map_cons, List.foldr_cons]
      change ((_ ||| _ : ℕ).testBit i) = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 hl with rfl | hl
      · left
        simp only [h1, h2, h3, decide_true, Bool.and_self, Bool.cond_true, Nat.testBit_two_pow_self]
      · exact .inr (ih hl)
  exact key _ (List.mem_range.2 hi)

/-- **The check of a choice gives the strict inequalities** for each term: `ms` are the monomials of
its factors, and they raise the powers of the lines. -/
theorem Prob.conv_of_choice {bs : List (List ℕ)} (hbs : bs = P.bases k) {n : ℕ → ℕ} {ls : List ℕ}
    (hls : ls = (List.range (P.sec k).N).filter fun i => Nat.blt 0 (n i))
    {ch : List (List ℕ × Bool)}
    (h : P.choiceOk k (bs.filter fun b => b.all fun i => Nat.blt 0 (n i)) ls n ch = true)
    {ms : List (List ℕ)} (hms : List.Forall₂ (fun m g => m ∈ P.mons k ls g.1 g.2) ms ch) :
    ∃ c, P.Conv k (fun i => ((n i + (ms.map (List.count (i : ℕ))).sum : ℕ) : ℤ)) ch.length c := by
  classical
  set cs := bs.filter fun b => b.all fun i => Nat.blt 0 (n i) with hcsdef
  set Ms := ch.map fun g => P.mons k ls g.1 g.2 with hMs
  have hms' : List.Forall₂ (fun m M => m ∈ M) ms Ms := by
    rw [hMs, List.forall₂_map_right_iff]
    exact hms
  have hempty : (Ms.any fun M => M.isEmpty) = false := by
    rw [List.any_eq_false]
    intro M hM
    obtain ⟨m, hm⟩ : ∃ m, m ∈ M := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
      exact ⟨_, (List.forall₂_iff_get.1 hms').2 i (by rw [hms'.length_eq]; exact hi) hi⟩
    simp [List.ne_nil_of_mem hm]
  simp only [Prob.choiceOk, ← hMs, hempty, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h2, h3⟩ := h
  set c := Nat.succ ((ls.map n).sum + (ch.map fun g => degT P.L g.2 - g.1.length).sum) -
    (2 + ch.length) * (P.L + 1) with hm
  -- the exponents of the lines
  let e (i : ℕ) : ℕ := (ms.map (List.count i)).sum
  have hmem : ∀ m ∈ ms, ∀ i ∈ m, i ∈ ls := by
    clear_value cs c Ms
    clear h2 h3 hempty hms' hm hMs
    induction hms with
    | nil => simp
    | cons h _ ih =>
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact (of_mem_mons h).1
      · exact ih m hm
  have hmN : ∀ m ∈ ms, ∀ i ∈ m, i < (P.sec k).N := fun m hm i hi => by
    have h4 := hmem m hm i hi
    rw [hls, List.mem_filter, List.mem_range] at h4
    exact h4.1
  have hdeg : (ms.map List.length).sum = (ch.map fun g => degT P.L g.2 - g.1.length).sum := by
    clear_value cs c Ms
    clear h2 h3 hempty hms' hm hMs hmem hmN
    induction hms with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        (of_mem_mons h).2]
  have he0 (i : ℕ) (hi : n i = 0) : e i = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    refine List.count_eq_zero.2 fun h4 => ?_
    have h5 := hmem m hm i h4
    rw [hls, List.mem_filter, Nat.blt_eq] at h5
    omega
  have hpos (i : ℕ) : 1 ≤ ((n i + e i : ℕ) : ℤ) ↔ 0 < n i := by
    have := he0 i
    omega
  -- the bases of the lines with positive powers
  have hcs {b : List ℕ} (hb : b ∈ cs) :
      ∃ b' : Fin P.L → Fin (P.sec k).N,
        IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b' ∧
          (∀ j, 1 ≤ ((n (b' j) + e (b' j) : ℕ) : ℤ)) ∧ b = List.ofFn fun j => (b' j : ℕ) := by
    obtain ⟨hb, h4⟩ := List.mem_filter.1 hb
    obtain ⟨b', h5, rfl⟩ := exists_base_of_mem (hbs ▸ hb)
    refine ⟨b', h5, fun j => ?_, rfl⟩
    have h6 := List.all_eq_true.1 h4 _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)
    rw [Nat.blt_eq] at h6
    exact (hpos _).2 h6
  have hcnt {s : ℕ} {S : Finset (Fin (P.sec k).N)}
      (hS : ∀ i : Fin (P.sec k).N, s.testBit (i : ℕ) = true ↔ i ∈ S)
      (b : Fin P.L → Fin (P.sec k).N) : cntM s (List.ofFn fun j => (b j : ℕ)) = cnt b S := by
    rw [cntM_ofFn]
    congr 1
    ext i
    simp [hS]
  have hne {s : ℕ} {S : Finset (Fin (P.sec k).N)}
      (hS : ∀ i : Fin (P.sec k).N, s.testBit (i : ℕ) = true ↔ i ∈ S)
      (h : S.Nonempty) : Nat.beq s 0 = false := by
    obtain ⟨i, hi⟩ := h
    have h4 := (hS i).2 hi
    cases h5 : Nat.beq s 0 with
    | false => rfl
    | true =>
      rw [Nat.eq_of_beq_eq_true h5, Nat.zero_testBit] at h4
      exact absurd h4 Bool.false_ne_true
  -- each base occurs in the list
  have hall (b : Fin P.L → Fin (P.sec k).N)
      (hb : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b)
      (hp : ∀ j, 1 ≤ ((n (b j) + e (b j) : ℕ) : ℤ)) : ∃ l ∈ cs,
        ∀ (s : ℕ) (S : Finset (Fin (P.sec k).N)), (∀ i : Fin _, s.testBit (i : ℕ) = true ↔ i ∈ S) →
          cntM s l = cnt b S := by
    obtain ⟨σ, hσ⟩ := exists_mem_bases hb
    refine ⟨_, List.mem_filter.2 ⟨hbs ▸ hσ, ?_⟩, fun s S hS => ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hi
      rw [Nat.blt_eq]
      exact (hpos _).1 (hp (σ j))
    · rw [hcnt hS fun j => b (σ j), cnt_eq_sum, cnt_eq_sum]
      exact Equiv.sum_comp σ fun j => if b j ∈ S then 1 else 0
  refine ⟨c, ?_, fun S hS hSne => ?_, fun A E hAE hA hE hne' => ?_⟩
  · -- the sum of all powers
    have h4 : (univ.filter fun i : Fin (P.sec k).N => 0 < n i).sum (fun i => n i) =
        (ls.map n).sum := by
      rw [hls, range_filter_map, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
      refine sum_congr ?_ fun _ _ => rfl
      ext i
      simp [Nat.pos_iff_ne_zero]
    have h5 : ∑ i : Fin (P.sec k).N, e i = (ms.map List.length).sum := by
      have h6 := sum_counts (N := (P.sec k).N) (s := 2 ^ (P.sec k).N - 1) (S := univ)
        (fun i => by simp [Nat.testBit_two_pow_sub_one]) hmN
      refine h6.trans (congrArg List.sum (List.map_congr_left fun m hm => ?_))
      have h7 : ∀ m : List ℕ, (∀ i ∈ m, i < (P.sec k).N) →
          cntM (2 ^ (P.sec k).N - 1) m = m.length := by
        intro m hm
        induction m with
        | nil => rfl
        | cons a m ih =>
          rw [cntM, Nat.testBit_two_pow_sub_one, decide_eq_true (hm a List.mem_cons_self),
            Bool.cond_true, ih fun i hi => hm i (List.mem_cons_of_mem _ hi)]
          rfl
      exact h7 m (hmN m hm)
    have h6 : (univ.filter fun i : Fin (P.sec k).N => 0 < n i).sum (fun i => e i) =
        ∑ i : Fin (P.sec k).N, e i := by
      refine sum_subset (filter_subset _ _) fun i _ hi => he0 i ?_
      rw [mem_filter, not_and, Nat.pos_iff_ne_zero, not_not] at hi
      exact hi (mem_univ i)
    have h7 : (univ.filter fun i : Fin (P.sec k).N => 0 < n i).sum (fun i => n i + e i) <
        (2 + ch.length) * (P.L + 1) + c := by
      rw [sum_add_distrib, h4, h6, h5, hdeg]
      omega
    change (univ.filter fun i : Fin (P.sec k).N => 1 ≤ ((n i + e i : ℕ) : ℤ)).sum
      (fun i => ((n i + e i : ℕ) : ℤ)) < _
    simp only [hpos]
    exact_mod_cast h7
  · obtain ⟨s, h4, h5⟩ := subsOk_finset (w := fun i : Fin (P.sec k).N => n i) (S := S)
        (by rw [← range_filter_map (g := fun i => (i, n i)), ← hls]; exact h2)
        fun i hi => by
      rw [Nat.blt_eq]
      exact (hpos i).1 (hS i hi)
    have h7 : ∑ i ∈ S, (n i + e i) = ∑ i ∈ S, n i + (ms.map (cntM s)).sum := by
      rw [sum_add_distrib, sum_counts h4 hmN]
    have h8 := (sumL_bounds (f := cntM s) hms').1
    have h9 : ∃ b ∈ cs, (2 + ch.length) * cntM s b < ∑ i ∈ S, (n i + e i) := by
      rw [lowOk, hne h4 hSne, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
        List.any_eq_true] at h5
      rcases h5 with ⟨b, hb, h6⟩ | ⟨b, hb, h6⟩
      · rw [Nat.blt_eq] at h6
        exact ⟨b, hb, by omega⟩
      · rw [Nat.blt_eq] at h6
        exact ⟨b, hb, by omega⟩
    obtain ⟨b, hb, h6⟩ := h9
    obtain ⟨b', h9, h10, rfl⟩ := hcs hb
    rw [hcnt h4] at h6
    exact ⟨b', h9, h10, by exact_mod_cast h6⟩
  · -- the weights of the photons and the electrons
    let light (i : Fin (P.sec k).N) : Bool := ((P.sec k).weight P.L n i).isSome
    let w (i : Fin (P.sec k).N) : ℕ := (((P.sec k).weight P.L n i).getD (0, 0)).2
    have hw (i : ℕ) (x : ℕ × ℕ) (hx : (P.sec k).weight P.L n i = some x) : x.1 = i := by
      simp only [Sec.weight] at hx
      cases h4 : decide (((P.sec k).var i).u.getD P.L 0 = 0) <;>
        cases h5 : (decide (((P.sec k).var i).a = 0) && decide (((P.sec k).var i).b = 0)) <;>
          simp only [h4, h5, Bool.cond_true, Bool.cond_false, Option.some.injEq,
            reduceCtorEq] at hx <;>
            rw [← hx]
    have hlist : ((List.range (P.sec k).N).filter fun i => Nat.blt 0 (n i)).filterMap
        ((P.sec k).weight P.L n) = ((List.finRange (P.sec k).N).filter
          fun i : Fin (P.sec k).N => Nat.blt 0 (n i) && light i).map
            fun i : Fin (P.sec k).N => ((i : ℕ), w i) := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map, List.filterMap_map]
      generalize List.finRange (P.sec k).N = l
      induction l with
      | nil => rfl
      | cons i l ih =>
        cases h4 : Nat.blt 0 (n i) with
        | false => simpa [List.filter_cons, h4] using ih
        | true =>
          cases h5 : (P.sec k).weight P.L n i with
          | none => simpa [List.filter_cons, List.filterMap_cons, h4, h5, light] using ih
          | some x =>
            have h6 := hw _ _ h5
            simp only [List.filter_cons, Function.comp_apply, h4, ite_true, List.filterMap_cons, h5,
              light, Option.isSome_some, Bool.and_self, List.map_cons, w, Option.getD_some]
            refine congrArg₂ _ (Prod.ext h6 rfl) ?_
            simpa [light, w] using ih
    rw [hls, hlist] at h3
    have hAw (i) (hi : i ∈ A) : (P.sec k).weight P.L n i = some ((i : ℕ), 2 * n i) := by
      obtain ⟨h4, h5, h6⟩ := hA i hi
      simp only [Sec.weight, h4, h5, h6, decide_true, Bool.and_self, Bool.cond_true]
    have hEw (i) (hi : i ∈ E) : (P.sec k).weight P.L n i = some ((i : ℕ), n i) := by
      simp only [Sec.weight, hE i hi, decide_false, Bool.cond_false]
    obtain ⟨s, h4, h5⟩ := subsOk_finset h3 (S := A ∪ E) fun i hi => by
      have h6 : Nat.blt 0 (n i) = true := by
        rw [Nat.blt_eq]
        exact (hpos i).1 (hAE i hi)
      rcases mem_union.1 hi with h7 | h7
      · simp [h6, light, hAw i h7]
      · simp [h6, light, hEw i h7]
    have hd : Disjoint A E := disjoint_left.2 fun i h9 h10 => hE i h10 (hA i h9).1
    have h9 : ∑ i ∈ A ∪ E, w i = 2 * ∑ i ∈ A, n i + ∑ i ∈ E, n i := by
      rw [sum_union hd, mul_sum]
      exact congrArg₂ (· + ·)
        (sum_congr rfl fun i hi => by simp only [w, hAw i hi, Option.getD_some])
        (sum_congr rfl fun i hi => by simp only [w, hEw i hi, Option.getD_some])
    -- the photons of the set
    have hph (i : Fin (P.sec k).N) :
        (Nat.land s ((P.sec k).phot P.L)).testBit (i : ℕ) = true ↔ i ∈ A := by
      change ((s &&& (P.sec k).phot P.L : ℕ).testBit i) = true ↔ _
      rw [Nat.testBit_and, Bool.and_eq_true, h4]
      refine ⟨fun ⟨h6, h7⟩ => ?_, fun h6 => ⟨mem_union_left _ h6, ?_⟩⟩
      · exact (mem_union.1 h6).resolve_right fun h8 => hE i h8 (phot_spec h7).1
      · obtain ⟨h7, h8, h10⟩ := hA i h6
        exact testBit_phot i.2 h7 h8 h10
    -- the monomials
    have he : 2 * ∑ i ∈ A, e i + ∑ i ∈ E, e i = (ms.map fun b => cntM s b +
        cntM (Nat.land s ((P.sec k).phot P.L)) b).sum := by
      have h10 := sum_counts h4 hmN
      have h11 := sum_counts hph hmN
      rw [sum_union hd] at h10
      rw [List.sum_map_add, ← h10, ← h11]
      ring
    have h12 := (sumL_bounds (f := fun b => cntM s b +
      cntM (Nat.land s ((P.sec k).phot P.L)) b) hms').2
    rw [← he] at h12
    have h13 : 2 * ∑ i ∈ A, (n i + e i) + ∑ i ∈ E, (n i + e i) =
        2 * ∑ i ∈ A, n i + ∑ i ∈ E, n i + (2 * ∑ i ∈ A, e i + ∑ i ∈ E, e i) := by
      rw [sum_add_distrib, sum_add_distrib]
      ring
    rw [upOk, hne h4 hne', Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      h9] at h5
    set T := sumL (maxL fun b => cntM s b + cntM (Nat.land s ((P.sec k).phot P.L)) b) Ms with hT
    set M := maxL (cntM s) cs with hM
    set W := maxL (fun b => cntM s b + cntM (Nat.land s ((P.sec k).phot P.L)) b) cs with hW
    -- the number `g`
    obtain ⟨g, hg, h6, hMpos⟩ : ∃ g ≤ 2 * M - W,
        2 * ∑ i ∈ A, (n i + e i) + ∑ i ∈ E, (n i + e i) < 2 * (2 + ch.length) * M + c * g ∧
          0 < M := by
      rcases h5 with ⟨b, hb, h6⟩ | ⟨-, h6⟩
      · have h7 : cntM s b ≤ M := le_maxL (f := cntM s) hb
        rw [Nat.blt_eq] at h6
        have h8 := Nat.mul_le_mul_left (2 * (2 + ch.length)) h7
        refine ⟨0, Nat.zero_le _, by omega, Nat.pos_of_ne_zero fun h0 => ?_⟩
        rw [h0, mul_zero] at h8
        omega
      · rw [Nat.blt_eq] at h6
        refine ⟨_, le_rfl, by omega, Nat.pos_of_ne_zero fun h0 => ?_⟩
        rw [h0] at h6
        simp at h6
    obtain ⟨b, hb, h7⟩ := exists_maxL (f := cntM s) (l := cs) hMpos
    obtain ⟨b', h8, h10, rfl⟩ := hcs hb
    rw [hcnt h4, ← hM] at h7
    refine ⟨b', h8, h10, g, fun b₁ h11 h12 => ?_, ?_⟩
    · obtain ⟨l, hl, h13⟩ := hall b₁ h11 h12
      have h14 : cntM s l ≤ M := le_maxL (f := cntM s) hl
      have h15 := le_maxL (f := fun b => cntM s b + cntM (Nat.land s ((P.sec k).phot P.L)) b) hl
      rw [← hW] at h15
      rw [h13 _ _ h4] at h14 h15
      rw [h13 _ _ hph] at h15
      rw [cnt_union _ hd] at h14 h15
      rw [h7]
      omega
    · rw [h7]
      exact_mod_cast h6

/-! ### The terms of a packed label -/

theorem count_numsL (N κ x : ℕ) :
    (numsL N κ).count x = if x < N then 6 - dgt κ x else 0 := by
  rw [numsL, List.count_flatMap]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply,
      List.count_replicate, add_zero, beq_iff_eq]
    rcases lt_trichotomy x N with h | rfl | h
    · simp [h, h.ne', h.trans N.lt_succ_self]
    · simp
    · simp [h.ne, not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]

theorem mem_typesL (ch : List (List ℕ × Bool)) : ch ∈ typesL (ch.map Prod.fst) := by
  induction ch with
  | nil => simp [typesL]
  | cons g ch ih =>
    rw [List.map_cons, typesL, List.mem_flatMap]
    refine ⟨ch, ih, ?_⟩
    obtain ⟨g, _ | _⟩ := g <;> simp

/-- **Every distribution of at most two numerators** over factors occurs in the list, up to the
order of the factors. -/
theorem exists_choice {z : List ℕ} (hz : z.length ≤ 2) {Z : List (List ℕ × Bool)}
    (h1 : ∀ g ∈ Z, g.1 ≠ []) (h2 : (Z.map Prod.fst).flatten.Perm z) :
    ∃ ch ∈ (groups z).flatMap typesL, ∃ Z' : List (List ℕ × Bool), Z'.Perm Z ∧
      List.Forall₂ (fun g h => g.1.Perm h.1 ∧ g.2 = h.2) Z' ch := by
  have key (Z : List (List ℕ × Bool)) (ch Z' : List (List ℕ × Bool))
      (h3 : ch.map Prod.fst ∈ groups z) (h4 : Z'.Perm Z)
      (h5 : List.Forall₂ (fun g h => g.1.Perm h.1 ∧ g.2 = h.2) Z' ch) :
      ∃ ch ∈ (groups z).flatMap typesL, ∃ Z' : List (List ℕ × Bool), Z'.Perm Z ∧
        List.Forall₂ (fun g h => g.1.Perm h.1 ∧ g.2 = h.2) Z' ch :=
    ⟨ch, List.mem_flatMap.2 ⟨_, h3, mem_typesL ch⟩, Z', h4, h5⟩
  have hlen := h2.length_eq
  match Z, h1, h2, hlen with
  | [], _, h2, _ =>
    obtain rfl : z = [] := by simpa using h2
    exact key [] [] [] (by simp [groups]) (.refl _) .nil
  | [g], h1, h2, _ =>
    have h2 : g.1.Perm z := by simpa using h2
    have h3 : z ≠ [] := fun h => h1 g (by simp) (by rwa [h, List.perm_nil] at h2)
    refine key [g] [(z, g.2)] [g] ?_ (.refl _) (.cons ⟨h2, rfl⟩ .nil)
    match z, hz, h3 with
    | [a], _, _ => simp [groups]
    | [a, b], _, _ => simp [groups]
  | [g, g'], h1, h2, hlen =>
    have h3 := List.length_pos_iff.2 (h1 g (by simp))
    have h4 := List.length_pos_iff.2 (h1 g' (by simp))
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append] at h2 hlen
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (show g.1.length = 1 by omega)
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (show g'.1.length = 1 by omega)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show z.length = 2 by omega)
    rw [hx, hy, List.singleton_append] at h2
    have h5 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      have h6 : x = a ∨ x = b := by simpa using h2.subset (List.mem_cons_self (a := x))
      rcases h6 with rfl | rfl
      · exact .inl ⟨rfl, by simpa using h2.cons_inv⟩
      · exact .inr ⟨rfl, by simpa using (h2.trans (.swap _ _ _)).cons_inv⟩
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key [g, g'] [([x], g.2), ([y], g'.2)] [g, g'] (by simp [groups]) (.refl _)
        (.cons ⟨by rw [hx], rfl⟩ (.cons ⟨by rw [hy], rfl⟩ .nil))
    · exact key [g, g'] [([y], g'.2), ([x], g.2)] [g', g] (by simp [groups]) (.swap _ _ _)
        (.cons ⟨by rw [hy], rfl⟩ (.cons ⟨by rw [hx], rfl⟩ .nil))
  | g :: g' :: g'' :: Z, h1, _, hlen =>
    have h3 := List.length_pos_iff.2 (h1 g (by simp))
    have h4 := List.length_pos_iff.2 (h1 g' (by simp))
    have h5 := List.length_pos_iff.2 (h1 g'' (by simp))
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen
    omega

/-- **The terms of a packed label.** Each exponent of the symbol of the numerators that has no
variable with a power `≤ 0` belongs to one of the choices of the check and to monomials in its
lists. -/
theorem Prob.exists_term (hs : (P.sec k).Shell P.L) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hκ : ∀ a < N, a < (P.sec k).N ∨ dgt κ a ≤ 6) (hz : (numsL N κ).length ≤ 2) {ls : List ℕ}
    (hls : ls = (List.range (P.sec k).N).filter fun i => Nat.blt 0 (dgt κ i - 6))
    {α : Option (Fin ((P.sec k).N + (P.sec k).M)) →₀ ℕ} {t : ℝ}
    (hα : α ∈ (F3cJet.jetPow (PolyJet.total ((P.sec k).form P.L t).polyU
      (((P.sec k).form P.L t).phi (-1))) (JetParams.negPart (idx (P.sec k).K κ)) 1).support)
    (h0 : ∀ b, idx (P.sec k).K κ b ≤ 0 → α (some b) = 0) :
    ∃ ch ∈ (groups (numsL N κ)).flatMap typesL, ∃ ms : List (List ℕ),
      List.Forall₂ (fun m g => m ∈ P.mons k ls g.1 g.2) ms ch ∧ ch.length = α none ∧
        ∀ i : Fin (P.sec k).N,
          (ms.map (List.count (i : ℕ))).sum = α (some ((P.sec k).lines i)) := by
  classical
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_exps _ _ α hα
  have hK : (P.sec k).N + (P.sec k).M = N := hN
  have hmem (x : ℕ) : x ∈ ls ↔ x < (P.sec k).N ∧ 6 < dgt κ x := by
    rw [hls, List.mem_filter, List.mem_range, Nat.blt_eq]
    omega
  have hneg (b : Fin ((P.sec k).N + (P.sec k).M)) :
      JetParams.negPart (idx (P.sec k).K κ) b = 6 - dgt κ b := by
    change (-(idx (P.sec k).K κ b)).toNat = _
    simp only [idx]
    omega
  -- the lines and the numerators of each factor
  have h1 : ∀ β ∈ B, ∃ D : List ℕ × (List ℕ × Bool),
      (∀ x : Fin ((P.sec k).N + (P.sec k).M), (D.1 ++ D.2.1).count (x : ℕ) = β x) ∧
      (∀ i ∈ D.1 ++ D.2.1, i < N) ∧ (∀ i ∈ D.1, i ∈ ls) ∧ (∀ i ∈ D.2.1, i ∉ ls) ∧ D.2.1 ≠ [] ∧
        ∀ z', D.2.1.Perm z' → ∃ b' ∈ P.mons k ls z' D.2.2, b'.Perm D.1 := by
    intro β hβ
    obtain ⟨hβ1, b, hb1, hb2⟩ := hB2 β hβ
    obtain ⟨ty, q, hocc, hq⟩ := Sec.exists_occ hβ1
    set m : List ℕ := List.ofFn fun j => ((q j).1 : ℕ) with hm
    have h2 : (m.filter (fun i => decide (i ∈ ls)) ++
        m.filter (fun i => !decide (i ∈ ls))).Perm m := List.filter_append_perm _ m
    have h3 (x : Fin ((P.sec k).N + (P.sec k).M)) : m.count (x : ℕ) = β x := by
      rw [hq, NumExps.expT, Finsupp.finsetSum_apply, hm, ← card_eq_count, Fintype.card_subtype,
        card_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [Finsupp.single_apply]
      simp only [Fin.ext_iff]
    refine ⟨(m.filter fun i => decide (i ∈ ls), m.filter (fun i => !decide (i ∈ ls)), ty),
      fun x => (h2.count_eq _).trans (h3 x), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun h4 => ?_, fun z' hz' => ?_⟩
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 (h2.subset hi)
      exact (q j).1.2.trans_eq hK
    · simpa using (List.mem_filter.1 hi).2
    · simpa using (List.mem_filter.1 hi).2
    · have h5 : (b : ℕ) ∈ m := List.count_pos_iff.1 (by rw [h3]; exact hb2)
      have h6 : (b : ℕ) ∉ ls := fun h => by
        rw [hneg] at hb1
        have := ((hmem _).1 h).2
        omega
      have h7 : (b : ℕ) ∈ m.filter fun i => !decide (i ∈ ls) :=
        List.mem_filter.2 ⟨h5, by simpa using h6⟩
      exact List.ne_nil_of_mem h7 h4
    · refine Prob.exists_mem_mons (by simp) hocc ?_ (fun i hi => by
        simpa using (List.mem_filter.1 hi).2) fun i hi => ?_
      · rw [List.map_ofFn]
        exact h2.symm.trans (hz'.append_left _)
      · have h5 := hs.line ⟨i, ((hmem i).1 hi).1⟩
        simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h5
        exact h5.1
  choose! φ hφ using h1
  -- all numerators together
  have h2 : ((B.map fun β => (φ β).2).map Prod.fst).flatten.Perm (numsL N κ) := by
    rw [List.perm_iff_count]
    intro x
    rw [count_numsL, List.count_flatten, List.map_map, List.map_map]
    by_cases hx : x ∈ ls
    · have h3 := (hmem x).1 hx
      have h4 : (B.map ((List.count x ∘ Prod.fst) ∘ fun β => (φ β).2)).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hy
          exact List.count_eq_zero.2 fun h5 => (hφ β hβ).2.2.2.1 x h5 hx
      rw [h4]
      split_ifs <;> omega
    by_cases hx' : x < N
    · let b : Fin ((P.sec k).N + (P.sec k).M) := ⟨x, hx'.trans_eq hK.symm⟩
      have h3 := hB3 b
      have h4 : idx (P.sec k).K κ b ≤ 0 := by
        have h5 := hκ x hx'
        rw [hmem] at hx
        simp only [idx, b]
        omega
      rw [h0 b h4, zero_add, hneg] at h3
      rw [ite_eq_left hx', ← h3]
      refine congrArg List.sum (List.map_congr_left fun β hβ => ?_)
      rw [← (hφ β hβ).1 b, List.count_append, List.count_eq_zero.2 fun h5 =>
        hx ((hφ β hβ).2.2.1 x h5), zero_add]
      rfl
    · rw [ite_eq_right hx']
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hy
      exact List.count_eq_zero.2 fun h5 => hx' ((hφ β hβ).2.1 x (List.mem_append_right _ h5))
  obtain ⟨ch, hch, Z', hZ', hF⟩ := exists_choice hz (fun g hg => by
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hg
    exact (hφ β hβ).2.2.2.2.1) h2
  obtain ⟨B', hB', rfl⟩ := exists_perm_of_map hZ'.symm
  -- the monomials in the lists
  have h3 : ∀ (B' : List (Fin ((P.sec k).N + (P.sec k).M) →₀ ℕ)) (ch : List (List ℕ × Bool)),
      (∀ β ∈ B', β ∈ B) → List.Forall₂ (fun g h => g.1.Perm h.1 ∧ g.2 = h.2)
        (B'.map fun β => (φ β).2) ch → ∃ ms : List (List ℕ),
          List.Forall₂ (fun m g => m ∈ P.mons k ls g.1 g.2) ms ch ∧ ch.length = B'.length ∧
            ∀ i, (ms.map (List.count i)).sum = (B'.map fun β => (φ β).1.count i).sum := by
    intro B'
    induction B' with
    | nil =>
      intro ch _ h
      obtain rfl : ch = [] := by simpa using h
      exact ⟨[], .nil, rfl, fun i => rfl⟩
    | cons β B' ih =>
      intro ch hB h
      rw [List.map_cons] at h
      obtain ⟨g, ch', ⟨h4, h5⟩, h6, rfl⟩ := List.forall₂_cons_left_iff.1 h
      obtain ⟨ms, h7, h8, h9⟩ := ih ch' (fun β hβ => hB β (List.mem_cons_of_mem _ hβ)) h6
      obtain ⟨m, h10, h11⟩ := (hφ β (hB β List.mem_cons_self)).2.2.2.2.2 g.1 h4
      refine ⟨m :: ms, .cons (h5 ▸ h10) h7, by simp [h8], fun i => ?_⟩
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h9, h11.count_eq]
  obtain ⟨ms, h4, h5, h6⟩ := h3 B' ch (fun β hβ => hB'.subset hβ) hF
  refine ⟨ch, hch, ms, h4, by rw [h5, hB'.length_eq, hB1], fun i => ?_⟩
  rw [h6, (hB'.map _).sum_eq]
  by_cases hi : (i : ℕ) ∈ ls
  · have h7 := hB3 ((P.sec k).lines i)
    have h8 : 6 - dgt κ ((P.sec k).lines i) = 0 := by
      have := ((hmem _).1 hi).2
      change 6 - dgt κ i = 0
      omega
    rw [hneg, h8, add_zero] at h7
    rw [← h7]
    refine congrArg List.sum (List.map_congr_left fun β hβ => ?_)
    rw [← (hφ β hβ).1 ((P.sec k).lines i), List.count_append]
    change _ = _ + (φ β).2.1.count (i : ℕ)
    rw [List.count_eq_zero.2 fun h9 => (hφ β hβ).2.2.2.1 _ h9 hi, add_zero]
    rfl
  · have h7 : idx (P.sec k).K κ ((P.sec k).lines i) ≤ 0 := by
      have h8 : ¬ 6 < dgt κ i := fun h => hi ((hmem _).2 ⟨i.2, h⟩)
      change ((dgt κ i : ℕ) : ℤ) - 6 ≤ 0
      omega
    rw [h0 _ h7]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hy
    exact List.count_eq_zero.2 fun h9 => hi ((hφ β hβ).2.2.1 _ h9)

/-- **A packed label that passes the check** has a holomorphic extension near `(4, t₀)`: it has no
pole at `d = 4`, and it has a limit. -/
theorem Prob.Shell.ext_pack_of_conv (h : P.Shell k c D) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) {bs : ℕ → List (List ℕ)} (hbs : bs k = P.bases k)
    (hκ : P.packConv N bs κ = true) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    Ext l t₀ 0 fun x => P.packVal N x.1 x.2 κ := by
  simp only [Prob.packConv, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.ble_eq, Nat.blt_eq, hk] at hκ
  obtain ⟨h1, h2, h3⟩ := hκ
  have h4 := off_idx hN (κ := κ) fun a ha h5 => (h1 a ha).resolve_left (by omega)
  refine (h.ext_val_of_conv h4 (fun α ⟨t, hα⟩ h0 => ?_) hl hi ht₀).congr
    (.of_forall fun x => (packVal_eq (d := x.1) (t := x.2) hN hk).symm)
  obtain ⟨ch, hch, ms, hms, hlen, hsum⟩ := P.exists_term h.shell hN h1 h2 rfl hα h0
  obtain ⟨m, hC⟩ := P.conv_of_choice (n := fun i => dgt κ i - 6) hbs rfl (h3 ch hch) hms
  rw [hlen] at hC
  have h5 (i : Fin (P.sec k).N) :
      idx (P.sec k).K κ ((P.sec k).lines i) = ((dgt κ i : ℕ) : ℤ) - 6 := rfl
  refine ⟨m, hC.congr (fun i => ?_) fun i hi => ?_⟩
  · rw [hsum, h5]
    by_cases h6 : dgt κ i ≤ 6
    · rw [h0 _ (by rw [h5]; omega)]
      omega
    · omega
  · rw [hsum]
    rw [h5] at hi ⊢
    by_cases h6 : dgt κ i ≤ 6
    · rw [h0 _ (by rw [h5]; omega)] at hi
      omega
    · omega

end QED.DimReg.GaussCert

end
